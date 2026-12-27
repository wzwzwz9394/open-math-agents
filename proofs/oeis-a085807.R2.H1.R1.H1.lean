import OMAReductions.R_oeis_a085807_R2_H1_R1

-- Step oeis-a085807.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a085807.R2.H1.R1
-- Credit: @ordinarybob
-- Credit: @qtyan0721, OpenAI Codex (GPT-6), shorter proof and extended interval
/- The original solution uses cofactor comparisons. Here we expand two
holes, move one of them using a single transposition, and bound the
aggregate by a piecewise affine function of a column index. The last step
telescopes along the two adjacent bands. The argument covers every
width w satisfying 4*(w-1) ≤ n, independently of the target's 152. -/

namespace EndSlope
open Finset
variable {n : ℕ}

noncomputable def edge (i j : Fin n) : ℝ := (((i.val : ℤ) - j.val).natAbs : ℝ)
noncomputable def W (i j : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), if σ i = j then ∏ l ∈ univ.erase i, edge l (σ l) else 0

lemma edge_nn (i j : Fin n) : 0 ≤ edge i j := Nat.cast_nonneg _
lemma W_pos (i j : Fin n) (h : i ≠ j) : 0 < W i j := by
  let : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.addRight (j-i)
  have he : σ i = j := by
    change i + (j - i) = j
    rw [add_comm, sub_add_cancel]
  have hf (x : Fin n) : σ x ≠ x := by
    intro hx
    have : j - i = 0 := add_left_cancel (show x + (j-i) = x + 0 by rw [add_zero]; exact hx)
    exact h (sub_eq_zero.mp this).symm
  unfold W
  refine sum_pos' ?_ ⟨σ, mem_univ _, ?_⟩
  · intro τ _
    split
    · exact prod_nonneg fun _ _ => edge_nn _ _
    · exact le_rfl
  · rw [if_pos he]
    refine prod_pos fun x _ => Nat.cast_pos.mpr ?_
    have := hf x
    omega

lemma W_symm (i j : Fin n) : W i j = W j i := by
  unfold W
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  have e : (Equiv.inv _ σ) j = i ↔ σ i = j := (σ.symm_apply_eq).trans eq_comm
  rw [if_congr e rfl rfl]
  split
  · next h =>
    refine prod_equiv σ ?_ ?_
    · intro x
      simp [← h]
    · intro x _
      change edge x (σ x) = edge (σ x) (σ.symm (σ x))
      rw [σ.symm_apply_apply]
      unfold edge
      congr 1
      omega
  · rfl

lemma W_rev (i j : Fin n) : W i.rev j.rev = W i j := by
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    (Equiv.mulRight Fin.revPerm).trans (Equiv.mulLeft Fin.revPerm)
  have he (σ : Equiv.Perm (Fin n)) (x : Fin n) : e σ x = (σ x.rev).rev := rfl
  unfold W
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have hh : e σ i = j ↔ σ i.rev = j.rev := by rw [he, Fin.rev_eq_iff]
  rw [if_congr hh rfl rfl]
  split
  · refine prod_equiv Fin.revPerm ?_ ?_
    · intro x
      simp [Fin.rev_eq_iff]
    · intro x _
      simp only [he, Fin.revPerm_apply, Fin.rev_rev, edge, Fin.val_rev]
      congr 1
      omega
  · rfl


/-- A summand with two rows and columns removed. -/
noncomputable def T (i j k r : Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  if σ i = j ∧ σ r = k then ∏ x ∈ (univ.erase i).erase r, edge x (σ x) else 0

noncomputable def C (i j k r : Fin n) := ∑ σ, T i j k r σ

lemma t_nn (i j k r : Fin n) (σ : Equiv.Perm (Fin n)) : 0 ≤ T i j k r σ := by
  unfold T
  split
  · exact prod_nonneg fun _ _ => edge_nn _ _
  · exact le_rfl

lemma expand (i j k : Fin n) (h : j ≠ k) :
    W i j = ∑ r, edge r k * C i j k r := by
  unfold W C
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (σ.symm k)]
  · unfold T
    simp only [σ.apply_symm_apply, and_true]
    split
    · next e =>
      have hr : σ.symm k ≠ i := fun a => h (e.symm.trans ((σ.symm_apply_eq).mp a).symm)
      have hm : σ.symm k ∈ univ.erase i := by simp [hr]
      simpa only [σ.apply_symm_apply] using
        (mul_prod_erase (univ.erase i) (fun x => edge x (σ x)) hm).symm
    · rw [mul_zero]
  · intro r _ hr
    have a : σ r ≠ k := fun e => hr (σ.eq_symm_apply.mpr e)
    simp [T, a]
  · simp

lemma C_symm (i j k r : Fin n) : C i j k r = C i k j r := by
  unfold C
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i r)) _ _ fun σ => ?_
  have e (x : Fin n) : (Equiv.mulRight (Equiv.swap i r) σ) x = σ (Equiv.swap i r x) := rfl
  simp only [T, e, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm (a := σ r = k)]
  split
  · refine prod_congr rfl fun x hx => ?_
    simp only [mem_erase] at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
  · rfl

noncomputable def charge (j z : ℕ) : ℝ :=
  if z < (j+1)/2 then 9*(j:ℝ) else if z < j then 15*(j:ℝ) - 16*(z:ℝ) else 0

/-- Sum two affine functions truncated at the midpoint and at j.
The rounding error has the sign of (2t-j)(4t-j) + 8(j-t). -/
lemma total_charge {n : ℕ} (j : Fin n) : 6*(j.val:ℝ)^2 ≤ ∑ z : Fin n, charge j.val z.val := by
  let t := (j.val+1)/2
  have aux (m : ℕ) (hm : m ≤ n) (a b : ℝ) :
      (∑ z : Fin n, if z.val < m then a + b*(2*(z.val:ℝ)) else 0) =
      (m:ℝ)*a + b*((m:ℝ)*((m:ℝ)-1)) := by
    let F (x : ℕ) := (x:ℝ)*a + b*((x:ℝ)*((x:ℝ)-1))
    rw [Fin.sum_univ_eq_sum_range (fun z => if z < m then a + b*(2*(z:ℝ)) else 0) n]
    calc
      _ = ∑ z ∈ range n, (F (min (z+1) m) - F (min z m)) := by
        refine sum_congr rfl fun z _ => ?_
        by_cases h : z < m
        · rw [if_pos h, min_eq_left (show z+1 ≤ m by omega), min_eq_left h.le]
          simp only [F, Nat.cast_succ]
          ring
        · rw [if_neg h, min_eq_right (show m ≤ z+1 by omega), min_eq_right (le_of_not_gt h),
            sub_self]
      _ = F (min n m) - F (min 0 m) := sum_range_sub (fun z => F (min z m)) n
      _ = _ := by simp [F, min_eq_right hm]
  have pieces (z : Fin n) : charge j.val z.val =
      (if z.val < j.val then 15*(j.val:ℝ) + (-8)*(2*(z.val:ℝ)) else 0) +
      (if z.val < t then (-6)*(j.val:ℝ) + 8*(2*(z.val:ℝ)) else 0) := by
    by_cases h : z.val < t <;> dsimp only [t] at h ⊢
    · simp only [charge, if_pos h, if_pos (show z.val < j.val by omega)]
      ring
    · simp only [charge, if_neg h]
      split <;> ring
  simp_rw [pieces]
  rw [sum_add_distrib, aux j.val j.isLt.le, aux t (by omega)]
  have h₂ : (j.val:ℝ) ≤ 2*t := by exact_mod_cast (show j.val ≤ 2*t by omega)
  have h₄ : (j.val:ℝ) ≤ 4*t := by exact_mod_cast (show j.val ≤ 4*t by omega)
  have h₁ : (t:ℝ) ≤ j.val := by exact_mod_cast (show t ≤ j.val by omega)
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₄), h₁]


lemma price_le (j z : ℕ) : charge j z ≤ 9 * (j:ℝ) := by
  unfold charge
  split
  · exact le_rfl
  · next h =>
    split
    · have e : (j:ℝ) ≤ 2 * z := by exact_mod_cast (show j ≤ 2*z by omega)
      linarith [Nat.cast_nonneg (α := ℝ) z]
    · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

/-- Compare a switched pair. The sloping part of the price works
because 9j(j-z) - (15j-16z)z is a square. -/
lemma price_edge (l j r z : Fin n) (hl : l ≤ j) (hr : j < r) :
    charge j.val z.val * edge l z ≤ 9 * (j.val:ℝ) * edge r z := by
  have h₀ : 0 ≤ 9 * (j.val:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  unfold charge
  split
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) h₀
  · next h =>
    split
    · next hz =>
      have a : edge l z ≤ (z.val:ℝ) := Nat.cast_le.mpr (by omega)
      have u : (j.val:ℝ) - z.val ≤ edge r z := by
        apply sub_le_iff_le_add.mpr
        unfold edge
        exact_mod_cast (show j.val ≤ ((r.val:ℤ)-z.val).natAbs + z.val by omega)
      rcases le_total 0 (15 * (j.val:ℝ) - 16 * z.val) with e|e
      · exact (mul_le_mul_of_nonneg_left a e).trans (le_trans (by
          linarith only [sq_nonneg (3*(j.val:ℝ) - 4*z.val)]) (mul_le_mul_of_nonneg_left u h₀))
      · exact (mul_nonpos_of_nonpos_of_nonneg e (edge_nn ..)).trans (mul_nonneg h₀ (edge_nn ..))
    · rw [zero_mul]
      exact mul_nonneg h₀ (edge_nn ..)

lemma price_self (j : ℕ) : charge j j = 0 := by
  rw [charge, if_neg (by omega), if_neg (lt_irrefl _)]

lemma mass (i j r : Fin n) (hr : j < r) (hb : 4 * (n - 1 - j.val) ≤ n)
    (σ : Equiv.Perm (Fin n)) (hi : σ i = j) (hrk : j < σ r) :
    (#(Ioi j) : ℝ) * (9*j.val) ≤ ∑ l ∈ (Iic j).erase i, charge j.val (σ l).val := by
  let p (l : Fin n) := charge j.val (σ l).val
  have ht : 6*(j.val:ℝ)^2 ≤ ∑ l, p l := by
    unfold p
    rw [Equiv.sum_comp σ (fun x => charge j.val x.val)]
    exact total_charge j
  have comp : (Iic j)ᶜ = Ioi j := by ext x; simp
  rw [← sum_add_sum_compl (Iic j), comp] at ht
  have hm := mem_Ioi.mpr hr
  have hz : p r = 0 := by
    unfold p
    rw [charge, if_neg (by omega), if_neg (by omega)]
  rw [← add_sum_erase (Ioi j) p hm, hz, zero_add] at ht
  have loss := sum_le_sum (s := (Ioi j).erase r) (fun l _ => price_le j.val (σ l).val)
  rw [sum_const, nsmul_eq_mul] at loss
  have card : ((#((Ioi j).erase r)) : ℝ) + 1 = #(Ioi j) := by
    exact_mod_cast (card_erase_add_one hm)
  rw [show (#((Ioi j).erase r) : ℝ) = (#(Ioi j) : ℝ) - 1 from eq_sub_of_add_eq card] at loss
  have he : (∑ l ∈ (Iic j).erase i, p l) = ∑ l ∈ Iic j, p l := by
    apply sum_subset (erase_subset _ _)
    intro l hl hn
    have h : l = i := by by_contra hh; exact hn (mem_erase.mpr ⟨hh, hl⟩)
    unfold p
    rw [h, hi, price_self]
  have hj : (3:ℝ) * #(Ioi j) ≤ (j.val:ℝ) + 1 := by
    exact_mod_cast (show 3 * #(Ioi j) ≤ j.val + 1 by rw [Fin.card_Ioi]; omega)
  change _ ≤ ∑ l ∈ (Iic j).erase i, p l
  rw [he]
  unfold p at ht ⊢
  linarith only [ht, loss, Nat.cast_nonneg (α := ℝ) j.val, mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) j.val)]

/-- Move the second omitted row from r to l. No division by an entry. -/
lemma move (i j k r l : Fin n) (h : j ≠ k) (hl : l ≠ i) (hle : l ≤ j) (hri : j < r) :
    (∑ σ : Equiv.Perm (Fin n), charge j.val (σ l).val * T i j k r σ) ≤ (9*(j.val:ℝ)) * C i j k l := by
  have hd : r ≠ l := ne_of_gt (lt_of_le_of_lt hle hri)
  by_cases hi : r = i
  · subst r
    have a (σ : Equiv.Perm (Fin n)) : T i j k i σ = 0 := by
      exact if_neg fun b => h (b.1.symm.trans b.2)
    simp only [a, mul_zero, sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => t_nn ..)
  let e := Equiv.mulRight (Equiv.swap r l)
  unfold C
  rw [← Equiv.sum_comp e (T i j k l), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  have eq (x : Fin n) : (e σ) x = σ (Equiv.swap r l x) := rfl
  simp only [T, eq, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) hl.symm, Equiv.swap_apply_right]
  split
  · have h₁ : l ∈ (univ.erase i).erase r := by simp [hl, hd.symm]
    have h₂ : r ∈ (univ.erase i).erase l := by simp [hi, hd]
    rw [← mul_prod_erase _ _ h₁, ← mul_prod_erase _ _ h₂, Equiv.swap_apply_left,
        erase_right_comm (a := l) (b := r)]
    have hr := price_edge l j r (σ l) hle hri
    have hx : (∏ x ∈ ((univ.erase i).erase r).erase l, edge x (σ (Equiv.swap r l x))) =
        ∏ x ∈ ((univ.erase i).erase r).erase l, edge x (σ x) := by
      refine prod_congr rfl fun x hx => ?_
      simp only [mem_erase] at hx
      rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
    rw [hx, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (prod_nonneg fun _ _ => edge_nn ..)
  · simp

/-- Each bad row's cofactor mass can be charged to all the good rows. -/
lemma balance (i j k : Fin n) (h : j < k) (hb : 4 * (n - 1 - j.val) ≤ n) :
    (∑ r ∈ Ioi j, C i j k r) ≤ ∑ l ∈ Iic j, C i j k l := by
  let G := (Iic j).erase i
  let b := #(Ioi j)
  have pos : 0 < (b:ℝ) * (9*j.val) := mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨k, mem_Ioi.mpr h⟩))
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
  have each (r : Fin n) (hr : r ∈ Ioi j) :
      (b:ℝ) * (9*j.val) * C i j k r ≤ (9*(j.val:ℝ)) * ∑ l ∈ G, C i j k l := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n), (∑ l ∈ G, charge j.val (σ l).val) * T i j k r σ := by
        rw [C, mul_sum]
        refine sum_le_sum fun σ _ => ?_
        by_cases hi : σ i = j
        · by_cases hk : σ r = k
          · exact mul_le_mul_of_nonneg_right
              (mass i j r (mem_Ioi.mp hr) hb σ hi (by rw [hk]; exact h)) (t_nn ..)
          · simp [T, hk]
        · simp [T, hi]
      _ ≤ _ := by
        simp_rw [sum_mul]
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun l hl => move i j k r l h.ne (mem_erase.mp hl).1
          (mem_Iic.mp (mem_erase.mp hl).2) (mem_Ioi.mp hr)
  have z := sum_le_sum each
  rw [← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc _ (9*(j.val:ℝ)) (∑ l ∈ G, C i j k l)] at z
  apply (le_of_mul_le_mul_left z pos).trans
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => t_nn ..

lemma column (i j k : Fin n) (had : k.val = j.val + 1)
    (hb : 4 * (n - 1 - j.val) ≤ n) : W i k ≤ W i j := by
  have h : j < k := by omega
  rw [← sub_nonneg, expand i j k h.ne, expand i k j h.ne.symm]
  simp_rw [C_symm i k j, ← sum_sub_distrib, ← sub_mul]
  have comp : (Iic j)ᶜ = Ioi j := by ext x; simp
  rw [← sum_add_sum_compl (Iic j), comp]
  have p : (∑ r ∈ Iic j, (edge r k - edge r j) * C i j k r) =
      ∑ r ∈ Iic j, C i j k r := by
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_Iic.mp hr
    have a : edge r k = edge r j + 1 := by
      unfold edge
      exact_mod_cast (show ((r.val:ℤ) - k.val).natAbs = ((r.val:ℤ) - j.val).natAbs + 1 by omega)
    rw [a, add_sub_cancel_left, one_mul]
  have q : (∑ r ∈ Ioi j, (edge r k - edge r j) * C i j k r) =
      -∑ r ∈ Ioi j, C i j k r := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_Ioi.mp hr
    have a : edge r j = edge r k + 1 := by
      unfold edge
      exact_mod_cast (show ((r.val:ℤ) - j.val).natAbs = ((r.val:ℤ) - k.val).natAbs + 1 by omega)
    rw [a, sub_add_cancel_left, neg_one_mul]
  rw [p, q, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (balance i j k h hb)

/-- Two local comparisons along the shorter band of length m suffice
for the weighted comparison whenever the distance d is greater than m. -/
theorem band_step {m d : ℕ} (h : m < d) (x y : ℕ → ℝ)
    (hp : 0 < x m)
    (hl : ∀ i, i < m → y i ≤ x i) (hr : ∀ i, i < m → y i ≤ x (i+1)) :
    ((d:ℝ)+1) * (∑ i ∈ range m, y i) < (d:ℝ) * ∑ i ∈ range (m+1), x i := by
  let t : ℕ → ℝ := fun i => (i:ℝ) * x i
  have step (i : ℕ) (hi : i ∈ range m) :
      ((d:ℝ)+1) * y i ≤ (d:ℝ) * x i + (t (i+1) - t i) := by
    have ih := mem_range.mp hi
    have ip : (i:ℝ) ≤ d := by exact_mod_cast ih.le.trans h.le
    have a := mul_le_mul_of_nonneg_left (hl i ih) (sub_nonneg.mpr ip)
    have b := mul_le_mul_of_nonneg_left (hr i ih) (Nat.cast_nonneg (α := ℝ) (i+1))
    simp only [t, Nat.cast_add, Nat.cast_one] at b ⊢
    linarith only [a,b]
  have hm : (m:ℝ) < d := by exact_mod_cast h
  have u := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_range_sub] at u
  simp only [t, Nat.cast_zero, zero_mul, sub_zero] at u
  rw [sum_range_succ, mul_add]
  exact u.trans_lt (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hm hp))

theorem band_antitone (n k : ℕ) (g : ℕ → ℝ)
    (h : ∀ d, k ≤ d → d+1 < n → g (d+1) ≤ g d) :
    AntivaryOn (fun i : Fin n => g i.val) (fun i : Fin n => Real.log i.val)
      {d | k ≤ d.val} := by
  have walk (i j : ℕ) (hi : k ≤ i) (hij : i ≤ j) (hj : j < n) : g j ≤ g i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (h j (hi.trans hij) hj).trans (ih (Nat.lt_of_succ_lt hj))
  intro i hi j _ hij
  refine walk i.val j.val hi ?_ j.isLt
  by_contra! hji
  have rev : Real.log (j.val : ℝ) ≤ Real.log (i.val : ℝ) := by
    by_cases e : j.val = 0
    · simp only [e, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg i.val
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))
      (Nat.cast_le.mpr hji.le)
  exact (not_lt_of_ge rev) hij

noncomputable def SFin (n : ℕ) (d : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if (⟨((i.val : ℤ) - (σ i).val).natAbs, by omega⟩ : Fin n) = d
    then ∏ l, edge l (σ l) else 0

noncomputable def S (n d : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if ((i.val : ℤ) - (σ i).val).natAbs = d then ∏ l, edge l (σ l) else 0

theorem SFin_eq (n : ℕ) : SFin n = fun d : Fin n => S n d.val := by
  funext d
  simp only [SFin, S, Fin.ext_iff]

noncomputable def B (n d i : ℕ) : ℝ :=
  if h : i+d < n then W (n := n) ⟨i, by omega⟩ ⟨i+d,h⟩ else 0

private theorem score_expand (n d : ℕ) :
    S n d = ∑ i : Fin n, ∑ j : Fin n,
      if ((i.val : ℤ) - j.val).natAbs = d then (d : ℝ) * W i j else 0 := by
  have row (i : Fin n) (σ : Equiv.Perm (Fin n)) :
      (if ((i.val : ℤ) - (σ i).val).natAbs = d then ∏ l, edge l (σ l) else 0) =
      ∑ j : Fin n, if σ i = j then
        (if ((i.val : ℤ) - j.val).natAbs = d then
          (d : ℝ) * ∏ l ∈ univ.erase i, edge l (σ l) else 0) else 0 := by
    rw [sum_ite_eq, if_pos (mem_univ _)]
    split
    · rename_i hd
      rw [← mul_prod_erase _ _ (mem_univ i)]
      simp only [edge, hd]
    · rfl
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : ((i.val : ℤ) - j.val).natAbs = d
  · simp only [if_pos e, W, mul_sum, mul_ite, mul_zero]
  · simp [e]

private theorem forward_sum (n d : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + d = j.val then W i j else 0) =
      ∑ i ∈ range (n-d), B n d i := by
  have row (i : Fin n) :
      (∑ j : Fin n, if i.val + d = j.val then W i j else 0) = B n d i.val := by
    by_cases hi : i.val + d < n
    · let j : Fin n := ⟨i.val+d, hi⟩
      have e (k : Fin n) : i.val + d = k.val ↔ j = k := by rw [Fin.ext_iff]
      simp_rw [e]
      rw [sum_ite_eq, if_pos (mem_univ _), B, dif_pos hi]
    · rw [B, dif_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (B n d) n]
  symm
  apply sum_subset (range_mono (Nat.sub_le n d))
  intro i _ hi
  rw [mem_range] at hi
  exact dif_neg (by omega)

/-- A positive distance contributes its two orientations equally, and each
marked edge removes exactly one distance factor from the weight. -/
theorem project {n d : ℕ} (hd : 0 < d) (hsym : ∀ i j : Fin n, W i j = W j i) :
    S n d = 2 * ((d:ℝ) * ∑ i ∈ range (n-d), B n d i) := by
  have pair (i j : Fin n) :
      (if ((i.val : ℤ) - j.val).natAbs = d then (d:ℝ) * W i j else 0) =
      (d:ℝ) * ((if i.val + d = j.val then W i j else 0) +
               (if j.val + d = i.val then W j i else 0)) := by
    split_ifs <;> first | omega | simp only [hsym j i, zero_add, add_zero, mul_zero]
  have backward :
      (∑ i : Fin n, ∑ j : Fin n, if j.val + d = i.val then W j i else 0) =
      ∑ i ∈ range (n-d), B n d i := by
    rw [sum_comm]
    exact forward_sum n d
  rw [score_expand]
  simp_rw [pair, ← mul_sum, sum_add_distrib, forward_sum, backward]
  ring


/-- A stronger width than required: the last 1+⌊n/4⌋ bands. -/
theorem end_step {n d : ℕ} (hn : 6 < n) (he : 4 * (n - 1 - d) ≤ n)
    (hd : d+1 < n) : S n (d+1) < S n d := by
  let m := n - (d+1)
  have hm : n-d = m+1 := by omega
  rw [project (Nat.succ_pos d) W_symm, project (show 0 < d by omega) W_symm, hm,
      Nat.cast_succ]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine band_step (m := m) (d := d) (by omega) (B n d) (B n (d+1)) ?_ ?_ ?_
  · rw [B, dif_pos (show m+d < n by omega)]
    exact W_pos _ _ (by simp; omega)
  · intro i hi
    rw [B, B, dif_pos (show i+(d+1) < n by omega), dif_pos (show i+d < n by omega)]
    apply column <;> dsimp <;> omega
  · intro i hi
    rw [B, B, dif_pos (show i+(d+1) < n by omega), dif_pos (show i+1+d < n by omega)]
    have eq : (⟨i+1+d,by omega⟩ : Fin n) = ⟨i+(d+1),by omega⟩ := Fin.ext (by dsimp; omega)
    rw [eq, W_symm, W_symm (i := (⟨i+1,by omega⟩ : Fin n)), ← W_rev, ← W_rev _ (⟨i+1,by omega⟩ : Fin n)]
    apply column <;> simp only [Fin.val_rev] <;> omega

theorem wider {n k : ℕ} (hn : 6 < n) (hk : 4 * (n - 1 - k) ≤ n) :
    AntivaryOn (SFin n) (fun d : Fin n => Real.log d.val) {d | k ≤ d.val} := by
  rw [SFin_eq]
  exact band_antitone n k (S n) fun d h hd => (end_step hn (by omega) hd).le

end EndSlope

theorem OMA.solution : OMA.R_oeis_a085807_R2_H1_R1.H1 := by
  intro n hn
  exact EndSlope.wider (k := n - max 2 (1 + n / 152)) hn (by omega)
