import OMAReductions.R_mo_85863_R2_H2_R1_H2_R1

-- Step mo-85863.R2.H2.R1.H2.R1.H1
-- Credit: @Antimony67

/-!
# Signed Gaussian sums at order up to one tenth of the initial exponent

Credit: @Antimony67. Source question by Wadim Zudilin, https://mathoverflow.net/questions/85863.
We adapt the two-label argument by @treybeathard-jpg and @Valdemar1703.
Instead of one common lower estimate for all pair sums, use seven nested
intervals and reassign the surplus on both sides to the first four blocks.
Every ordinary label window containing a deficit contains one whole reserve.
The argument below proves a range, leaving the smaller ratios open.
-/
namespace WindowTen
open Polynomial Finset OMA.S_mo_85863 OMA.R_mo_85863_R2.Previous

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/mo-85863.R3.H2.R1.lean#L175-L181 (via LTS Wiki)
theorem choose_twice (x : ℕ) : 2 * x.choose 2 + x = x^2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/mo-85863.R3.H2.R1.lean#L351-L359 (via LTS Wiki)
theorem elementary_step (M r : ℕ) (hr : r ≤ M) :
    (X : ℤ[X])^((r+1).choose 2) * qbinom (M+1) (r+1) =
    X^((r+1).choose 2) * qbinom M (r+1) + X^M * (X^(r.choose 2) * qbinom M r) := by
  have hp : qbinom (M+1) (r+1) = qbinom M (r+1) + X^(M-r) * qbinom M r := by
    rw [qbinom]
    linear_combination -(lower_ratio M r)
  have he : (r+1).choose 2 + (M-r) = M + r.choose 2 := by
    nlinarith only [choose_twice (r+1), choose_twice r, Nat.sub_add_cancel hr]
  rw [hp, mul_add, ← mul_assoc, ← pow_add, he, pow_add, mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L26-L446 (via LTS Wiki)
def Below (p q : ℤ[X]) : Prop := ∀ i, p.coeff i ≤ q.coeff i
def NN (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

noncomputable def H (L : ℕ) : ℤ[X] := ∑ i ∈ range (L+1), X^i
noncomputable def W (R r : ℕ) : ℤ[X] := ∑ i ∈ range (R+1), X^(r*i)
noncomputable def E (A : Finset ℕ) (t : ℕ) : ℤ[X] :=
  ∑ B ∈ A.powersetCard t, X^(∑ i ∈ B, i)
noncomputable def F (R : ℕ) (A : Finset ℕ) (a t : ℕ) : ℤ[X] :=
  ∑ b ∈ range (t/2+1), (-1 : ℤ[X])^b * X^(a*b + b.choose 2) * qbinom (R+b) b * E A (t-2*b)
noncomputable def J (R : ℕ) (A : Finset ℕ) (a t : ℕ) : ℤ[X] :=
  ∑ i ∈ A, X^i * F R (A.erase i) a (t-1)
noncomputable def T (R r b : ℕ) : ℤ[X] :=
  ∑ u ∈ range (b+1), W R (r+u) * qbinom (R+(b-u)) (b-u)
noncomputable def U (R : ℕ) (A : Finset ℕ) (a t r : ℕ) : ℤ[X] :=
  ∑ b ∈ range (t/2+1), (-1 : ℤ[X])^b * X^(a*b + b.choose 2) * T R r b * E A (t-2*b)

private theorem E_with (A : Finset ℕ) (t i : ℕ) (hi : i ∈ A) :
    X^i * E (A.erase i) t =
      ∑ B ∈ A.powersetCard (t+1) with i ∈ B, (X : ℤ[X])^(∑ j ∈ B, j) := by
  unfold E
  rw [mul_sum]
  refine Finset.sum_bij' (fun B _ => insert i B) (fun B _ => B.erase i) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
    obtain ⟨hsub, hn⟩ := subset_erase.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hsub,
      by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self _ _⟩
  · intro B hB
    obtain ⟨hm, hin⟩ := mem_filter.mp hB
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hm
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by rw [card_erase_of_mem hin, hc, Nat.add_sub_cancel]⟩
  · intro B hB
    exact erase_insert (subset_erase.mp (mem_powersetCard.mp hB).1).2
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2
  · intro B hB
    rw [sum_insert (subset_erase.mp (mem_powersetCard.mp hB).1).2, pow_add]

private theorem E_erase (A : Finset ℕ) (t i : ℕ) (hi : i ∈ A) :
    E A (t+1) = E (A.erase i) (t+1) + X^i * E (A.erase i) t := by
  have hs : (A.erase i).powersetCard (t+1) =
      (A.powersetCard (t+1)).filter (fun B => i ∉ B) := by
    ext B
    simp only [mem_powersetCard, subset_erase, mem_filter]
    tauto
  rw [E_with A t i hi, E, E, hs]
  exact (sum_filter_not_add_sum_filter _ (fun B => i ∈ B) _).symm

theorem E_range (M t : ℕ) (ht : t ≤ M) :
    E (range M) t = X^(t.choose 2) * qbinom M t := by
  induction M generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this, E, qbinom]
  | succ M ih =>
    cases t with
    | zero => simp [E, qbinom]
    | succ t =>
      have hM : (range (M+1)).erase M = range M := by
        rw [range_add_one, erase_insert (by simp)]
      rw [E_erase _ t M (by simp), hM, elementary_step M t (by omega), ih t (by omega)]
      by_cases h : t+1 ≤ M
      · rw [ih _ h]
      · have he : (range M).powersetCard (t+1) = ∅ := by
          rw [powersetCard_eq_empty, card_range]
          omega
        rw [qzero (show M < t+1 by omega), E, he, sum_empty, mul_zero]

theorem E_mark (A : Finset ℕ) (t : ℕ) :
    (∑ i ∈ A, X^i * E (A.erase i) t) = C (↑(t+1 : ℕ) : ℤ) * E A (t+1) := by
  calc
    _ = ∑ i ∈ A, ∑ B ∈ A.powersetCard (t+1),
        if i ∈ B then (X : ℤ[X])^(∑ j ∈ B, j) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [E_with A t i hi, sum_filter]
    _ = _ := by
      rw [sum_comm, E, mul_sum]
      apply sum_congr rfl
      intro B hB
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, hc]
      simp [nsmul_eq_mul]

-- Adapted from @Valdemar1703's take_last, via LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-85863.R3.H2.R1.lean#L361-L382
theorem F_erase (R : ℕ) (A : Finset ℕ) (a t i : ℕ) (hi : i ∈ A) :
    F R A a (t+1) = F R (A.erase i) a (t+1) + X^i * F R (A.erase i) a t := by
  let P (b : ℕ) := (-1 : ℤ[X])^b * X^(a*b + b.choose 2) * qbinom (R+b) b
  let V (b : ℕ) := P b * E A (t+1-2*b) - P b * E (A.erase i) (t+1-2*b)
  rw [← sub_eq_iff_eq_add', F, F, F, ← sum_sub_distrib, mul_sum]
  change (∑ b ∈ range ((t+1)/2+1), V b) =
    ∑ b ∈ range (t/2+1), X^i * (P b * E (A.erase i) (t-2*b))
  have hs : (∑ b ∈ range (t/2+1), V b) = ∑ b ∈ range ((t+1)/2+1), V b := by
    apply sum_subset (range_mono (by omega))
    intro b hb h'
    simp only [mem_range] at hb h'
    simp [V, E, show t+1-2*b=0 by omega]
  rw [← hs]
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at hb
  dsimp only [V]
  rw [show t+1-2*b=t-2*b+1 by omega, E_erase A (t-2*b) i hi]
  ring



private theorem UT_pascal (R b : ℕ) :
    qbinom (R+1+(b+1)) (b+1) = qbinom (R+(b+1)) (b+1) +
      X^(R+1) * qbinom (R+1+b) b := by
  rw [show R+1+(b+1) = R+1+b+1 by omega, qbinom,
    show R+(b+1) = R+1+b by omega]
  have h := lower_ratio (R+1+b) b
  rw [show R+1+b-b = R+1 by omega] at h
  linear_combination -h

private theorem UT_ratio (R b : ℕ) :
    (1-X^(b+1)) * qbinom (R+(b+1)) (b+1) =
      (1-X^(R+(b+1))) * qbinom (R+b) b := by
  rw [show R+(b+1) = R+b+1 by omega, qbinom, add_assoc R b 1, pow_add X R (b+1)]
  have h := lower_ratio (R+b) b
  rw [show R+b-b = R by omega] at h
  linear_combination X^(b+1) * h

private theorem UT_geom (R b : ℕ) :
    (∑ u ∈ range (b+1), (X : ℤ[X])^((1+u)*(R+1)) * qbinom (R+(b-u)) (b-u)) =
      X^(R+1) * qbinom (R+1+b) b := by
  induction b with
  | zero => simp [qbinom]
  | succ b ih =>
    rw [sum_range_succ', UT_pascal, mul_add (X^(R+1)),
      ← ih, mul_sum, add_comm]
    simp only [Nat.add_zero, one_mul, Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro u _
    rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← pow_add,
      show (1+(u+1))*(R+1)=R+1+(1+u)*(R+1) by ring]

private theorem UT_rows (R b : ℕ) :
    T (R+1) 1 (b+1) =
      T R 1 (b+1) + X^(R+1) * qbinom (R+1+(b+1)) (b+1) + X^(R+1) * T (R+1) 1 b := by
  have hW (u : ℕ) : W (R+1) (1+u) = W R (1+u) + X^((1+u)*(R+1)) := by
    unfold W
    exact sum_range_succ _ _
  rw [← UT_geom]
  unfold T
  rw [← sum_add_distrib, sum_range_succ, sum_range_succ (fun u =>
    W R (1+u) * qbinom (R+(b+1-u)) (b+1-u) +
    X^((1+u)*(R+1)) * qbinom (R+(b+1-u)) (b+1-u)), mul_sum]
  conv_rhs => rw [add_right_comm]
  congr 1
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    have e : b+1-u = b-u+1 := by simp only [mem_range] at hu; omega
    rw [e, UT_pascal, hW]
    ring
  · rw [hW]
    simp only [Nat.sub_self, qbinom, mul_one]

private theorem UT_one (R b : ℕ) :
    T R 1 b = C (↑(b+1 : ℕ) : ℤ) * qbinom (R+(b+1)) (b+1) := by
  induction R generalizing b with
  | zero =>
    simp only [T, W, zero_add, sum_range_one, mul_zero, pow_zero, OMA.R_mo_85863_R2.Previous.diag,
      sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
  | succ R ih =>
    induction b with
    | zero =>
      have hi := ih 0
      have hq (n : ℕ) : qbinom n 0 = 1 := by rw [qbinom]
      simp [T, W, hq] at hi
      rw [UT_pascal R 0]
      simp [T, W, hq]
      rw [sum_range_succ, hi]
    | succ b ihb =>
      rw [UT_rows, ihb, ih, UT_pascal R (b+1)]
      simp only [map_add, map_one, Nat.cast_add, Nat.cast_one]
      ring

private theorem UT_next (R r b : ℕ) :
    T R r (b+1) = W R r * qbinom (R+(b+1)) (b+1) + T R (r+1) b := by
  unfold T
  rw [sum_range_succ', add_comm]
  simp only [Nat.add_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [show r+(u+1)=r+1+u by omega]

private theorem UT_signed (a b : ℕ) :
    (-1 : ℤ[X])^(b+1) * X^(a*(b+1)+(b+1).choose 2) =
      -X^a * ((-1)^b * X^((a+1)*b+b.choose 2)) := by
  have e : a*(b+1)+(b+1).choose 2 = a + ((a+1)*b+b.choose 2) := by
    rw [Nat.choose_succ_succ b 1, Nat.choose_one_right]
    ring
  rw [e, pow_add, pow_succ]
  ring

private theorem UT_sum {s : ℕ} {f g h : ℕ → ℤ[X]} (hz : f 0 = g 0)
    (hs : ∀ b ∈ range s, f (b+1) = g (b+1) - h b) :
    (∑ b ∈ range (s+1), f b) = (∑ b ∈ range (s+1), g b) - ∑ b ∈ range s, h b := by
  rw [sum_range_succ', sum_range_succ' g, hz, sum_congr rfl hs, sum_sub_distrib]
  abel

theorem U_step (R : ℕ) (A : Finset ℕ) (a t r : ℕ) :
    U R A a (t+2) r = W R r * F R A a (t+2) - X^a * U R A (a+1) t (r+1) := by
  unfold U F
  rw [mul_sum, mul_sum, show (t+2)/2+1 = t/2+1+1 by omega]
  apply UT_sum
  · simp [T, qbinom]
  · intro b _
    rw [UT_next, UT_signed, show t+2-2*(b+1) = t-2*b by omega]
    ring

theorem U_small (R : ℕ) (A : Finset ℕ) (a t r : ℕ) (ht : t ≤ 1) :
    U R A a t r = W R r * F R A a t := by
  simp [U, F, show t/2=0 by omega, T, qbinom]

theorem F_shift (R : ℕ) (A : Finset ℕ) (a t : ℕ) :
    F R A (a+1) (t+2) = F R A a (t+2) + X^a * F R A (a+1) t -
      X^(a+R+1) * F R A (a+2) t := by
  rw [show ∀ x y z : ℤ[X], x+y-z = x-(z-y) from fun x y z => by ring]
  unfold F
  rw [mul_sum, mul_sum, ← sum_sub_distrib, show (t+2)/2+1 = t/2+1+1 by omega]
  apply UT_sum
  · simp
  · intro b _
    rw [UT_signed (a+1), UT_signed a, show t+2-2*(b+1) = t-2*b by omega,
      show (a+2)*b+b.choose 2 = ((a+1)*b+b.choose 2)+b by ring,
      pow_add X ((a+1)*b+b.choose 2) b]
    linear_combination X^a * (-1 : ℤ[X])^b * X^((a+1)*b+b.choose 2) *
      E A (t-2*b) * UT_ratio R b

private theorem UJ_expand (R : ℕ) (A : Finset ℕ) (a t : ℕ) :
    J R A a (t+2) = ∑ b ∈ range ((t+2)/2+1),
      (-1 : ℤ[X])^b * X^(a*b+b.choose 2) * qbinom (R+b) b *
        (C (↑(t+2-2*b : ℕ) : ℤ) * E A (t+2-2*b)) := by
  unfold J F
  rw [show t+2-1=t+1 by omega]
  simp only [mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_subset (s₁ := range ((t+1)/2+1))
    (s₂ := range ((t+2)/2+1)) (range_mono (by omega)) ?_)
  · refine sum_congr rfl ?_
    intro b hb
    simp only [mem_range] at hb
    rw [show t+2-2*b=t+1-2*b+1 by omega, ← E_mark, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · intro b hb hmiss
    simp only [mem_range] at hb hmiss
    simp [show t+2-2*b=0 by omega]

theorem F_step (R : ℕ) (A : Finset ℕ) (a t : ℕ) :
    C (↑(t+2 : ℕ) : ℤ) * F R A a (t+2) =
      J R A a (t+2) - 2 * X^a * U R A (a+1) t 1 := by
  rw [UJ_expand]
  unfold F U
  rw [mul_sum, mul_sum, show (t+2)/2+1 = t/2+1+1 by omega]
  apply UT_sum
  · simp
    ring
  · intro b hb
    simp only [mem_range] at hb
    have h : 2*(b+1) ≤ t+2 := by omega
    rw [UT_signed, UT_one, Nat.cast_sub h, map_sub,
      show t+2-2*(b+1)=t-2*b by omega]
    simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    ring

def Good (R : ℕ) (A : Finset ℕ) (a t : ℕ) : Prop :=
  NN (F R A a t) ∧ (0 < t → Below (2 * J R A a t) (C (3 * (t : ℤ)) * F R A a t))

-- Each forbidden first label lies in one of two copies of the missing labels
-- or at the unique diagonal position.
private theorem p_count (M S t N D : ℕ) (A : Finset ℕ)
    (hs : t+2 ≤ S) (ha : A ⊆ range M) (hc : M ≤ A.card+(S-(t+2)))
    (h1 : N+3*S ≤ D+1) (h2 : D+N+3*S+1 ≤ 2*M) (h3 : N+3*S ≤ M) :
    N+3*t ≤ (A.offDiag.filter (fun p => p.1+p.2 = D)).card := by
  let B := Ico (D+1-M) (D+1-M+(N+3*S))
  let Q := range M \ A
  let P := A.offDiag.filter (fun p => p.1+p.2 = D)
  have cover : B ⊆ P.image Prod.fst ∪ Q ∪ Q.image (fun j => D-j) ∪ {D/2} := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have im : i < M := by omega
    have jm : D-i < M := by omega
    by_cases hia : i ∈ A
    · by_cases hja : D-i ∈ A
      · by_cases he : i = D-i
        · exact mem_union.mpr (Or.inr (mem_singleton.mpr (by omega)))
        refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ?_)))))
        exact mem_image.mpr ⟨(i,D-i), mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨hia,hja,he⟩, by dsimp; omega⟩, rfl⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨D-i,mem_sdiff.mpr ⟨mem_range.mpr jm,hja⟩, by omega⟩))))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inr (mem_sdiff.mpr ⟨mem_range.mpr im,hia⟩))))))
  have hB : B.card = N+3*S := by simp [B]
  have hQ : Q.card = M-A.card := by rw [show Q = range M \ A from rfl, card_sdiff_of_subset ha, card_range]
  have count : B.card ≤ P.card + Q.card + Q.card + 1 := by
    apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ (by simp)
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ card_image_le
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)
  change N+3*t ≤ P.card
  omega

private theorem p_zero (R a : ℕ) (A : Finset ℕ) : F R A a 0 = 1 := by
  simp [F, E, qbinom]

private theorem p_project (P : Finset (ℕ × ℕ)) (A : Finset ℕ) (w : ℕ → ℤ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (f : ℕ × ℕ → ℕ)
    (h : ∀ p ∈ P, f p ∈ A) (hi : Set.InjOn f ↑P) :
    (∑ p ∈ P, w (f p)) ≤ ∑ i ∈ A, w i := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr h) fun i hh _ => hw i hh

private theorem p_group (A : Finset ℕ) (z L : ℕ) (w : ℕ × ℕ → ℤ)
    (hw : ∀ p ∈ A.offDiag, 0 ≤ w p) :
    (∑ d ∈ range (L+1), ∑ p ∈ A.offDiag with p.1+p.2 = z+d, w p) ≤
      ∑ p ∈ A.offDiag, w p := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  by_cases h : z ≤ p.1+p.2
  · have eq (d : ℕ) : p.1+p.2 = z+d ↔ p.1+p.2-z = d := by omega
    simp_rw [eq]
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact hw p hp
  · have neq (d : ℕ) : p.1+p.2 ≠ z+d := by omega
    simpa only [if_neg (neq _), sum_const_zero] using hw p hp

private theorem p_split (A : Finset ℕ) (w : ℕ × ℕ → ℤ) :
    (∑ p ∈ A.offDiag, w p) = ∑ i ∈ A, ∑ j ∈ A.erase i, w (i,j) := by
  have hd : A.offDiag = (A ×ˢ A).filter (fun p => p.2 ≠ p.1) := by
    ext p
    simp only [mem_offDiag, mem_filter, mem_product]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.symm⟩, fun h => ⟨h.1.1,h.1.2,h.2.symm⟩⟩
  rw [hd, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  have hei : A.erase i = A.filter (fun j => j ≠ i) := by ext j; simp [and_comm]
  rw [hei, sum_filter]

private theorem p_fiber (R M S a t N D k : ℕ) (A : Finset ℕ)
    (hs : t+2 ≤ S) (ha : A ⊆ range M) (hc : M ≤ A.card+(S-(t+2)))
    (ih : ∀ v < t+2, ∀ B : Finset ℕ, B ⊆ range M → M ≤ B.card + (S-v) → Good R B a v)
    (h1 : N+3*S ≤ D+1) (h2 : D+N+3*S+1 ≤ 2*M) (h3 : N+3*S ≤ M) :
    N * (F R A a t).coeff k ≤
      ∑ p ∈ A.offDiag with p.1+p.2 = D, (F R ((A.erase p.1).erase p.2) a t).coeff k := by
  let P := A.offDiag.filter (fun p => p.1+p.2 = D)
  let w := fun i => if 0 < t then (X^i * F R (A.erase i) a (t-1)).coeff k else 0
  have wf (i : ℕ) (hi : i ∈ A) : 0 ≤ w i := by
    dsimp only [w]
    split
    · have hb := (ih (t-1) (by omega) (A.erase i) ((erase_subset i A).trans ha)
        (by rw [card_erase_of_mem hi]; omega)).1
      exact pos_mul (pos_x _) hb _
    · exact le_rfl
  have wa : 2 * (∑ i ∈ A, w i) ≤ 3 * (t : ℤ) * (F R A a t).coeff k := by
    by_cases ht : 0 < t
    · have hm := (ih t (by omega) A ha (by omega)).2 ht k
      simpa only [w, if_pos ht, J, finsetSum_coeff, coeff_ofNat_mul, coeff_C_mul] using hm
    · have ht0 : t = 0 := by omega
      simp [w, ht0]
  have one (p : ℕ × ℕ) (hp : p ∈ P) :
      (F R A a t).coeff k ≤ (F R ((A.erase p.1).erase p.2) a t).coeff k + w p.1 + w p.2 := by
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp (mem_filter.mp hp).1
    have hj' : p.2 ∈ A.erase p.1 := mem_erase.mpr ⟨hne.symm,hj⟩
    have hi' : p.1 ∈ A.erase p.2 := mem_erase.mpr ⟨hne,hi⟩
    cases t with
    | zero => simp [w, p_zero]
    | succ v =>
      dsimp only [w]
      simp only [Nat.succ_pos, if_true, Nat.succ_sub_one]
      rw [F_erase R A a v p.1 hi, F_erase R _ a v p.2 hj', coeff_add, coeff_add]
      have mono : (X^p.2 * F R ((A.erase p.1).erase p.2) a v).coeff k ≤
          (X^p.2 * F R (A.erase p.2) a v).coeff k := by
        rw [coeff_X_pow_mul', coeff_X_pow_mul']
        split
        · rw [erase_right_comm]
          cases v with
          | zero => simp [p_zero]
          | succ u =>
            rw [F_erase R (A.erase p.2) a u p.1 hi', coeff_add]
            apply le_add_of_nonneg_right
            have hb := (ih u (by omega) ((A.erase p.2).erase p.1)
              ((erase_subset _ _).trans ((erase_subset _ _).trans ha))
              (by rw [card_erase_of_mem hi', card_erase_of_mem hj]; omega)).1
            exact pos_mul (pos_x _) hb _
        · exact le_rfl
      omega
  have ls := p_project P A w wf Prod.fst
    (fun _ hp => (mem_offDiag.mp (mem_filter.mp hp).1).1) (by
      intro p hp q hq he
      have h := (mem_filter.mp hp).2
      have g := (mem_filter.mp hq).2
      exact Prod.ext he (by omega))
  have rs := p_project P A w wf Prod.snd
    (fun _ hp => (mem_offDiag.mp (mem_filter.mp hp).1).2.1) (by
      intro p hp q hq he
      have h := (mem_filter.mp hp).2
      have g := (mem_filter.mp hq).2
      exact Prod.ext (by omega) he)
  have total := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have size : N+3*t ≤ P.card := p_count M S t N D A hs ha hc h1 h2 h3
  have cast : (N : ℤ) + 3 * (t : ℤ) ≤ (P.card : ℤ) := by exact_mod_cast size
  have mass := mul_le_mul_of_nonneg_right cast ((ih t (by omega) A ha (by omega)).1 k)
  rw [add_mul] at mass
  change (N : ℤ) * (F R A a t).coeff k ≤ ∑ p ∈ P, _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L506-L537 (via LTS Wiki)
theorem nnH (L : ℕ) : NN (H L) := pos_sum _ _ fun _ _ => pos_x _
theorem nnW (R r : ℕ) : NN (W R r) := pos_sum _ _ fun _ _ => pos_x _

theorem belowLeft {p q m : ℤ[X]} (hm : NN m) (h : Below p q) : Below (m*p) (m*q) := by
  intro i
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _) (hm _)

theorem belowRight {p q m : ℤ[X]} (hm : NN m) (h : Below p q) : Below (p*m) (q*m) := by
  rw [mul_comm p, mul_comm q]
  exact belowLeft hm h

theorem belowXs {p q : ℤ[X]} (a : ℕ) (h : Below p q) : Below (X^a*p) (X^a*q) :=
  belowLeft (pos_x a) h

theorem hCoeff (L i : ℕ) : (H L).coeff i = if i ≤ L then 1 else 0 := by
  rw [H, finsetSum_coeff]
  simp only [coeff_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

theorem wDense (R r : ℕ) (hr : 1 ≤ r) : Below (W R r) (H (r*R)) := by
  intro i
  have hh : (range (R+1)).image (fun j => r*j) ⊆ range (r*R+1) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left r (Nat.le_of_lt_succ (mem_range.mp hj))))
  have eq : W R r = ∑ k ∈ (range (R+1)).image (fun j => r*j), (X : ℤ[X])^k := by
    rw [sum_image]
    · rfl
    · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hr h
  rw [eq, H, finsetSum_coeff, finsetSum_coeff]
  exact sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => pos_x _ _

theorem wOne (R : ℕ) : W R 1 = H R := by simp [W,H]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L539-L573 (via LTS Wiki)
theorem rectangle (R S a L : ℕ) (ha : S ≤ a) (hl : S ≤ L) :
    Below (C (S : ℤ) * (X^a * H (L+R)))
      ((X^(a-S) * H (R+2*S)) * H L) := by
  intro i
  rw [coeff_C_mul, coeff_X_pow_mul', hCoeff]
  by_cases hi : a ≤ i ∧ i ≤ a+L+R
  · rw [if_pos hi.1, if_pos (by omega), mul_one]
    let k := min (i-a) (L-S)
    have hk : k+S ≤ L := by unfold k; omega
    have sub : Ico k (k+S) ⊆ range (L+1) := by
      intro j hj
      simp only [mem_Ico, mem_range] at *
      omega
    let P : ℤ[X] := X^(a-S) * H (R+2*S)
    have block : (∑ j ∈ Ico k (k+S), (P * X^j).coeff i) = (S : ℤ) := by
      have he : ∀ j ∈ Ico k (k+S), (P * X^j).coeff i = 1 := by
        intro j hj
        rw [mem_Ico] at hj
        unfold P
        rw [coeff_mul_X_pow', if_pos (by unfold k at *; omega), coeff_X_pow_mul',
          if_pos (by unfold k at *; omega), hCoeff, if_pos (by unfold k at *; omega)]
      rw [sum_congr rfl he]
      simp
    change _ ≤ (P * (∑ j ∈ range (L+1), X^j)).coeff i
    rw [mul_sum, finsetSum_coeff, ← block]
    exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
      pos_mul (pos_mul (pos_x _) (nnH _)) (pos_x j) i
  · have hz : (if a ≤ i then if i-a ≤ L+R then (1 : ℤ) else 0 else 0) = 0 := by
      split_ifs <;> omega
    rw [hz, mul_zero]
    exact pos_mul (pos_mul (pos_x _) (nnH _)) (nnH _) i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L574-L594 (via LTS Wiki)
def Move (R : ℕ) (A : Finset ℕ) (a t : ℕ) : Prop :=
  ∀ L : ℕ, R ≤ L → Below (25 * (H L * F R A (a+1) t)) (28 * (H L * F R A a t))

def Tail (R : ℕ) (A : Finset ℕ) (a t : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ i : ℕ,
    0 ≤ 616 * (U R A a t r).coeff i + 75 * (H (r*R) * F R A a t).coeff i ∧
    616 * (U R A a t r).coeff i ≤ 625 * (H (r*R) * F R A a t).coeff i ∧
    (r = 1 → 0 ≤ (U R A a t r).coeff i)

def Strong (R S K : ℕ) (A : Finset ℕ) (a t : ℕ) : Prop :=
  Good R A a t ∧ Tail R A a t ∧
    (2*(a+1) + t ≤ 2*K+S → Move R A a t)

/-- Remaining number of ordered pairs after the two deletion estimates. -/
def capacity (M S v : ℕ) := min (min (v+1) M) (2*M-1-v) - 3*S

def Fits (M S c : ℕ) (P : ℤ[X]) : Prop :=
  ∀ v, 0 ≤ P.coeff v ∧ (S:ℤ) * P.coeff v ≤ (c:ℤ) * (capacity M S v : ℤ)

theorem convCoeff (P Q : ℤ[X]) (i : ℕ) :
    (P*Q).coeff i = ∑ v ∈ range (i+1), P.coeff v * Q.coeff (i-v) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => P.coeff x * Q.coeff y) i

-- Adapted from the ordered-pair double count by @treybeathard-jpg.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L447-L504 (via LTS Wiki)
theorem weightedPairs (R M S a t c : ℕ) (A : Finset ℕ) (P : ℤ[X])
    (hs : t+2 ≤ S) (ha : A ⊆ range M) (hc : M ≤ A.card+(S-(t+2)))
    (ih : ∀ v < t+2, ∀ B : Finset ℕ, B ⊆ range M → M ≤ B.card + (S-v) → Good R B a v)
    (hp : Fits M S c P) :
    Below (C (2 * (S:ℤ)) * (P * F R A a t))
      (C (3 * (c:ℤ) * ((t:ℤ)+1)) * J R A a (t+2)) := by
  intro n
  let w := fun p : ℕ × ℕ =>
    (X^(p.1+p.2) * F R ((A.erase p.1).erase p.2) a t).coeff n
  have hw (p : ℕ × ℕ) (h : p ∈ A.offDiag) : 0 ≤ w p := by
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp h
    have hj' : p.2 ∈ A.erase p.1 := mem_erase.mpr ⟨hne.symm,hj⟩
    have hb := (ih t (by omega) ((A.erase p.1).erase p.2)
      ((erase_subset _ _).trans ((erase_subset _ _).trans ha))
      (by rw [card_erase_of_mem hj', card_erase_of_mem hi]; omega)).1
    exact pos_mul (pos_x _) hb _
  have fiber (v : ℕ) (hv : v ∈ range (n+1)) :
      (S : ℤ) * (P.coeff v * (F R A a t).coeff (n-v)) ≤
        (c : ℤ) * ∑ p ∈ A.offDiag with p.1+p.2 = v, w p := by
    have hvn := mem_range.mp hv
    rw [← mul_assoc]
    have h0 := (ih t (by omega) A ha (by omega)).1 (n-v)
    refine le_trans (mul_le_mul_of_nonneg_right (hp v).2 h0) ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : capacity M S v = 0
    · rw [h, Nat.cast_zero, zero_mul]
      exact sum_nonneg fun p hp' => hw p (mem_filter.mp hp').1
    · have hh := p_fiber R M S a t (capacity M S v) v (n-v) A hs ha hc ih
        (by unfold capacity at *; omega) (by unfold capacity at *; omega)
        (by unfold capacity at *; omega)
      refine hh.trans (le_of_eq (sum_congr rfl ?_))
      intro p hp'
      dsimp only [w]
      rw [coeff_X_pow_mul', (mem_filter.mp hp').2, if_pos (by omega)]
  have hg := p_group A 0 n w hw
  simp only [zero_add] at hg
  have first := sum_le_sum fiber
  rw [← mul_sum, ← mul_sum] at first
  have both := first.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg c))
  rw [p_split] at both
  have upper (i : ℕ) (hi : i ∈ A) :
      2 * (∑ j ∈ A.erase i, w (i,j)) ≤
        3 * ((t : ℤ)+1) * (X^i * F R (A.erase i) a (t+1)).coeff n := by
    have inner : (∑ j ∈ A.erase i, w (i,j)) =
        (X^i * J R (A.erase i) a (t+1)).coeff n := by
      rw [J, mul_sum, finsetSum_coeff]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [w]
      rw [pow_add, mul_assoc, Nat.add_sub_cancel]
    rw [inner, coeff_X_pow_mul', coeff_X_pow_mul']
    split
    · have hj := (ih (t+1) (by omega) (A.erase i) ((erase_subset i A).trans ha)
        (by rw [card_erase_of_mem hi]; omega)).2 (by omega) (n-i)
      simpa only [coeff_ofNat_mul, coeff_C_mul, Nat.cast_add, Nat.cast_one] using hj
    · simp
  have second := sum_le_sum upper
  rw [← mul_sum, ← mul_sum] at second
  rw [coeff_C_mul, coeff_C_mul, convCoeff, J, finsetSum_coeff,
      show t+2-1 = t+1 by omega]
  have scaled := mul_le_mul_of_nonneg_left second (show 0 ≤ (c:ℤ) by positivity)
  linarith only [both, scaled]

/-- An interval with both endpoints expanded by w. -/
noncomputable def band (a R w : ℕ) : ℤ[X] := X^(a-w) * H (R+2*w)

noncomputable def wide (a R S : ℕ) : ℤ[X] :=
  band a R 0 + band a R S + band a R (2*S) + band a R (3*S) +
    band a R (4*S) + band a R (5*S) + band a R (6*S)

/-- A half-open interval of positive length. -/
noncomputable def strip (b d : ℕ) : ℤ[X] := X^b * H (d-1)

noncomputable def deficit (a S : ℕ) : ℤ[X] :=
  4 * strip a S + 4 * strip a (2*S) + 4 * strip a (3*S) + strip a (4*S)

noncomputable def wing (a R d : ℕ) : ℤ[X] := strip (a-d) d + strip (a+R+1) d

noncomputable def reserve (a R S : ℕ) : ℤ[X] :=
  2 * wing a R (5*S) + wing a R (4*S) + wing a R (3*S)

noncomputable def central (a R S : ℕ) : ℤ[X] :=
  41 * (X^a * H R) - deficit a S + 4 * reserve a R S

theorem stripCoeff (b d v : ℕ) (hd : 0 < d) :
    (strip b d).coeff v = if b ≤ v ∧ v < b+d then 1 else 0 := by
  rw [strip,coeff_X_pow_mul',hCoeff]
  split_ifs <;> omega

theorem bandCoeff (a R w v : ℕ) (hw : w ≤ a) :
    (band a R w).coeff v = if a ≤ v+w ∧ v ≤ a+R+w then 1 else 0 := by
  rw [band,coeff_X_pow_mul',hCoeff]
  split_ifs <;> omega

theorem deficitCoeff (a S v : ℕ) (hs : 0 < S) :
    (deficit a S).coeff v =
      (if a ≤ v ∧ v < a+S then 4 else 0) +
      (if a ≤ v ∧ v < a+2*S then 4 else 0) +
      (if a ≤ v ∧ v < a+3*S then 4 else 0) +
      (if a ≤ v ∧ v < a+4*S then 1 else 0) := by
  simp only [deficit, coeff_add, coeff_ofNat_mul, stripCoeff _ S v hs,
    stripCoeff _ (2*S) v (by omega), stripCoeff _ (3*S) v (by omega),
    stripCoeff _ (4*S) v (by omega)]
  split_ifs <;> norm_num

theorem wingCoeff (a R d v : ℕ) (hd : 0 < d) (h : d ≤ a) :
    (wing a R d).coeff v =
      if (a ≤ v+d ∧ v < a) ∨ (a+R < v ∧ v ≤ a+R+d) then 1 else 0 := by
  rw [wing, coeff_add, stripCoeff _ _ _ hd, stripCoeff _ _ _ hd]
  split_ifs <;> omega

theorem reserveCoeff (a R S v : ℕ) (hs : 0 < S) (ha : 5*S ≤ a) :
    (reserve a R S).coeff v =
      (if (a ≤ v+5*S ∧ v < a) ∨ (a+R < v ∧ v ≤ a+R+5*S) then 2 else 0) +
      (if (a ≤ v+4*S ∧ v < a) ∨ (a+R < v ∧ v ≤ a+R+4*S) then 1 else 0) +
      (if (a ≤ v+3*S ∧ v < a) ∨ (a+R < v ∧ v ≤ a+R+3*S) then 1 else 0) := by
  rw [reserve, coeff_add, coeff_add, coeff_ofNat_mul,
      wingCoeff _ _ _ _ (by omega) ha,
      wingCoeff _ _ _ _ (by omega) (by omega), wingCoeff _ _ _ _ (by omega) (by omega)]
  split_ifs <;> norm_num

theorem wideFits (M S R a : ℕ) (hs : 0 < S) (ha : 10*S ≤ a)
    (hb : 2*a ≤ 2*R+S) (hm : R+7*S+1 ≤ M) : Fits M S 1 (wide a R S) := by
  intro v
  simp only [wide, coeff_add]
  rw [bandCoeff _ _ _ _ (by omega), bandCoeff _ _ _ _ (by omega),
      bandCoeff _ _ _ _ (by omega), bandCoeff _ _ _ _ (by omega),
      bandCoeff _ _ _ _ (by omega), bandCoeff _ _ _ _ (by omega),
      bandCoeff _ _ _ _ (by omega)]
  simp only [Nat.cast_one, one_mul, capacity, mul_add, mul_ite, mul_one, mul_zero]
  omega

set_option maxHeartbeats 2000000 in
theorem centralFits (M S R a : ℕ) (hs : 0 < S) (ha : 10*S ≤ a)
    (hb : 2*a ≤ 2*R+S) (hm : R+7*S+1 ≤ M) : Fits M S 4 (central a R S) := by
  intro v
  rw [central, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul,
    deficitCoeff a S v hs, reserveCoeff a R S v hs (by omega),
    coeff_X_pow_mul', hCoeff]
  simp only [capacity, mul_sub, mul_add, mul_ite, mul_one, mul_zero, ← mul_assoc, Nat.cast_ofNat]
  omega

/-- Weight left at v when the ordinary label i has already been chosen. -/
def entry (P : ℤ[X]) (v i : ℕ) := if i ≤ v then P.coeff (v-i) else 0
def slide (P : ℤ[X]) (v M : ℕ) := ∑ i ∈ range M, entry P v i

theorem slideAdd (P Q : ℤ[X]) (v M : ℕ) :
    slide (P+Q) v M = slide P v M + slide Q v M := by
  unfold slide
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [entry, coeff_add]; split <;> simp

theorem slideScale (n : ℕ) (P : ℤ[X]) (v M : ℕ) :
    slide (C (n : ℤ) * P) v M = (n:ℤ) * slide P v M := by
  unfold slide
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [entry, coeff_C_mul]; split <;> simp

theorem slide2 (P : ℤ[X]) (v M : ℕ) :
    slide (2 * P) v M = 2 * slide P v M := by
  simpa using slideScale 2 P v M

theorem slide4 (P : ℤ[X]) (v M : ℕ) :
    slide (4 * P) v M = 4 * slide P v M := by
  simpa using slideScale 4 P v M

theorem slideStrip (b d v M : ℕ) (hd : 0 < d) :
    slide (strip b d) v M =
      ((min M (v+1-b) - (v+1-(b+d)) : ℕ) : ℤ) := by
  let s := Ico (v+1-(b+d)) (min M (v+1-b))
  have he : slide (strip b d) v M = ∑ _i ∈ s, (1:ℤ) := by
    change (∑ i ∈ range M, entry (strip b d) v i) = _
    rw [← sum_subset (show s ⊆ range M from by
      intro i hi; simp only [s,mem_Ico,mem_range] at *; omega)
      (f := fun i => entry (strip b d) v i) (by
        intro i hi ho
        simp only [mem_range, s, mem_Ico] at hi ho
        rw [entry, stripCoeff _ _ _ hd]
        split_ifs <;> omega)]
    apply sum_congr rfl
    intro i hi
    simp only [s, mem_Ico] at hi
    rw [entry, if_pos (by omega), stripCoeff _ _ _ hd, if_pos (by omega)]
  rw [he]
  simp [s]

theorem slideDeficit (a S v M : ℕ) (hs : 0 < S) :
    slide (deficit a S) v M ≤ 28 * (S:ℤ) ∧
    (0 < slide (deficit a S) v M → a ≤ v ∧ v+1 < a+4*S+M) := by
  simp only [deficit, slideAdd, slide4]
  rw [slideStrip _ _ _ _ (by omega), slideStrip _ _ _ _ (by omega),
      slideStrip _ _ _ _ (by omega), slideStrip _ _ _ _ (by omega)]
  omega

theorem slideWing (a R d v M : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (hs : a ≤ v ∧ v+1 < a+R+M+1)
    (hm : R+d+1 ≤ M) :
    (d:ℤ) ≤ slide (wing a R d) v M := by
  rw [wing, slideAdd, slideStrip _ _ _ _ hd, slideStrip _ _ _ _ hd]
  by_cases h : v < a+R+d <;> omega

theorem slideReserve (a S R v M : ℕ) (hs : 0 < S)
    (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hm : R+7*S+1 ≤ M)
    (hv : 0 < slide (deficit a S) v M) :
    17 * (S:ℤ) ≤ slide (reserve a R S) v M := by
  have hh := (slideDeficit a S v M hs).2 hv
  have ht : a ≤ v ∧ v+1 < a+R+M+1 := by omega
  have h₅ := slideWing a R (5*S) v M (by omega) (by omega) ht (by omega)
  have h₄ := slideWing a R (4*S) v M (by omega) (by omega) ht (by omega)
  have h₃ := slideWing a R (3*S) v M (by omega) (by omega) ht (by omega)
  rw [reserve, slideAdd, slideAdd, slide2]
  omega

/-! Compare the two exterior intervals with the first four blocks of the central
interval. In this step one more ordinary label is marked. -/

theorem deficitBound (a S : ℕ) (hs : 0 < S) : NN (deficit a S) := by
  intro v
  rw [deficitCoeff a S v hs]
  omega

theorem reserveBound (a R S : ℕ) (hs : 0 < S) (ha : 10*S ≤ a) (v : ℕ) :
    0 ≤ (reserve a R S).coeff v ∧ (reserve a R S).coeff v ≤ 4 := by
  rw [reserveCoeff a R S v hs (by omega)]
  omega

theorem slideMark (P : ℤ[X]) (R a t n : ℕ) (A : Finset ℕ) :
    (P * J R A a (t+1)).coeff n =
      ∑ v ∈ range (n+1), ∑ i ∈ A, entry P v i * (F R (A.erase i) a t).coeff (n-v) := by
  rw [J, mul_sum, finsetSum_coeff, sum_comm (s := range (n+1)) (t := A)]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, convCoeff, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro v _
  rw [coeff_mul_X_pow', entry]

theorem reserveAvailable (S M a R v : ℕ) (A : Finset ℕ) (hs : 0 < S)
    (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hm : R+7*S+1 ≤ M)
    (hA : A ⊆ range M) (hv : 0 < slide (deficit a S) v M) :
    17 * (S:ℤ) ≤ (∑ i ∈ A, entry (reserve a R S) v i) +
      4 * ((M - A.card : ℕ) : ℤ) := by
  have h := slideReserve a S R v M hs ha hr hm hv
  unfold slide at h
  rw [← sum_sdiff hA (f := fun i => entry (reserve a R S) v i)] at h
  have missing := sum_le_sum (s := range M \ A)
    (f := fun i => entry (reserve a R S) v i) (g := fun _ => (4 : ℤ))
    (fun i _ => by
      unfold entry
      split
      · exact (reserveBound a R S hs ha _).2
      · norm_num)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hA, card_range] at missing
  linarith only [h,missing]

theorem shiftMass (S M R a t k v : ℕ) (A : Finset ℕ)
    (hs : t+3 ≤ S) (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hm : R+7*S+1 ≤ M)
    (hA : A ⊆ range M) (hc : M ≤ A.card+(S-(t+3)))
    (ih : ∀ u < t+3, ∀ B : Finset ℕ, B ⊆ range M → M ≤ B.card + (S-u) → Good R B a u) :
    3 * (∑ i ∈ A, entry (deficit a S) v i * (F R (A.erase i) a t).coeff k) ≤
    8 * (∑ i ∈ A, entry (reserve a R S) v i * (F R (A.erase i) a t).coeff k) := by
  let f := (F R A a t).coeff k
  let g := fun i => (F R (A.erase i) a t).coeff k
  let b := entry (deficit a S) v
  let c := entry (reserve a R S) v
  have hp : 0 ≤ f := (ih t (by omega) A hA (by omega)).1 k
  have hi (i : ℕ) (h : i ∈ A) : 0 ≤ g i :=
    (ih t (by omega) (A.erase i) ((erase_subset i A).trans hA)
      (by rw [card_erase_of_mem h]; omega)).1 k
  have hb (i : ℕ) : 0 ≤ b i := by
    dsimp only [b,entry]
    split
    · exact deficitBound _ _ (by omega) _
    · exact le_rfl
  have hc' (i : ℕ) : 0 ≤ c i ∧ c i ≤ 4 := by
    dsimp only [c,entry]
    split
    · exact reserveBound _ _ _ (by omega) ha _
    · norm_num
  have loss (i : ℕ) (h : i ∈ A) : 0 ≤ f - g i := by
    dsimp only [f,g]
    cases t with
    | zero => simp [p_zero]
    | succ u =>
      rw [F_erase R A a u i h, coeff_add, add_sub_cancel_left]
      exact pos_mul (pos_x _) (ih u (by omega) (A.erase i) ((erase_subset i A).trans hA)
        (by rw [card_erase_of_mem h]; omega)).1 k
  have total : 2 * (∑ i ∈ A, (f-g i)) ≤ 3 * (t:ℤ) * f := by
    dsimp only [f,g]
    cases t with
    | zero => simp [p_zero]
    | succ u =>
      have he : (∑ i ∈ A, ((F R A a (u+1)).coeff k -
          (F R (A.erase i) a (u+1)).coeff k)) = (J R A a (u+1)).coeff k := by
        rw [J, finsetSum_coeff]
        apply sum_congr rfl
        intro i h
        rw [F_erase R A a u i h, coeff_add, add_sub_cancel_left, Nat.add_sub_cancel]
      rw [he]
      have h := (ih (u+1) (by omega) A hA (by omega)).2 (by omega) k
      simpa only [coeff_ofNat_mul, coeff_C_mul] using h
  have hsum : (∑ i ∈ A, b i * g i) ≤ slide (deficit a S) v M * f := by
    rw [slide, sum_mul]
    exact (sum_le_sum (s:=A) (fun i h =>
      mul_le_mul_of_nonneg_left (sub_nonneg.mp (loss i h)) (hb i))).trans
      (sum_le_sum_of_subset_of_nonneg hA (fun i _ _ => mul_nonneg (hb i) hp))
  have pos : 0 ≤ ∑ i ∈ A, c i * g i :=
    sum_nonneg fun i h => mul_nonneg (hc' i).1 (hi i h)
  change 3 * (∑ i ∈ A, b i*g i) ≤ 8 * (∑ i ∈ A, c i*g i)
  by_cases hv : 0 < slide (deficit a S) v M
  · have adj := reserveAvailable S M a R v A (by omega) ha hr hm hA hv
    have hsub : ((11*S : ℕ) : ℤ) + 6 * (t : ℤ) ≤ ∑ i ∈ A, c i := by
      unfold c
      omega
    have q : (∑ i ∈ A, c i * f) ≤ (∑ i ∈ A, c i*g i) + 4 * ∑ i ∈ A, (f-g i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i h => by
        have hh := mul_le_mul_of_nonneg_right (hc' i).2 (loss i h)
        linarith only [hh]
    rw [← sum_mul] at q
    have hblock := mul_le_mul_of_nonneg_right hsub hp
    push_cast at hblock
    have hu := mul_le_mul_of_nonneg_right (slideDeficit a S v M (by omega)).1 hp
    linarith only [hsum,hu,hblock,q,total,mul_nonneg (Nat.cast_nonneg (α:=ℤ) S) hp]
  · linarith only [hsum, pos, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hp]

theorem charge (S M R a t : ℕ) (A : Finset ℕ) (ht : 0 < t)
    (hs : t+2 ≤ S) (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hm : R+7*S+1 ≤ M)
    (hA : A ⊆ range M) (hc : M ≤ A.card+(S-(t+2)))
    (ih : ∀ u < t+2, ∀ B : Finset ℕ, B ⊆ range M → M ≤ B.card + (S-u) → Good R B a u)
    (floorJ : Below (C (t:ℤ) * F R A a t) (J R A a t)) :
    Below (deficit a S * F R A a t) (4 * (reserve a R S * F R A a t)) := by
  intro n
  have mid : 3 * (deficit a S * J R A a t).coeff n ≤
      8 * (reserve a R S * J R A a t).coeff n := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [slideMark, slideMark, mul_sum, mul_sum]
    exact sum_le_sum fun v _ => shiftMass S M R a u (n-v) v A hs ha hr hm hA hc ih
  have lo := belowLeft (deficitBound a S (by omega)) floorJ n
  have up := belowLeft (show NN (reserve a R S) from
    fun v => (reserveBound a R S (by omega) ha v).1)
    ((ih t (by omega) A hA (by omega)).2 ht) n
  rw [mul_left_comm (deficit a S) (C _), coeff_C_mul] at lo
  rw [mul_left_comm (reserve a R S) 2, mul_left_comm (reserve a R S) (C _),
    coeff_ofNat_mul, coeff_C_mul] at up
  rw [coeff_ofNat_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℤ) by omega)
  linarith only [mid, lo, up]

theorem markFloor (R a t : ℕ) (A : Finset ℕ) (ht : 0 < t)
    (prev : ∀ u, u+2 = t → Tail R A (a+1) u) :
    Below (C (t:ℤ) * F R A a t) (J R A a t) := by
  intro i
  match t with
  | 0 => omega
  | 1 =>
    have h := E_mark A 0
    have hJ : J R A a 1 = F R A a 1 := by simpa [J,F,qbinom] using h
    simp [hJ]
  | u+2 =>
    rw [F_step, coeff_sub]
    have hn : NN (U R A (a+1) u 1) := fun v => (prev u rfl 1 le_rfl v).2.2 rfl
    rw [mul_assoc, coeff_ofNat_mul]
    exact sub_le_self _ (mul_nonneg (by norm_num) (pos_mul (pos_x _) hn _))

theorem coreGain (R M S a t : ℕ) (A : Finset ℕ)
    (hs : t+2 ≤ S) (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hb : 2*a ≤ 2*R+S)
    (hm : R+7*S+1 ≤ M) (hA : A ⊆ range M) (hc : M ≤ A.card+(S-(t+2)))
    (ih : ∀ u < t+2, ∀ B : Finset ℕ, B ⊆ range M → M ≤ B.card + (S-u) → Good R B a u)
    (prev : ∀ u, u+2 = t → Tail R A (a+1) u) :
    ∀ i, 41 * (X^a * (H R * F R A a t)).coeff i ≤ 6 * (J R A a (t+2)).coeff i := by
  intro i
  have hn := (ih t (by omega) A hA (by omega)).1
  have hz := pos_mul (pos_x a) (pos_mul (nnH R) hn) i
  have q := weightedPairs R M S a t 4 A _ hs hA hc ih
    (centralFits M S R a (by omega) ha hb hm) i
  rw [coeff_C_mul, coeff_C_mul, central, add_mul, sub_mul, mul_assoc 41,
    mul_assoc 4, mul_assoc (X^a), coeff_add, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul] at q
  push_cast at q
  by_cases ht : 0 < t
  · have h := charge S M R a t A ht hs ha hr hm hA hc ih (markFloor R a t A ht prev) i
    rw [coeff_ofNat_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℤ)+1 by positivity)
    linarith only [q, mul_le_mul_of_nonneg_left h (show 0 ≤ (S:ℤ) by positivity),
      mul_le_mul_of_nonneg_right (show (t:ℤ)+1 ≤ S by omega) hz]
  · have bridge : Below (28 * (X^a * H R)) (central a R S) := by
      intro v
      rw [central, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul,
        coeff_ofNat_mul, coeff_X_pow_mul', hCoeff, deficitCoeff a S v (by omega)]
      have hh := (reserveBound a R S (by omega) ha v).1
      omega
    have h := belowRight hn bridge i
    rw [central, add_mul, sub_mul, mul_assoc 28, mul_assoc 41, mul_assoc 4, mul_assoc (X^a),
      coeff_ofNat_mul, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul] at h
    have he : (t:ℤ) = 0 := by omega
    rw [he] at q
    linarith only [q, mul_le_mul_of_nonneg_left h (show 0 ≤ (S:ℤ) by positivity),
      mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ S by omega) hz, hz]

theorem wideRectangle (R S a L : ℕ) (ha : 10*S ≤ a) (hr : 10*S ≤ R) (hl : R ≤ L) :
    Below (C (21 * (S:ℤ)) * (X^a * H (L+R))) (wide a R S * H L) := by
  intro i
  have h₁ := rectangle R S a L (by omega) (by omega) i
  have h₂ := rectangle R (2*S) a L (by omega) (by omega) i
  have h₃ := rectangle R (3*S) a L (by omega) (by omega) i
  have h₄ := rectangle R (4*S) a L (by omega) (by omega) i
  have h₅ := rectangle R (5*S) a L (by omega) (by omega) i
  have h₆ := rectangle R (6*S) a L (by omega) (by omega) i
  have h₀ := pos_mul (pos_mul (pos_x a) (nnH R)) (nnH L) i
  simp only [wide, band, add_mul, coeff_C_mul, coeff_add, tsub_zero, mul_zero, add_zero] at *
  push_cast at *
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

-- Modified closing induction of @treybeathard-jpg, using the new pair bounds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-85863.R3.H2.R1.H1.lean#L587-L770 (via LTS Wiki)
theorem mark_control (R a t : ℕ) (A : Finset ℕ)
    (hpair : ∀ i, 41 * (X^a * (H R * F R A a t)).coeff i ≤ 6 * (J R A a (t+2)).coeff i)
    (hm : Move R A a t) (hu : Tail R A (a+1) t)
    (he : C (↑(t+2 : ℕ) : ℤ) * F R A a (t+2) =
      J R A a (t+2) - 2 * X^a * U R A (a+1) t 1) :
    Good R A a (t+2) := by
  have ctrl : ∀ i, 0 ≤ (F R A a (t+2)).coeff i ∧
      (2 * J R A a (t+2)).coeff i ≤ (C (3 * (↑(t+2 : ℕ) : ℤ)) * F R A a (t+2)).coeff i := by
    intro i
    have hmv := belowXs a (hm R le_rfl) i
    rw [mul_left_comm _ 25, mul_left_comm _ 28, coeff_ofNat_mul, coeff_ofNat_mul] at hmv
    have hl : 0 ≤ (X^a * U R A (a+1) t 1).coeff i ∧
        616 * (X^a * U R A (a+1) t 1).coeff i ≤
          625 * (X^a * (H R * F R A (a+1) t)).coeff i := by
      rw [coeff_X_pow_mul', coeff_X_pow_mul']
      split
      · have hh := hu 1 le_rfl (i-a)
        rw [one_mul] at hh
        exact ⟨hh.2.2 rfl, hh.2.1⟩
      · simp
    have hcost : 6 * (X^a * U R A (a+1) t 1).coeff i ≤ (J R A a (t+2)).coeff i := by
      linarith only [hpair i, hmv, hl.2, hl.1]
    have heq := congrArg (fun p : ℤ[X] => p.coeff i) he
    rw [coeff_C_mul, coeff_sub, mul_assoc, coeff_ofNat_mul] at heq
    rw [coeff_ofNat_mul, coeff_C_mul]
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < (↑(t+2 : ℕ) : ℤ) by positivity)
      linarith only [hcost, heq, hl.1]
    · linarith only [hcost, heq]
  exact ⟨fun i => (ctrl i).1, fun _ i => (ctrl i).2⟩


def Pay (R : ℕ) (A : Finset ℕ) (a t : ℕ) : Prop :=
  ∀ L : ℕ, R ≤ L → ∀ i : ℕ,
    25 * (X^a * (H (L+R) * F R A (a+1) t)).coeff i ≤
      3 * (H L * F R A a (t+2)).coeff i

theorem smoothed (R S a t : ℕ) (A : Finset ℕ) (hs : t+2 ≤ S)
    (ha : 10*S ≤ a) (hr : 10*S ≤ R)
    (hpair : Below (C (2*(S:ℤ)) * (wide a R S * F R A a t))
      (C (3 * (1:ℤ) * ((t:ℤ)+1)) * J R A a (t+2)))
    (hn : NN (F R A a t)) (hm : Move R A a t) (hg : Good R A a (t+2)) :
    Pay R A a t := by
  intro L hl i
  have hrec := belowRight hn (wideRectangle R S a L ha hr hl) i
  rw [mul_assoc (C _), coeff_C_mul, mul_assoc (X^a),
    mul_right_comm (wide a R S), mul_comm _ (H L)] at hrec
  have hp := belowLeft (nnH L) hpair i
  rw [mul_left_comm (H L) (C _), mul_left_comm (H L) (C _), coeff_C_mul,
    coeff_C_mul, mul_one] at hp
  have hj := belowLeft (nnH L) (hg.2 (by omega)) i
  rw [mul_left_comm (H L) 2, mul_left_comm (H L) (C _), coeff_ofNat_mul, coeff_C_mul] at hj
  push_cast at hj
  have hmv := belowXs a (hm (L+R) (by omega)) i
  rw [mul_left_comm _ 25, mul_left_comm _ 28, coeff_ofNat_mul, coeff_ofNat_mul] at hmv
  apply hmv.trans
  have hcomp : ((t : ℤ)+1) * ((t : ℤ)+2) ≤ (S : ℤ)^2 := by
    rw [sq]
    exact mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  have hpos := pos_mul (nnH L) hg.1 i
  have hspos : 0 < S := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (S : ℤ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hrec (show 0 ≤ (S : ℤ) by positivity), hp,
    mul_le_mul_of_nonneg_left hj (show 0 ≤ (t : ℤ)+1 by positivity),
    mul_le_mul_of_nonneg_right hcomp hpos]


theorem pay_tail (R a t : ℕ) (A : Finset ℕ)
    (hn : NN (F R A a (t+2))) (hp : Pay R A a t) (hu : Tail R A (a+1) t) :
    Tail R A a (t+2) := by
  intro r hr i
  have hm : R ≤ r*R := by simpa using Nat.mul_le_mul_right R hr
  have hpay := hp (r*R) hm i
  have hB := pos_mul (nnH (r*R)) hn i
  have hW := pos_mul (nnW R r) hn i
  have hD := belowRight hn (wDense R r hr) i
  have htail :
      0 ≤ 616 * (X^a * U R A (a+1) t (r+1)).coeff i +
        75 * (X^a * (H (r*R+R) * F R A (a+1) t)).coeff i ∧
      616 * (X^a * U R A (a+1) t (r+1)).coeff i ≤
        625 * (X^a * (H (r*R+R) * F R A (a+1) t)).coeff i := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split
    · have h := hu (r+1) (by omega) (i-a)
      rw [Nat.succ_mul] at h
      exact ⟨h.1,h.2.1⟩
    · simp
  rw [U_step, coeff_sub]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hB, hW, hpay, htail.2]
  · linarith only [hB, hD, hpay, htail.1]
  · intro he
    have eq : W R r = H (r*R) := by rw [he, wOne, one_mul]
    rw [eq]
    linarith only [hB, hpay, htail.2]

theorem pay_move (R a t : ℕ) (A : Finset ℕ)
    (hn : NN (F R A (a+1) t)) (hn' : NN (F R A (a+2) t)) (hp : Pay R A a t) :
    Move R A a (t+2) := by
  intro L hl i
  have hd : Below (H L) (H (L+R)) := by
    intro j
    rw [hCoeff, hCoeff]
    split_ifs <;> omega
  have hh := belowXs a (belowRight hn hd) i
  have hz := pos_mul (nnH L) (pos_mul (pos_x (a+R+1)) hn') i
  rw [F_shift, mul_sub, mul_add (H L), mul_left_comm (H L) (X^a),
    coeff_ofNat_mul, coeff_ofNat_mul, coeff_sub, coeff_add]
  linarith only [hp L hl i, hh, hz]

theorem strong_small (R S K a t : ℕ) (A : Finset ℕ) (ht : t ≤ 1) :
    Strong R S K A a t := by
  have he (b : ℕ) : F R A b t = E A t := by
    simp [F, show t/2=0 by omega, qbinom]
  have hn : NN (F R A a t) := by
    rw [he]
    intro i
    rw [E, finsetSum_coeff]
    exact sum_nonneg fun _ _ => pos_x _ _
  refine ⟨⟨hn, ?_⟩, ?_, ?_⟩
  · intro ht' i
    have hJ : J R A a t = F R A a t := by
      rw [he, show t=1 by omega]
      have h := E_mark A 0
      simpa [J,F,qbinom] using h
    rw [hJ, coeff_ofNat_mul, coeff_C_mul, show (t : ℤ) = 1 by omega]
    linarith only [hn i]
  · intro r hr i
    have h := belowRight hn (wDense R r hr) i
    have h' := pos_mul (nnW R r) hn i
    rw [U_small _ _ _ _ _ ht]
    exact ⟨by linarith, by linarith, fun _ => h'⟩
  · intro _ L _ i
    have h : F R A (a+1) t = F R A a t := by rw [he,he]
    rw [h, coeff_ofNat_mul, coeff_ofNat_mul]
    linarith only [pos_mul (nnH L) hn i]


/-- Each shift of the lower endpoint consumes two units of spare order.
Deleting a positive label consumes just one. -/
theorem short (R M S K : ℕ) (hK : 10*S ≤ K) (hR : K ≤ R) (hM : R+7*S+1 ≤ M)
    (t : ℕ) (ht : t ≤ S) (A : Finset ℕ) (hA : A ⊆ range M)
    (hc : M ≤ A.card + (S-t)) (a : ℕ) (ha : K ≤ a) (hb : 2*a+t ≤ 2*K+S) :
    Strong R S K A a t := by
  induction t using Nat.strong_induction_on generalizing A a with
  | h t ih =>
    match t with
    | 0 => exact strong_small _ _ _ _ _ _ (by omega)
    | 1 => exact strong_small _ _ _ _ _ _ (by omega)
    | t+2 =>
      have prev : ∀ v < t+2, ∀ B : Finset ℕ, B ⊆ range M →
          M ≤ B.card + (S-v) → Good R B a v := by
        intro v hv B hB hd
        exact (ih v hv (by omega) B hB hd a ha (by omega)).1
      have stay := ih t (by omega) (by omega) A hA (by omega) a ha (by omega)
      have move := stay.2.2 (by omega)
      have nextA := ih t (by omega) (by omega) A hA (by omega) (a+1) (by omega) (by omega)
      have prevT : ∀ u, u+2 = t → Tail R A (a+1) u := by
        intro u hu
        exact (ih u (by omega) (by omega) A hA (by omega) (a+1) (by omega) (by omega)).2.1
      have core := coreGain R M S a t A ht (by omega) (by omega) (by omega) hM hA hc prev prevT
      have extra := weightedPairs R M S a t 1 A _ ht hA hc prev
        (wideFits M S R a (by omega) (by omega) (by omega) hM)
      have good := mark_control R a t A core move nextA.2.1 (F_step R A a t)
      have pay := smoothed R S a t A ht (by omega) (by omega) extra stay.1.1 move good
      refine ⟨good, pay_tail R a t A good.1 pay nextA.2.1, ?_⟩
      intro hshift
      have two := ih t (by omega) (by omega) A hA (by omega) (a+2) (by omega) (by omega)
      exact pay_move R a t A nextA.1.1 two.1.1 pay

theorem result : ∀ R K M t i : ℕ, 10*t ≤ K → K ≤ R → R+7*t+1 ≤ M →
    0 ≤ (∑ b ∈ range (t/2+1),
      (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b *
        (X^((t-2*b).choose 2) * qbinom M (t-2*b))).coeff i := by
  intro R K M t i hK hR hM
  have h := (short R M t K hK hR hM t le_rfl (Finset.range M) (by rfl)
    (by simp) K le_rfl (by omega)).1.1 i
  have he (b : ℕ) := E_range M (t-2*b) (by omega)
  simpa only [F, he] using h

end WindowTen

theorem OMA.solution : OMA.R_mo_85863_R2_H2_R1_H2_R1.H1 := WindowTen.result
