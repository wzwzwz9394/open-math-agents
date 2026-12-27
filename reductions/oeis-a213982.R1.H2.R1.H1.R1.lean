import OMAReductions.R_oeis_a213982_R1_H2_R1
import Mathlib

-- Reduction oeis-a213982.R1.H2.R1.H1.R1 of step oeis-a213982.R1.H2.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356102

/-!
# Short-window variance from unweighted pair counts

The second input only counts ordered pairs from the finite prime sample
within a given distance. The diagonal is included. We ask for an upper
bound at sufficiently large fixed multiples of log N, with no uniformity
in the scale as N grows. This input is conjectural.

A pair at distance d can occur together in at most (L-d)₊ windows.
Majorize this triangular weight by a staircase with J equal steps.
Taking a finite intersection of eventual estimates costs a factor
1 + 1/J in the second moment. The first moment loses at most L²
at the left boundary, and never needs any primes beyond the sample.
-/

namespace OMA.R_oeis_a213982_R1_H2_R1_H1_R1

open Filter Finset
open scoped Topology

/-- Upper half of the asymptotic for the nth prime. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (Nat.nth Nat.Prime N : ℝ) ≤ (1+δ) * (N * Real.log N)

/-- Upper pair estimate at large fixed integer scales. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
      if |(p i : ℝ) - p j| ≤ r * Real.log N then (1:ℝ) else 0) ≤
        2 * (1+δ) * r * N

lemma first_mass (p : ℕ → ℕ) (hp : StrictMono p) (N L : ℕ) :
    ((N:ℝ)-L)*L ≤ ∑ x ∈ range (p N),
      (((range (N+1)).filter fun i => x < p i ∧ p i ≤ x+L).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ (∑ _i ∈ Ico L N, (L:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [sub_le_iff_le_add]
      exact_mod_cast (show N ≤ N-L+L by omega)
    _ ≤ ∑ i ∈ Ico L N, ∑ x ∈ range (p N),
        if x < p i ∧ p i ≤ x+L then (1:ℝ) else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hil,hin⟩ := mem_Ico.mp hi
      have hpi : L ≤ p i := hil.trans (hp.id_le i)
      have hin' := hp hin
      rw [sum_boole]
      have he : (range (p N)).filter (fun x => x < p i ∧ p i ≤ x+L) = Ico (p i-L) (p i) := by
        ext x
        simp only [mem_filter,mem_range,mem_Ico]
        omega
      rw [he,Nat.card_Ico, Nat.sub_sub_self hpi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro i hi; simp only [mem_Ico,mem_range] at *; omega)
      (fun _ _ _ => sum_nonneg fun _ _ => by split <;> norm_num)

lemma stairs (d B : ℝ) (J : ℕ) (hd : 0 ≤ d) (hb : 0 ≤ B) :
    (J:ℝ)*B-d ≤ ∑ j ∈ range J, if d ≤ ((j:ℝ)+1)*B then B else 0 := by
  induction J with
  | zero => simp [hd]
  | succ J ih =>
    rw [sum_range_succ,Nat.cast_succ]
    split
    · linarith
    · have h : 0 ≤ ∑ j ∈ range J, if d ≤ ((j:ℝ)+1)*B then B else 0 :=
        sum_nonneg fun _ _ => by split <;> positivity
      linarith

lemma overlap (a b X L J : ℕ) (B : ℝ) (hb : 0 ≤ B) (hl : (L:ℝ) ≤ J*B) :
    (∑ x ∈ range X, (if x < a ∧ a ≤ x+L then (1:ℝ) else 0) *
      (if x < b ∧ b ≤ x+L then (1:ℝ) else 0)) ≤
    ∑ j ∈ range J, if |(a:ℝ)-b| ≤ ((j:ℝ)+1)*B then B else 0 := by
  let S := (range X).filter fun x => (x < a ∧ a ≤ x+L) ∧ (x < b ∧ b ≤ x+L)
  have he : (∑ x ∈ range X, (if x < a ∧ a ≤ x+L then (1:ℝ) else 0) *
      (if x < b ∧ b ≤ x+L then (1:ℝ) else 0)) = (S.card : ℝ) := by
    unfold S
    rw [← sum_boole]
    exact sum_congr rfl fun x _ => by split_ifs <;> grind
  rw [he]
  have hi : S ⊆ Ico (max a b-L) (min a b) := by
    intro x hx
    simp only [S,mem_filter,mem_range,mem_Ico] at *
    omega
  have hs := card_le_card hi
  rw [Nat.card_Ico] at hs
  by_cases h : S.card = 0
  · rw [h,Nat.cast_zero]
    exact sum_nonneg fun _ _ => by split <;> positivity
  refine le_trans ?_ (stairs _ B J (abs_nonneg _) hb)
  rw [le_sub_iff_add_le]
  apply le_trans _ hl
  rw [abs_eq_max_neg,add_max]
  apply max_le
  · linarith [show (S.card:ℝ)+a ≤ (L:ℝ)+b by exact_mod_cast (show S.card+a ≤ L+b by omega)]
  · linarith [show (S.card:ℝ)+b ≤ (L:ℝ)+a by exact_mod_cast (show S.card+b ≤ L+a by omega)]

lemma rotate_sum (X Y : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ range X, ∑ i ∈ range Y, ∑ j ∈ range Y, f x i j) =
    ∑ i ∈ range Y, ∑ j ∈ range Y, ∑ x ∈ range X, f x i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma second_mass (p : ℕ → ℕ) (N L J : ℕ) (B : ℝ)
    (hb : 0 ≤ B) (hl : (L:ℝ) ≤ J*B) :
    (∑ x ∈ range (p N),
      (((range (N+1)).filter fun i => x < p i ∧ p i ≤ x+L).card : ℝ)^2) ≤
    ∑ k ∈ range J, B * (∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
      if |(p i:ℝ) - p j| ≤ ((k:ℝ)+1)*B then (1:ℝ) else 0) := by
  conv_lhs => simp only [← sum_boole, sq, sum_mul]
  conv_lhs => simp only [mul_sum]
  conv_rhs => simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [rotate_sum,rotate_sum J]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => overlap _ _ _ _ _ B hb hl

lemma steps_sum (J : ℕ) :
    (∑ k ∈ range J, ((k:ℝ)+1)) * 2 = J * ((J:ℝ)+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma lower_first (p : ℕ → ℕ) (hp : StrictMono p) (M : ℕ) (hm : 0 < M)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      let L := ⌊(M:ℝ)*Real.log N⌋₊
      (1-δ)*M*(N*Real.log N) ≤ ∑ x ∈ range (p N),
        (((range (N+1)).filter fun i => x < p i ∧ p i ≤ x+L).card : ℝ) := by
  let L := fun N : ℕ => ⌊(M:ℝ)*Real.log N⌋₊
  have ha : Tendsto (fun N : ℕ => (L N : ℝ) / Real.log N) atTop (𝓝 (M:ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop (Nat.cast_nonneg M)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : Tendsto (fun N : ℕ => (L N : ℝ) / N) atTop (𝓝 0) := by
    have h := log_power 1 M 1 (by norm_num)
    simp only [pow_one,Real.rpow_one] at h
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
    exact div_le_div_of_nonneg_right
      (Nat.floor_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))) (by positivity)
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hb).mul ha
  rw [sub_zero,one_mul] at ht
  have hlt : (1-δ)*M < (M:ℝ) := by nlinarith [show 0 < (M:ℝ) by positivity]
  filter_upwards [ht.eventually (lt_mem_nhds hlt),eventually_gt_atTop 1] with N hn hN
  refine le_trans ?_ (first_mass p hp N (L N))
  have hlog := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < N*Real.log N)).mp
  apply le_trans (le_of_lt hn)
  apply le_of_eq
  field_simp

lemma upper_second (h₂ : H2) (δ : ℝ) (hd : 0 < δ) :
    let p := Nat.nth Nat.Prime
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      let L := ⌊(M:ℝ)*Real.log N⌋₊
      (∑ x ∈ range (p N),
        (((range (N+1)).filter fun i => x < p i ∧ p i ≤ x+L).card : ℝ)^2) ≤
        (1+2*δ) * M^2 * (N*Real.log N) := by
  intro p
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.1 (h₂ δ hd)
  let K := K₀+1
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1+δ)/δ)
  have hj : 0 < J := by exact_mod_cast (lt_trans (by positivity) hJ : 0 < (J:ℝ))
  have hmesh : (1+δ) * ((J:ℝ)+1) ≤ (1+2*δ)*J := by
    linarith [(div_lt_iff₀ hd).mp hJ]
  have hscale : ∀ᶠ N : ℕ in atTop, ∀ k ∈ range J,
      (∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        if |(p i : ℝ) - p j| ≤ ((k:ℝ)+1)*(K*Real.log N) then (1:ℝ) else 0) ≤
        2*(1+δ)*((k:ℝ)+1)*K*N := by
    rw [eventually_all_finset]
    intro k _
    have h := hK₀ ((k+1)*K) (by unfold K; nlinarith)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc] using h
  refine ⟨J*K,by unfold K; positivity,?_⟩
  filter_upwards [hscale] with N hn
  have hlog := Real.log_natCast_nonneg N
  let B := (K:ℝ)*Real.log N
  have hb : 0 ≤ B := by unfold B; positivity
  have hL : (⌊((J*K:ℕ):ℝ)*Real.log N⌋₊:ℝ) ≤ J*B := by
    rw [Nat.cast_mul,mul_assoc]
    exact Nat.floor_le (by positivity)
  refine (second_mass p N _ J B hb hL).trans ?_
  calc
    _ ≤ ∑ k ∈ range J, B * (2*(1+δ)*((k:ℝ)+1)*K*N) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hn k hk) hb
    _ = ((1+δ) * ((J:ℝ)+1)) * (J * (K:ℝ)^2 * (N*Real.log N)) := by
      calc
        _ = (∑ k ∈ range J, ((k:ℝ)+1)) * 2 * (B*(1+δ)*K*N) := by
          rw [sum_mul, sum_mul]
          exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [steps_sum]; unfold B; ring
    _ ≤ ((1+2*δ) * J) * (J * (K:ℝ)^2 * (N*Real.log N)) :=
      mul_le_mul_of_nonneg_right hmesh (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

lemma centered (F : ℕ → ℝ) (X : ℕ) (M δ A : ℝ) (hm : 0 ≤ M)
    (hx : (X:ℝ) ≤ (1+δ)*A)
    (h₁ : (1-δ)*M*A ≤ ∑ x ∈ range X, F x)
    (h₂ : (∑ x ∈ range X, (F x)^2) ≤ (1+2*δ)*M^2*A) :
    (∑ x ∈ range X, (F x-M)^2) ≤ M^2*(5*δ*A) := by
  have he : (∑ x ∈ range X, (F x-M)^2) =
      (∑ x ∈ range X, (F x)^2) - 2*M*(∑ x ∈ range X, F x) + X*M^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [← sum_mul,← mul_sum]
    ring
  rw [he]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*M),
    mul_le_mul_of_nonneg_right hx (sq_nonneg M)]

theorem main : H1 → H2 → OMA.R_oeis_a213982_R1_H2_R1.H1 := by
  intro h₁ h₂ ε he
  let δ := ε/5
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hm,hs⟩ := upper_second h₂ δ hd
  have hf := lower_first _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime) M hm δ hd
  refine ⟨M,hm,?_⟩
  filter_upwards [h₁ δ hd,hf,hs] with N hx hlow hupp
  let p := Nat.nth Nat.Prime
  let L := ⌊(M:ℝ)*Real.log N⌋₊
  let F := fun x : ℕ => (((range (N+1)).filter fun i => x < p i ∧ p i ≤ x+L).card : ℝ)
  have h := centered F (p N) M δ (N*Real.log N) (by positivity) hx hlow hupp
  rw [show 5*δ = ε by unfold δ; ring] at h
  exact h
end OMA.R_oeis_a213982_R1_H2_R1_H1_R1
