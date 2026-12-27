import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1
import Mathlib

/-!
# From an integer-interval increment to the higher-order affine step

The two inputs separate the no-wrap identity for cubes from the analytic
density increment. In integer coordinates a cube is specified by its
origin and the s adjacent vertices. Only these s+1 points need be summed
over the interval, since the function is zero elsewhere.

The quantitative input uses Chapman and Prendiville, On the Ramsey number
of the Brauer configuration, section 3, equation (3.4), with d=s-1.
We use a sufficient threshold based on the trivial bound M^(s+1) for
the interval cube count. The proof checks the full tower comparison and
discards one point to convert the usual zero-based progression to b+t*q
with t starting at one and b nonnegative.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R2
open Finset

private theorem orderBounds (k : ℕ) (hk : 6 ≤ k) :
    let s := max 2 (if Odd k then k-2 else k-1)
    5 ≤ s ∧ s+1 ≤ k := by
  dsimp only
  split <;> simp only [Nat.odd_iff] at * <;> omega

private theorem towerRoom (k s : ℕ) (hs : s+1 ≤ k) :
    3 + 10*k*2^(s+2^(s+9)) ≤ 2^(3*2^(k+7)) := by
  have small := Nat.lt_two_pow_self (n := k)
  have cap : 3 + 10*k ≤ 2^(k+4) := by
    rw [pow_add]
    omega
  have expBound : k+4+(s+2^(s+9)) ≤ 3*2^(k+7) := by
    have mid : 2^(s+9) ≤ 2^(k+8) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add 2 k 8] at mid
    rw [pow_add 2 k 7]
    omega
  have pos : 0 < (2:ℕ)^(s+2^(s+9)) := by positivity
  calc
    _ ≤ (3+10*k)*2^(s+2^(s+9)) := by nlinarith only [pos]
    _ ≤ 2^(k+4)*2^(s+2^(s+9)) := Nat.mul_le_mul_right _ cap
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) expBound

private theorem threshold {k : ℕ} (hk : 6 ≤ k) :
    ((2:ℝ)^(8*k))⁻¹ < 1 / (4096 * ((k+1 : ℕ):ℝ)^3 * (2:ℝ)^k) := by
  have size : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  rw [one_div]
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  push_cast
  calc
    _ ≤ 4096*((2:ℝ)^k)^3*2^k := by gcongr
    _ = 2^(12+k*3+k) := by rw [pow_add,pow_add, pow_mul]; norm_num
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The explicit inverse-theorem constant at epsilon = 2^(-8k)
is at least twice the increment demanded by the iteration. -/
theorem margin {k s : ℕ} (hk : 6 ≤ k) (hs : s+1 ≤ k) :
    2 * ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹ ≤
    (1/4:ℝ) * (((2:ℝ)^(8*k))⁻¹ / (8*((s+1:ℕ):ℝ)))^(2^(s+2^(s+9)) : ℕ) := by
  have small : ((s+1:ℕ):ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast hs.trans (Nat.lt_two_pow_self (n := k)).le
  have factor : 8*((s+1:ℕ):ℝ) ≤ (2:ℝ)^(2*k) := by
    calc
      _ ≤ 8 * (2:ℝ)^k := by gcongr
      _ = 2^(3+k) := by rw [pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have lower : ((2:ℝ)^(10*k))⁻¹ ≤ ((2:ℝ)^(8*k))⁻¹ / (8*((s+1:ℕ):ℝ)) := by
    rw [div_eq_mul_inv,← mul_inv,inv_le_inv₀ (by positivity) (by positivity),
      show 10*k = 8*k+2*k by omega,pow_add]
    gcongr
  let e : ℕ := 2^(s+2^(s+9))
  have power := pow_le_pow_left₀ (by positivity) lower e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left power (by norm_num : (0:ℝ) ≤ 1/4))
  rw [inv_pow, ← pow_mul]
  have room : (2:ℝ)^(3+10*k*e) ≤ 2^(2^(3*2^(k+7)) : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (towerRoom k s hs)
  rw [pow_add] at room
  field_simp
  linarith only [room]

/-- Trim the first point of an ordinary progression. A length of at least
twice the target absorbs both the lost point and its possible contribution. -/
theorem trim (M : ℕ) (ψ : ℕ → Fin 2) (δ θ η : ℝ)
    (hm : 1 ≤ (M:ℝ)) (hd : 0 ≤ δ) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (room : 2*θ ≤ η) (reserve : θ⁻¹ ≤ θ*(M:ℝ)^θ)
    (a q L : ℕ) (hq : 0 < q)
    (inside : ∀ i < L, 1 ≤ a+i*q ∧ a+i*q ≤ M)
    (long : η*(M:ℝ)^η ≤ (L:ℝ))
    (dense : δ+η ≤ (((range L).filter fun i => ψ (a+i*q)=0).card:ℝ) / L) :
    ∃ b q m : ℕ, 0 < q ∧ (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      θ*(M:ℝ)^θ ≤ (m:ℝ) ∧
      δ + θ ≤ (((Icc 1 m).filter (fun t => ψ (b+t*q) = 0)).card : ℝ) / m := by
  have lower : 2 * (θ*(M:ℝ)^θ) ≤ (L:ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul room (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
      (by positivity) (by linarith)).trans long
  have base : 1 ≤ θ*(M:ℝ)^θ := (one_le_inv₀ ht).mpr ht1 |>.trans reserve
  have large : 2 ≤ L := by exact_mod_cast (by linarith : (2:ℝ) ≤ L)
  have diff : 1 ≤ θ*(L:ℝ) := by
    have r : θ⁻¹ ≤ (L:ℝ) := by linarith
    simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ ht).mp r
  have len : ((L-1:ℕ):ℝ) = (L:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  refine ⟨a,q,L-1,hq,fun i _ hi => inside i (by omega),by rw [len]; linarith,?_⟩
  let good := fun i : ℕ => ψ (a+i*q)=0
  have cover : (range L).filter good ⊆ insert 0 ((Icc 1 (L-1)).filter good) := by
    intro i hi
    obtain ⟨lt,col⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    by_cases h : i=0
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),col⟩))
  have drop : (((range L).filter good).card:ℝ) ≤
      (((Icc 1 (L-1)).filter good).card:ℝ)+1 := by
    exact_mod_cast (card_le_card cover).trans (card_insert_le _ _)
  have full := (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < L))).mp dense
  apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < L-1))).mpr
  rw [len]
  change (δ+η)*(L:ℝ) ≤ (((range L).filter good).card:ℝ) at full
  change (δ+θ)*((L:ℝ)-1) ≤ (((Icc 1 (L-1)).filter good).card:ℝ)
  linarith only [full,drop,diff,hd,ht,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) L)]

/-- Unwrap supported cyclic cubes. The adjacent vertices determine all
other vertices. In the interval a modular parallelogram is an integer one. -/
def H1 : Prop :=
  ∀ s M P : ℕ, 2*M < P+1 → ∀ f : ℕ → ℝ,
    let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then f x.val else 0
    let G : ℤ → ℝ := fun z => if 1 ≤ z ∧ z ≤ M then f z.toNat else 0
    (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)) =
    ∑ x : Fin M, ∑ y : Fin s → Fin M,
      ∏ J : Finset (Fin s), G ((x.val:ℤ)+1+∑ j ∈ J, ((y j).val-(x.val:ℤ)))

/-- Quantitative local inverse statement on an integer interval, with
ordinary zero-based progressions and the constant of equation (3.4). -/
def H2 : Prop :=
  ∀ s M : ℕ, 5 ≤ s → 1 ≤ M → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ ψ : ℕ → Fin 2,
    let δ := (((Icc 1 M).filter fun t => ψ t = 0).card : ℝ) / M
    let G : ℤ → ℝ := fun z =>
      if 1 ≤ z ∧ z ≤ M then (if ψ z.toNat = 0 then 1 else 0) - δ else 0
    let η := (1/4:ℝ) * (ε / (8*((s+1:ℕ):ℝ)))^(2^(s+2^(s+9)) : ℕ)
    (M:ℝ)^(s+1)*ε^(2^s) <
      (∑ x : Fin M, ∑ y : Fin s → Fin M,
        ∏ J : Finset (Fin s), G ((x.val:ℤ)+1+∑ j ∈ J, ((y j).val-(x.val:ℤ)))) →
    ∃ a q L : ℕ, 0 < q ∧ (∀ i < L, 1 ≤ a+i*q ∧ a+i*q ≤ M) ∧
      η*(M:ℝ)^η ≤ (L:ℝ) ∧
      δ+η ≤ (((range L).filter fun i => ψ (a+i*q)=0).card:ℝ) / L

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1.H2 := by
  intro unwrap inverse k hk
  dsimp only
  intro M P floor reserve _prime lower _upper ψ energy
  let θ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹
  let s := max 2 (if Odd k then k-2 else k-1)
  let ε := ((2:ℝ)^(8*k))⁻¹
  let δ := (((Icc 1 M).filter fun t => ψ t = 0).card : ℝ) / M
  let f : ℕ → ℝ := fun x => (if ψ x = 0 then 1 else 0) - δ
  let η := (1/4:ℝ) * (ε / (8*((s+1:ℕ):ℝ)))^(2^(s+2^(s+9)) : ℕ)
  have Mpos : 0 < M := (show 0 < 2^500 by positivity).trans_le ((le_max_left _ _).trans floor)
  have εpos : 0 < ε := by unfold ε; positivity
  have εsmall : ε ≤ 1/2 := by
    unfold ε
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have θpos : 0 < θ := by unfold θ; positivity
  have θsmall : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs : 5 ≤ s ∧ s+1 ≤ k := orderBounds k hk
  have strong := inverse s M hs.1 Mpos ε εpos εsmall ψ
  dsimp only at strong
  have identity := unwrap s M P lower f
  dsimp only [f] at identity
  rw [← identity] at strong
  have transfer : (M:ℝ)^(s+1)*ε^(2^s) <
      ((P+1:ℕ):ℝ)^(s+1) * (1/(4096*((k+1:ℕ):ℝ)^3*(2:ℝ)^k))^(2^s) := by
    have size : (M:ℝ) ≤ ((P+1:ℕ):ℝ) := by exact_mod_cast (show M ≤ P+1 by omega)
    have smaller := pow_lt_pow_left₀ (threshold hk) εpos.le (show (2:ℕ)^s ≠ 0 by positivity)
    exact (mul_lt_mul_of_pos_left smaller (by positivity : 0 < (M:ℝ)^(s+1))).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) size _) (by positivity))
  obtain ⟨a,q,L,hq,inside,long,dense⟩ := strong (transfer.trans_le (not_lt.mp energy))
  exact trim M ψ δ θ η (by exact_mod_cast (show 1 ≤ M from Mpos)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    θpos θsmall (margin hk hs.2) reserve a q L hq inside long dense

end OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R2
