import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The fixed-point certificate uses the arctangent and logarithm bounds from the R2 branch. -/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H1

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h
  linarith

-- Section 1: Pure-integer alternating arctan series and pi enclosure

private def evalAtan (k pairs : ℕ) : ℤ × ℤ :=
  let k2 := k * k
  let u0 := S / k
  match (Nat.rec (u0, u0 + 1, 0, 0, 0, 0) (fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let ul1 := acc.1 / k2
    let uh1 := acc.2.1 / k2 + 1
    (ul1 / k2, uh1 / k2 + 1, acc.2.2.1 + acc.1 / d0, acc.2.2.2.1 + acc.2.1 / d0 + 1,
      acc.2.2.2.2.1 + ul1 / d1, acc.2.2.2.2.2 + uh1 / d1 + 1)) pairs : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) with
  | (_, uh, evl, evh, odl, odh) =>
    let last := uh / (4 * pairs + 1) + 1
    ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + (last : ℤ))

private lemma evalAtan_spec (k pairs : ℕ) (hk : 2 ≤ k) :
    ((evalAtan k pairs).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ ((evalAtan k pairs).2 : ℝ) := by
  let k2 := k * k
  let u0 := S / k
  let step : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Nat.rec (u0, u0 + 1, 0, 0, 0, 0) (fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let ul1 := acc.1 / k2
    let uh1 := acc.2.1 / k2 + 1
    (ul1 / k2, uh1 / k2 + 1, acc.2.2.1 + acc.1 / d0, acc.2.2.2.1 + acc.2.1 / d0 + 1,
      acc.2.2.2.2.1 + ul1 / d1, acc.2.2.2.2.2 + uh1 / d1 + 1))
  let x : ℝ := 1 / (k : ℝ)
  have hk_pos : 0 < k := by omega
  have hk2_pos : 0 < k2 := Nat.mul_pos hk_pos hk_pos
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk1
  have hx2 : x ^ 2 = 1 / ((k2 : ℕ) : ℝ) := by
    dsimp only [x, k2]; push_cast; ring
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have hspec (n : ℕ) :
      ((step n).1 : ℝ) ≤ (S : ℝ) * x ^ (4 * n + 1) ∧
      (S : ℝ) * x ^ (4 * n + 1) ≤ ((step n).2.1 : ℝ) ∧
      ((step n).2.2.1 : ℝ) ≤ ∑ i ∈ range n, (S : ℝ) * f (2 * i) ∧
      ∑ i ∈ range n, (S : ℝ) * f (2 * i) ≤ ((step n).2.2.2.1 : ℝ) ∧
      ((step n).2.2.2.2.1 : ℝ) ≤ ∑ i ∈ range n, (S : ℝ) * f (2 * i + 1) ∧
      ∑ i ∈ range n, (S : ℝ) * f (2 * i + 1) ≤ ((step n).2.2.2.2.2 : ℝ) := by
    induction n with
    | zero =>
      change ((u0 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * 0 + 1) ∧
        (S : ℝ) * x ^ (4 * 0 + 1) ≤ ((u0 + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * f (2 * i) ∧
        ∑ i ∈ range 0, (S : ℝ) * f (2 * i) ≤ ((0 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * f (2 * i + 1) ∧
        ∑ i ∈ range 0, (S : ℝ) * f (2 * i + 1) ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_add, pow_one, le_refl,
        and_true]
      constructor
      · simpa only [u0, x, mul_one_div] using nat_div_le_real S k hk_pos
      · simpa only [u0, x, mul_one_div, Nat.cast_add, Nat.cast_one] using
          real_div_le_nat_div_add_one S k hk_pos
    | succ n ih =>
      obtain ⟨hul, huh, hevl, hevh, hodl, hodh⟩ := ih
      set st := step n
      have hpow1 : x ^ (4 * n + 3) = x ^ (4 * n + 1) * x ^ 2 := by ring
      have hpow2 : x ^ (4 * (n + 1) + 1) = x ^ (4 * n + 3) * x ^ 2 := by ring
      have hul1 : ((st.1 / k2 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * n + 3) := by
        calc ((st.1 / k2 : ℕ) : ℝ) ≤ (st.1 : ℝ) / (k2 : ℝ) := nat_div_le_real st.1 k2 hk2_pos
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2, mul_one_div]
          _ ≤ ((S : ℝ) * x ^ (4 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hul (sq_nonneg x)
          _ = (S : ℝ) * x ^ (4 * n + 3) := by rw [hpow1, mul_assoc]
      have huh1 : (S : ℝ) * x ^ (4 * n + 3) ≤ ((st.2.1 / k2 + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (4 * n + 3) = ((S : ℝ) * x ^ (4 * n + 1)) * x ^ 2 := by rw [hpow1, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right huh (sq_nonneg x)
          _ = (st.2.1 : ℝ) / (k2 : ℝ) := by rw [hx2, mul_one_div]
          _ ≤ ((st.2.1 / k2 : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one st.2.1 k2 hk2_pos
          _ = ((st.2.1 / k2 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hul2 : (((st.1 / k2) / k2 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * (n + 1) + 1) := by
        calc (((st.1 / k2) / k2 : ℕ) : ℝ) ≤ ((st.1 / k2 : ℕ) : ℝ) / (k2 : ℝ) := nat_div_le_real _ k2 hk2_pos
          _ = ((st.1 / k2 : ℕ) : ℝ) * x ^ 2 := by rw [hx2, mul_one_div]
          _ ≤ ((S : ℝ) * x ^ (4 * n + 3)) * x ^ 2 := mul_le_mul_of_nonneg_right hul1 (sq_nonneg x)
          _ = (S : ℝ) * x ^ (4 * (n + 1) + 1) := by rw [hpow2, mul_assoc]
      have huh2 : (S : ℝ) * x ^ (4 * (n + 1) + 1) ≤ (((st.2.1 / k2 + 1) / k2 + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (4 * (n + 1) + 1) = ((S : ℝ) * x ^ (4 * n + 3)) * x ^ 2 := by rw [hpow2, mul_assoc]
          _ ≤ ((st.2.1 / k2 + 1 : ℕ) : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right huh1 (sq_nonneg x)
          _ = ((st.2.1 / k2 + 1 : ℕ) : ℝ) / (k2 : ℝ) := by rw [hx2, mul_one_div]
          _ ≤ (((st.2.1 / k2 + 1) / k2 : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ k2 hk2_pos
          _ = (((st.2.1 / k2 + 1) / k2 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hd0 : 0 < 4 * n + 1 := by omega
      have hd1 : 0 < 4 * n + 3 := by omega
      have hfev : (S : ℝ) * f (2 * n) = ((S : ℝ) * x ^ (4 * n + 1)) / ((4 * n + 1 : ℕ) : ℝ) := by
        dsimp only [f]; rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega, mul_div_assoc]
      have hfod : (S : ℝ) * f (2 * n + 1) = ((S : ℝ) * x ^ (4 * n + 3)) / ((4 * n + 3 : ℕ) : ℝ) := by
        dsimp only [f]; rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega, mul_div_assoc]
      have ht0l : ((st.1 / (4 * n + 1) : ℕ) : ℝ) ≤ (S : ℝ) * f (2 * n) := by
        rw [hfev]
        exact (nat_div_le_real _ _ hd0).trans (div_le_div_of_nonneg_right hul (by positivity))
      have ht0h : (S : ℝ) * f (2 * n) ≤ ((st.2.1 / (4 * n + 1) + 1 : ℕ) : ℝ) := by
        rw [hfev]
        exact (div_le_div_of_nonneg_right huh (by positivity)).trans
          ((real_div_le_nat_div_add_one _ _ hd0).trans_eq (by push_cast; rfl))
      have ht1l : (((st.1 / k2) / (4 * n + 3) : ℕ) : ℝ) ≤ (S : ℝ) * f (2 * n + 1) := by
        rw [hfod]
        exact (nat_div_le_real _ _ hd1).trans (div_le_div_of_nonneg_right hul1 (by positivity))
      have ht1h : (S : ℝ) * f (2 * n + 1) ≤ (((st.2.1 / k2 + 1) / (4 * n + 3) + 1 : ℕ) : ℝ) := by
        rw [hfod]
        exact (div_le_div_of_nonneg_right huh1 (by positivity)).trans
          ((real_div_le_nat_div_add_one _ _ hd1).trans_eq (by push_cast; rfl))
      refine ⟨hul2, huh2, ?_, ?_, ?_, ?_⟩
      · change ((st.2.2.1 + st.1 / (4 * n + 1) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hevl ht0l
      · change _ ≤ ((st.2.2.2.1 + st.2.1 / (4 * n + 1) + 1 : ℕ) : ℝ)
        rw [sum_range_succ]
        exact (add_le_add hevh ht0h).trans_eq (by push_cast; ring)
      · change ((st.2.2.2.2.1 + (st.1 / k2) / (4 * n + 3) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hodl ht1l
      · change _ ≤ ((st.2.2.2.2.2 + (st.2.1 / k2 + 1) / (4 * n + 3) + 1 : ℕ) : ℝ)
        rw [sum_range_succ]
        exact (add_le_add hodh ht1h).trans_eq (by push_cast; ring)
  have ha : Antitone f := by
    intro i j hij; dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  have hlo := ha.alternating_series_le_tendsto hconv pairs
  have hhi := ha.tendsto_le_alternating_series hconv pairs
  have hpair (n : ℕ) : ∑ i ∈ range (2 * n), (-1) ^ i * f i =
      (∑ i ∈ range n, f (2 * i)) - (∑ i ∈ range n, f (2 * i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      simp [pow_mul, pow_succ]; ring
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  obtain ⟨_, huh, hevl, hevh, hodl, hodh⟩ := hspec pairs
  have hlast : (S : ℝ) * f (2 * pairs) ≤ (((step pairs).2.1 / (4 * pairs + 1) + 1 : ℕ) : ℝ) := by
    have hf : (S : ℝ) * f (2 * pairs) = ((S : ℝ) * x ^ (4 * pairs + 1)) / ((4 * pairs + 1 : ℕ) : ℝ) := by
      dsimp only [f]; rw [show 2 * (2 * pairs) + 1 = 4 * pairs + 1 by omega, mul_div_assoc]
    rw [hf]
    exact (div_le_div_of_nonneg_right huh (by positivity)).trans
      ((real_div_le_nat_div_add_one _ _ (by omega)).trans_eq (by push_cast; rfl))
  have hlo' : (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - ∑ i ∈ range pairs, f (2 * i + 1)) ≤
      (S : ℝ) * Real.arctan x := by
    rw [← hpair]; exact mul_le_mul_of_nonneg_left hlo hSpos
  have hhi' : (S : ℝ) * Real.arctan x ≤
      (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs)) := by
    have hsum : ∑ i ∈ range (2 * pairs + 1), (-1) ^ i * f i =
        (∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs) := by
      rw [sum_range_succ, hpair]; simp [pow_mul]
    rw [← hsum]; exact mul_le_mul_of_nonneg_left hhi hSpos
  rw [mul_sub, mul_sum, mul_sum] at hlo'
  rw [mul_add, mul_sub, mul_sum, mul_sum] at hhi'
  rcases hst : step pairs with ⟨ul, uh, evl, evh, odl, odh⟩
  rw [hst] at hlast hevl hevh hodl hodh
  have heval : evalAtan k pairs =
      ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + ((uh / (4 * pairs + 1) + 1 : ℕ) : ℤ)) := by
    unfold evalAtan
    change (match step pairs with
      | (_, uh, evl, evh, odl, odh) =>
        let last := uh / (4 * pairs + 1) + 1
        ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + (last : ℤ))) = _
    rw [hst]
  rw [heval]
  dsimp only
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  exact ⟨(sub_le_sub hevl hodh).trans hlo', hhi'.trans (add_le_add (sub_le_sub hevh hodl) hlast)⟩


private def piLo : ℕ := 0xc3784ea2d97e87700688f53ab4035d014b50ba58f4f7a8f174197ca7c9460c4659c334470f349313facbff84b843d3b5a65e3a0099621cefdd6de919b3437e5e13bbe1114e095c67126a88b2b776c1d785b38a70b1c4119e7baf6e41d0be2821c2c0818c986e2521de91c80f5eec8876e409634dfc7f94318a02edc1c6bee7d4871f414acef155dc111fb61544ca39a2e72be0f14180f028b7e43f1d63b02835b8d876573707b6dd0fff7bedb23e0a2e9b5bc2f59bcf7113a0287116f6e166dfd57b728691ce8e1e680f07d318d3d21a28fca68dddcf1c96f68a7448050e56d90069ec7323502dc1f7c90a570eb7daeb344191d78fb5eff15c3c5fefac2167738a361dbe0b3acd15e1c589c63901267f452375aab40912b1d3de5ec5bdb28bce5741413518
private def piHi : ℕ := piLo + 8900
private def a5Lo : ℤ := 0xc482e371abe2ecb286a664a055a43cb14d211b79349c0173ab377400a52602b55c36d0e379a4f9dcb61f933a868a1a580614d93b8d80b1d0f496206f2f39e7ae2311240d39f7a6a3afe66f133cf828df8995f69e41bf629586b06acb74b0fd762f428aee946b0c2e6b3abc8d56e23141d595698c3bc83ad4329ee97274986003668945a509c9648ffbff2c1759da8d22a97f6137aa415d08c1fa743db977ef2ca6ccce069091199195165b8d36d35ff065c8f2229cb333dae04dab8db75d75331427e70fda1856d4a4c487457cd9ca98034eab0400b7fdbf0ecaf71b10e834064d4713eb471c9c4740b39f8e505830ffdc009766d2b61e6cb1499fe09ec43ebfb0f528fca523ad7abce466beb20bf7ac11b454d1857ffef9608f3726fa3625badb812e12a
private def a5Hi : ℤ := a5Lo + 517
private def a239Lo : ℤ := 0x42a533b4991950a0075bd9686837ec007418480fe916208dc77dd636f7fd9bc09ce7271a9c19b22ed4e4ed739191a897eda7cebd07a53845ca0dd55efd9a5403d550befafb928f275ef998216059c200f89b0b63fed43dc2c03f2268fcb5551b2082587eff39c3232a3d1f7dfd6a32bc63018f8fd229a8aa26feec2b765e0bb7da81168eb603acfab7dd80854414dff094e0119a301b3802858d481571f1bdbb7d15ebd66258ad2145b7e7e1255570729b4bcb4038f0b1d0094e9db01f0394cfab1d225212722d8f2d5fdc99017e1f7694811d88ba384a061020b4c2f6774b533749de08f31ba1523aa54dd068158529efc163d0c00b9ed5434ffc3ca8b5d309afc2cfa67a381936c7b73e1e42b44b332437c9b45dbb11e32c36184f20e67b210ffb36c5
private def a239Hi : ℤ := a239Lo + 157

private theorem evalAtan_5 : evalAtan 5 255 = (a5Lo, a5Hi) := by
  dsimp -iota only [evalAtan, a5Lo, a5Hi, S]; decide +kernel

private theorem evalAtan_239 : evalAtan 239 76 = (a239Lo, a239Hi) := by
  dsimp -iota only [evalAtan, a239Lo, a239Hi, S]; decide +kernel

private theorem pi_bounds :
    (piLo : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ (piHi : ℝ) := by
  have h5 := evalAtan_spec 5 255 (by decide)
  have h239 := evalAtan_spec 239 76 (by decide)
  rw [evalAtan_5] at h5
  rw [evalAtan_239] at h239
  dsimp only at h5 h239
  have hmach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi : (S : ℝ) * Real.pi =
      16 * ((S : ℝ) * Real.arctan (1 / (5 : ℝ))) - 4 * ((S : ℝ) * Real.arctan (1 / (239 : ℝ))) := by
    have h1 : (5 : ℝ)⁻¹ = 1 / (5 : ℝ) := by ring
    have h2 : (239 : ℝ)⁻¹ = 1 / (239 : ℝ) := by ring
    rw [h1, h2] at hmach
    linarith [congrArg (fun z : ℝ => 4 * (S : ℝ) * z) hmach]
  have hloZ : (piLo : ℤ) ≤ 16 * a5Lo - 4 * a239Hi := by
    dsimp only [piLo, a5Lo, a239Hi]; decide +kernel
  have hhiZ : 16 * a5Hi - 4 * a239Lo ≤ (piHi : ℤ) := by
    dsimp only [piHi, a5Hi, a239Lo]; decide +kernel
  have hloR : (piLo : ℝ) ≤ 16 * (a5Lo : ℝ) - 4 * (a239Hi : ℝ) := by exact_mod_cast hloZ
  have hhiR : 16 * (a5Hi : ℝ) - 4 * (a239Lo : ℝ) ≤ (piHi : ℝ) := by exact_mod_cast hhiZ
  rw [hpi]
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hloR, hhiR]


-- Section 2: Chunked anchor sum sum_{k=2}^{5500} arctan(1/k)

private def pairsFor (k : ℕ) : ℕ :=
  if k ≤ 2 then 590
  else if k ≤ 3 then 373
  else if k ≤ 4 then 296
  else if k ≤ 5 then 255
  else if k ≤ 7 then 229
  else if k ≤ 10 then 198
  else if k ≤ 15 then 172
  else if k ≤ 25 then 149
  else if k ≤ 50 then 127
  else if k ≤ 100 then 105
  else if k ≤ 200 then 90
  else if k ≤ 350 then 78
  else if k ≤ 550 then 71
  else if k ≤ 900 then 66
  else if k ≤ 1500 then 61
  else if k ≤ 3000 then 57
  else 52

private def chunkAtan (start cnt : ℕ) : ℤ × ℤ :=
  Nat.rec (0, 0) (fun i acc =>
    match evalAtan (start + i) (pairsFor (start + i)) with
    | (b1, b2) => (acc.1 + b1, acc.2 + b2)) cnt

private lemma chunkAtan_spec (start cnt : ℕ) (hs : 2 ≤ start) :
    ((chunkAtan start cnt).1 : ℝ) ≤
      ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ∧
    ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ≤
      ((chunkAtan start cnt).2 : ℝ) := by
  induction cnt with
  | zero => simp [chunkAtan]
  | succ m ih =>
    have hb := evalAtan_spec (start + m) (pairsFor (start + m)) (by omega)
    rcases hbeq : evalAtan (start + m) (pairsFor (start + m)) with ⟨b1, b2⟩
    rw [hbeq] at hb
    have hstep : chunkAtan start (m + 1) = ((chunkAtan start m).1 + b1, (chunkAtan start m).2 + b2) := by
      change (match evalAtan (start + m) (pairsFor (start + m)) with | (b1, b2) => ((chunkAtan start m).1 + b1, (chunkAtan start m).2 + b2)) = _
      rw [hbeq]
    rw [hstep, sum_range_succ]
    dsimp only
    rw [Int.cast_add, Int.cast_add]
    exact ⟨add_le_add ih.1 hb.1, add_le_add ih.2 hb.2⟩


private theorem chunkAtan_succ (a n : ℕ) :
    chunkAtan a (n+1) =
      ((chunkAtan a n).1 + (evalAtan (a+n) (pairsFor (a+n))).1,
       (chunkAtan a n).2 + (evalAtan (a+n) (pairsFor (a+n))).2) := by
  cases h : evalAtan (a+n) (pairsFor (a+n)) with
  | mk lo hi =>
    change (match evalAtan (a+n) (pairsFor (a+n)) with
      | (b₁,b₂) => ((chunkAtan a n).1+b₁, (chunkAtan a n).2+b₂)) = _
    rw [h]

private theorem chunkAtan_add (a m n : ℕ) :
    chunkAtan a (m+n) =
      ((chunkAtan a m).1 + (chunkAtan (a+m) n).1,
       (chunkAtan a m).2 + (chunkAtan (a+m) n).2) := by
  induction n with
  | zero => simp [chunkAtan]
  | succ n ih =>
    rw [Nat.add_succ, chunkAtan_succ, chunkAtan_succ (a+m), ih]
    simp only [add_assoc]

private def acLo_0 : ℤ := 0x905f8cabf6f48154e210505d76da0f4c7a5392484c008c61c2028d0574ae85f4ab1b3c21c0e19728c300b384f32181b048fe8711c89180dbc402f668e3231f592ec45a8adbc8cc3e73d7d9bf89e1ccbfc7cce2756e0282096849bafef402dec3b6293b6a3bb8790db796b104db445cf0a0458c7d2eeb94be3b67145bc419dbea07d3939a2fbc3d9cc61ceb97fb813acc739742d7c1c4fa02f9b3f63714442df7130f004b3ca922081ec67bc15323db5d92a1ae8853eec08a7f33082f9888aa1709856c28d1ad0a2bd5f4ba09403a1fb302271f940a5241485281a9a4a3f924deb1f23a9d4b3c6d2d8523b71eb357adffbc7a301d747400a86a5c102f607fdf2af6d479c361f0c23eff6eb2bb0e80d709654e55f7a16b19d1ec2cfe76818d983cd85bb633e1
private def acHi_0 : ℤ := acLo_0 + 7228
private theorem anchorChunk_0 : chunkAtan 2 15 = (acLo_0, acHi_0) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_0, acHi_0, S]; decide +kernel
private def acLo_1 : ℤ := 0x46c70b2603dcca8e0a11059b91f77a096294e1546ce4e86b519eb1e752ae4a8e930e81415f0c49400f9f037e11a6fec901f132ef39869660913663d6c837e6e77bcd285daccc2af0eeb1579c2f083bab81dafc1c91933de9477fe33d23b7869e43eb5ca2a898dbea6d2196c6b1fc845e886d404e24d46b8dc31a0fa648d0d06dabbd1a882db4cf19c5a8704d5dbc8966a309fcabbe99a1914c07492199e49d256038febb71bdc352f61514a39307d6c4d800f37e7b71093718eb1377c5914b814bfaaea5af8c14fdf27b64e0e6027300b7e24bf9d4314295859263c5b80703e28a254f6e116f5a8a6b6e1a872102965234bf2ed766a82cefe67df3b1b77da637b21537df0b862443afdc0ceecb440fade087c266fff2462606027a7b8ffb4f032ea52909f3
private def acHi_1 : ℤ := acLo_1 + 9424
private theorem anchorChunk_1 : chunkAtan 17 35 = (acLo_1, acHi_1) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_1, acHi_1, S]; decide +kernel
private def acLo_2 : ℤ := 0x2a3612a3c5edd4d72410ff0f2c8266ea3ce62d1512eae4c85257a6d0fe39c6357d2b6132c5e190e35849379a6fc1e64de28200cac260635173d1b2d3c4de8baefb87b205f197eeb272697ffbcd278cb36537e6c023a1f91230cc06b964abf2362473e758b12fd170d03c71a0d2a1c04dead45bb471e08ac8026524e2342e222137a881ca70614f4be5bc821e2e81fc16c191e5bd13771204327b571b850979e0b2006ff5a6309a11a47cbe5a386c5509514823421a2309ecb573b6123793a9c7fdba32f2c4f192e6e905e8431b18111ab70fecff18a85547728b9947d48e20f2e2e4fb0a2c787d9770d7f6a388019f0adc19382a5c85ec4a871f55e25e56efe7c95e6b269e8e5e47c3b555f152ef9043dbf94c9a9e3bd5bd34d4b5e577c53210cbbd639bfb
private def acHi_2 : ℤ := acLo_2 + 10702
private theorem anchorChunk_2 : chunkAtan 52 50 = (acLo_2, acHi_2) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_2, acHi_2, S]; decide +kernel
private def acLo_3 : ℤ := 0x18eb8b329c5ee93933c2981873abba8f0f6de4dc66cdd61cf9b9d7823d306ef5e7382b87474897c7ce7e52050e50d5e6a9e7e110267c9d7d3f813342fd8980db41bc5b28a019dd771288ff0188a2e7fbd31c1ad5e9f54fc074382613c7c718a1d444d4528933f56350dbd45d8dc98d0582c2de7c061204c613f619a235ac0494a5e253d4e8b656df6df4bcd07f3028a39e74c2de4ec29aa6ef735e4b6abbded5338e03c31a906f84890d9e695dcbc03de4386b184a84abb2eb36b6458c541903cf1eef0e90046de2ca664e2944a8578b13a0b8e5701954c5c1d9cde8c1d6d53d727efe42351b84f946c165a2d136ea13f44bbb37aff23614e398d2f24a95a1a7df2be5e9afc8cc46c1b3079bdff09a14efe83896c4c5908bef21ffb66ac6d05da09ff56950
private def acHi_3 : ℤ := acLo_3 + 9227
private theorem anchorChunk_3 : chunkAtan 102 50 = (acLo_3, acHi_3) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_3, acHi_3, S]; decide +kernel
private def acLo_4 : ℤ := 0x11bec1501d309e2fdc5a70389fe4f5b44e650445062ff1a6710d7418c4eabf36e5a6e8a0da9a7d56ef58b0857aa8429123c1dbb55ce6dece62e1738d5467970ff55a05605aad1e6817bc864448b6c9c97332c2e74a264b5516cf12def1b74de5b72a91cd06736450bd7b017a297da1f2955b75e9b1bdbc4e29e849bd40213c22266e151586d4f8c0b4b1b8c396ee2753b454371547316665c95b48c3491ec5f0550e34899082a68192a18b04b5994de05c35c035f0766212101a5f8ed714a5e171fa295902690de6457bfc3003673981455fa5032ab6c47b85e6506b54152daadee74508e3c6ddc71f361ebc88377a5ef7e925d10555d84800ded47bcad69131835c7503f8b2983fb2765b8542a6eefc1e0a557e58490c27886690a2b4167efe5b5c85103b
private def acHi_4 : ℤ := acLo_4 + 9185
private theorem anchorChunk_4 : chunkAtan 152 50 = (acLo_4, acHi_4) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_4, acHi_4, S]; decide +kernel
private def acLo_5 : ℤ := 0xdca8a94684850ee099c2844272fc00014ddd258b1529616a23ab3db1f54ebb295b23730e59b2e700cfb72c61a6612c0b76b5e1187acc57f06754f5da227a722aea3ece023e6756e50141abf3c8a108bbfaeb6469bb20affe23678d92ce3f498a872d4198891d8e650597aed47b9860a8253061f6c2cb8f0a8df9c8a81c6c688c4126ce6360635640ba10846811e29c3ca245ea4100f04f1d89d7cd65a159ae67607988121277760bed12f65f314c0f3c2410e0efc2bfc89b53ac13b2b4c6e02fac23a7e1223a5bc6210601e1eb557f6c2fff6cce3ebff154724d28c734d212b60157f532957afa705805837f1e5a7ff2641fb87f3b2373ea13b9be0f85adcb09027a5c8590c0c2d7194d92f8b0011362f333720d2e274682d850a631993671edc6447fd85
private def acHi_5 : ℤ := acLo_5 + 8018
private theorem anchorChunk_5 : chunkAtan 202 50 = (acLo_5, acHi_5) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_5, acHi_5, S]; decide +kernel
private def acLo_6 : ℤ := 0xb4838422aa6dcecab2dd18ba050be8bf355408976dcf315bdf1f983ac1af250421944fd68f16f77f38bc2d6f4e78d66330f68ee2d988590b1476261e2b3323b5aa540ea6554300fcc669093e06ecee00d196956fc7edf7a94b4f315b412accb7cd303818dfb2e39b72d5b39610278cdc6cc73ae4f2b496583ea62979df3b6416b88432dfc8964eae4af33387c38fbc1f83b0e5e0bc17bf33868f15e0540fbf398a233de3ecfc8fdf726899f3f4cf30fd8835940501b7091c85f63d77aad1f7d6f28ffee9e543be9200379524cfe7b4621e49e0aef266687c1ba95062fa3c571eda18fec62370400bf54e87423a7755dad99bba0b695984c9ea78c5f75d6143c6f44e67e6b1cdd7b8eaced79d1061fded95ac46831d4763c2c95258709ff31a4d06b68ab21
private def acHi_6 : ℤ := acLo_6 + 8029
private theorem anchorChunk_6 : chunkAtan 252 50 = (acLo_6, acHi_6) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_6, acHi_6, S]; decide +kernel
private def acLo_7 : ℤ := 0x98c07111a336d10bd3ad16db7a4fa95acc7faab85a5437ddaef532efeaf6ca1fc2b2d040ef3d4a07b06e2b9016370293cf17145953efb22d0a38833b6d2d86b22eaac659971b7aaf13c6cc301bbff69d1d1693c66aaeaf58cd3dace2a0561b4b4b50abcd9080b22e344321ded6320f5e3d54b388e297ceea72a899f6dc40c5d95b361b2c27c62c93369e7db402b31ee11fbcbd2bd04c1613024e77bb464b3bf42bbb3293c70b5a98023fe291eb8e9029e73214751372439bc40505a437faf3f515bc22bbd0fda3290e98687f8d2e2cfeb3d583d148c45e2569e12dea9a92c33488e4e3df64c2cdf5f15f6ac7cf0e73294d22382fdd38394f63ac49ea8f31b96ed69eaf387727ffc711f89406af776a61853fbf6dbda210ab5ae2e2a7c27e723e9cd506f9a
private def acHi_7 : ℤ := acLo_7 + 8021
private theorem anchorChunk_7 : chunkAtan 302 50 = (acLo_7, acHi_7) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_7, acHi_7, S]; decide +kernel
private def acLo_8 : ℤ := 0x8466d1b00e9cedff226cf9338e7a43e26e5725c6ed8edb56a57fbcf1e12448d32345da86584718355dad7fe10c6bd4cbe75e0619c7f17a1e31dee17737952fd98616c48bbc6bcf582f881fa7c185fa74a707324782589c34b9e3f705bcaa5680b3a3ac7410067484899f0d175273af2e5d8008bf11861f1108a31d31c79e2fcd8edcdd8d5f8a25f329ca62dd67ade8e3bc29fced32a18066c28a1da1bae6483fddda81e9ff1fa6bd1e9f68f7a79f53ed1ddbd9e206dc94b9476103c61de9fd5149b194e136aa9cb2107ca1832de8555163c6cdac9ecd9a3b8ca1c32ffee0a08be2d079905a94614e9e7335a4740efc92babff5127d329ae6ad008de3619227b1af3a96af2f0099d3897dcb18832dace5ca18052f808a6b73dc3cecc411ce3eb92e561b3ca
private def acHi_8 : ℤ := acLo_8 + 7312
private theorem anchorChunk_8 : chunkAtan 352 50 = (acLo_8, acHi_8) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_8, acHi_8, S]; decide +kernel
private def acLo_9 : ℤ := 0x74d77fe48f6c02246be33692020a29e60425464a1bdc11e2d1e2c9c98f9548c995ad11d39d3bc2398eb9ac4ba3904f7a7015984defd3af0b16240ae40b4a84693e30708fd6dd4925c447df606f928e7f4c3cc01bff7897c4abde26eda5fd0e9efee4eb1763d0e021b0aa6e5ff4dbf117a97bee32861446d486cb103deb8e169bfd1b7665c8d7facc05cf0eec742c320b39314d0d1aa081af149a7738d700115e4fee0e05ea543f65c3aa742256a1bde2e87624aa1e34aea52d603e4ce41f9694eb387cc6ae696b905ce0148f9309c0e1fc913372a5c62cd0e0b067f26af783d7cd483bd6b279be25c28ca37c3d164fcd06a8223fe583871d3bbb9ab52f3c18d41d1536ebb94ce849b20df2356f939c8b682dbd94b35f657691e4064527dfc11c452fcabdc
private def acHi_9 : ℤ := acLo_9 + 7341
private theorem anchorChunk_9 : chunkAtan 402 50 = (acLo_9, acHi_9) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_9, acHi_9, S]; decide +kernel
private def acLo_10 : ℤ := 0x688ebb4000071e6608dd779f77f4239cebea5a964e472dad01f9b39b865e11df3bec94a8668a3266e0ed30af402820828dab62717876c093e8f544a89c66612c02546154aef984d4c6c6c3d5633007e22fb9aa4c864f083a8b723000a5082adb085be92e5ea7a6b5fdf0e6b49642ec5cc90e990af29136c2f4dc331e3b6cb9ff0d2c4e4c544d6b14d15ec4eca141c90628a90b102367d507922d192f9863d903bc3937ec7e401d3fd0869425c75d9faed7fe1104d6102f7673b5b0b9b7f20275caa6e4ae5daaca4d38e060f9e0ee7acc53b600411f0cb96108f7e7e11c4e04f15d35bb910268a12ce0e83b7a571b39995e2d2e362efd9059af6d8ec524fc1a202814ad366465fa580bf8109605425af84d5e89925e17d542f6cc61add2e07afdf1b9315af
private def acHi_10 : ℤ := acLo_10 + 7319
private theorem anchorChunk_10 : chunkAtan 452 50 = (acLo_10, acHi_10) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, acLo_10, acHi_10, S]; decide +kernel
private def acLo_11 : ℤ := 0xb50216d3ad81b9cd125d66b3c4a1e1e766d343f8e218cf8c0eeb4853228a810f5d5df064c8036b4d9d9f88869ac390662e46a4cb5853edf75c1f3a6809c6037ac26ee134a42786d0bb59317b9d8df0770a4548e2aa3d00b2b21609096811baac290d727dbe7b25c351024eff531dbaaac8da2028704b4dad3ea3efed0b5a9a90c319272f756da58ca051133bdf2b506f25458230b12099ddc8533939f31be47b168564a5b63204c517eea91374a9745c6fe5c28b45fa74ba0453e3e9394440270975b403748b95182a3a146167c97705e75ab43f2f4e4a92a4a8f31be378bd1dd28aff8c118f467c70d3acc15d140b79606186e461afeba93080f3c8c6dcbd01db1c8cd0bdb16133aba163f021928fc81eebdcb1536082a0c5eed088698006ed253135b2b
private def acHi_11 : ℤ := acLo_11 + 14136
private def anchorLo_11_0 : ℤ := 0x5e9cc2918ec26603fcbf45a3480f2587dcaf5e696167085c7ae26e2f835211fead1cff3b85861fc1eda2cb19bb197972c41494b058d2d6e29fd275002c537bea00479d0b74d4ad891fd45941f6d0a1478a1d47a163e500bf18e5ce164fa8b721c84e8160af690c828add59375b4fb4501c87cd88e2406596a9b115c779d94b1ada877ec6be1725d739268a9b45d3b2e337b11652972760756a246c2a94e3693d461ed7936c9419c4a7362e7535cb2bc3eeb9f9bc3dc041ac46ed9cf7e2e1f62d28f3c1e45db048fee79dc2e63f1cb496d686e4a60d89e36d6c3193a612af5c1af9b3fe428d1c40c8040caba09e944195f3078d8fcffd4ff199a2a77757b42b828a00d2bf4ca349c823e620c546af8e2114e0f30a216f85e00181a3918b4467899798b37b5
private theorem anchorPart_11_0 : chunkAtan 502 50 = (anchorLo_11_0, anchorLo_11_0+7308) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_11_0, S]
  decide +kernel

private def anchorLo_11_1 : ℤ := 0x566554421ebf53c9159e21107c92bc5f8a23e58f80b1c72f9408da239f386f10b040f129427d4b8baffcbd6cdfaa16f36a32101aff811714bc4cc567dd728790c22744292f52d9479b84d839a6bd4f2f802801414657fff399303af31869038a60bef11d0f121940c624f5c7f7ce065aac52529f8e0ae81694f2da2591814f75e891a868b7567fb5672a88a099579d8bed946bde19f939685e2ecd0f5e387b3dd0668d12499deb0070b87a9e3ede4898812bc8cf083a330dbd6646f1566249f9e081f21f16db4c19429c517b28acc26f10d3cf9921c4672538775f75d0c96102d8d70149847305b46cc70120be7fc9e36d59f95491b29bb796de4c516f28917f511bba11710e176b87bb432adae301a70a0ae9a731f0fcc0c46d2cf6de3b9f638d9882376
private theorem anchorPart_11_1 : chunkAtan 552 50 = (anchorLo_11_1, anchorLo_11_1+6828) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_11_1, S]
  decide +kernel

private theorem anchorChunk_11 : chunkAtan 502 100 = (acLo_11, acHi_11) := by
  have split0 : chunkAtan 502 100 =
      ((chunkAtan 502 50).1+(chunkAtan 552 50).1, (chunkAtan 502 50).2+(chunkAtan 552 50).2) :=
    chunkAtan_add 502 50 50
  simp only [split0, anchorPart_11_0, anchorPart_11_1]
  dsimp only [acLo_11, acHi_11, anchorLo_11_0, anchorLo_11_1]
  decide +kernel
private def acLo_12 : ℤ := 0x991af219bd9a8de229fd14a3e9b102da9446f4e254ab411d85ee7d0b939f0b947803eb86ee94d2171b09db7d1453617554bdf0db5a4a7bae991f9279bc12382bb003831ff218ba06f417b0b4db5caa8719a01387ff8468648d8a4539cb2dd521169fc4af659714ad47e00e7754e0634c07554d2db4b2dc0fdb01a26b151bf353b8aa3c2645c79edc6103f074886ca19ac73e595a3806cd1847e1ed555c7884bb4c75641c86d72768f8ab385873dacfe1c2f065d65a010700dafbabec278ce1b2d23ef5403d6a4b64e0ee54555fc47d5b207b2c9a8d669d680cc7a08b1c98fd31020d1e0cc29d7fb4ff3f67008d3e1019a9b09f9e22d392e87d3d98465a50e1df1f485774fd02a54d077efc49b9c06900e6bd1f38e4c9b5e26ce7779df026c192ef7ed9acc
private def acHi_12 : ℤ := acLo_12 + 13639
private def anchorLo_12_0 : ℤ := 0x4f7e39a4455e35abb251707148c36eeb71d4bec900dd960f9d099650e8d33372abe4683280a9ac778e43a964b6540af07aab0c3006e2b5ab394d095cad5f9f431b25347888467dc006ea998072a826cb5bf36bda4e8918ef636643bab42f86b79da0ad9f6ef028eb4b56e90350796490ed87f9185f79dacb464a71b74a4f38fe4adad7a322a7b2e2c415bf9d76c6ab0232c74a22e8c01ddc96ae07174146d298f25a37471564d166f78b1ac0c4eec25c76e5945965073c61c86b052b6676a9ee84c8e442389f2f44248e36e22a9855998a8a1d4a6941e3ed163319fbc57fd83f50c804dca5f9d2ed2b3f4dd677f075e5093454797e0dc9ebe9430d6dd02d86f2da6f9a82bd9abb4c7225f79bd5b9b625a3099b028fa97ed553a77176733bdea70d090b79c
private theorem anchorPart_12_0 : chunkAtan 602 50 = (anchorLo_12_0, anchorLo_12_0+6826) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_12_0, S]
  decide +kernel

private def anchorLo_12_1 : ℤ := 0x499cb875783c583677aba432a0ed93ef2272361953cdab0de8e4e6baaacbd821cc1f83546deb259f8cc632185dff5684da12e4ab5367c6035fd2891d0eb298e894de4ea769d23c46ed2d173468b483bbbdaca7adb0fb4f752a24017f16fe4e6978ff170ff6a6ebc1fc8925740466febb19cd54155539014494b730b3caccba556dcf6483231febf99cee30d711a5f69894770f374f46af3bb133e63e1b31b2225a1b2cd57172560201201d97aeec0d854c0ad17cf4f9ca9f1290a6c0c11637c44d7610fe04cb1c20bc601d73352c27c195f10f502424b97af694868f571924f1b14519301ca3acc7d400192a154d9a34a07c4b24a4c5c8fc93fa8ad88a235aec44d8bcf23f67ea00955904ade406b2db43b384365520370d194006277ceae2ebe275ce330
private theorem anchorPart_12_1 : chunkAtan 652 50 = (anchorLo_12_1, anchorLo_12_1+6813) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_12_1, S]
  decide +kernel

private theorem anchorChunk_12 : chunkAtan 602 100 = (acLo_12, acHi_12) := by
  have split0 : chunkAtan 602 100 =
      ((chunkAtan 602 50).1+(chunkAtan 652 50).1, (chunkAtan 602 50).2+(chunkAtan 652 50).2) :=
    chunkAtan_add 602 50 50
  simp only [split0, anchorPart_12_0, anchorPart_12_1]
  dsimp only [acLo_12, acHi_12, anchorLo_12_0, anchorLo_12_1]
  decide +kernel
private def acLo_13 : ℤ := 0x84aabfbcaf8de8ae8c89ee9b26589da993210c1248cb0846c2a63ea26355c4dfb34ca3398e516c093dc24bee35d67a2ba1514705ae0f69bcb206453f9384f993369bb75918ae33ce7dc5c1ca336e45433dbb72b00979ec1b8219c54a68f4c0010c71425be65991b521bb74cd50316d3af4aa2b87e7c326fc0e4557d84ae6f939498d550044d730761a96770ce3073b4b1c6c8ee0c2a40698e995852d8a7e68668b4cfde9d02ea6903fe3126c21fddb4d81bd404b7c93a168638f12ed86a559079630cc8cb48eb83b0e539df2fe170e7f88c9385b0a1b0fd425fe8cc98b15282be796502eb868882e626f20ce2a44b01bd03c998aee83dbd7cca133fd4cf864248c67f69a042b43b93a16990b3f41802b12825b7621b81102852b29fb08171e5d8f279857f
private def acHi_13 : ℤ := acLo_13 + 13630
private def anchorLo_13_0 : ℤ := 0x448ab5108ef10450096323e3cd69f4fa34d85ba83173900a53b6e2c9f84dade44b848f01c732d81aa2d7e4644ea0a48022205da3b01c2e7e82efd527402c63caf4e2f01cad00a7285a7bce18baa4aa57d28e44cd8e3aa643e8ef6057773d9554ed92919815805fd3d135475e1eac07557086fa3d2e9c3790731b3ef3a7dded60f40a988d24ab468bfbbd0fd4e5e240dc3837cb4dddf109f1fd7d771fc477c8ef0fb0ab9c2c90ba58c12a3fcd901f3f623cdef6e25b94203d225c3de02baecbe6980abc7c1757d45bdc803ddf7e2722e39c58891ffd130a18651a14c71d2a62e089d116421b91b30c933570ab5397651375ceb363bb53a8b0e3927f8fa1197abe1d56b131bafeabdadbb04fbc3d99ff6859c9a824a8ee4549e533855b96d7a0789d756e33a
private theorem anchorPart_13_0 : chunkAtan 702 50 = (anchorLo_13_0, anchorLo_13_0+6820) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_13_0, S]
  decide +kernel

private def anchorLo_13_1 : ℤ := 0x40200aac209ce45e8326cab758eea8af5e48b06a1757783c6eef5bd86b0816fb67c81437c71e93ee9aea6789e735d5ab7f30e961fdf33b3e2f167018535895c841b8c73c6bad8ca62349f3b178c99aeb6b2d2de27b3f45d7992a64f2f1b72aac1edeb0c3d0d931e150862d6f318565e58423314ab926ef6b9b2a18e4a3090bd85582bc73202be9ea1ed96737fd24fa6ee434c392e4b2fca6ec180e0dc6069f777b9c524da39dec377eb8d29e91de9beb44de496920ff812b4132d50d5af68d20fe2610109d36e3df31d360137fefeb9bec70af3b0d0805bbc0e478026deac54b5dc539ec9cd6d521cf39b022d6ad4b085a6de62733303326e90eb46dabdee9666f114568492c97de5e66494f01a780c2b8b8b35178c9cbb89ff7a49f713f7de4f1b22a245
private theorem anchorPart_13_1 : chunkAtan 752 50 = (anchorLo_13_1, anchorLo_13_1+6810) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_13_1, S]
  decide +kernel

private theorem anchorChunk_13 : chunkAtan 702 100 = (acLo_13, acHi_13) := by
  have split0 : chunkAtan 702 100 =
      ((chunkAtan 702 50).1+(chunkAtan 752 50).1, (chunkAtan 702 50).2+(chunkAtan 752 50).2) :=
    chunkAtan_add 702 50 50
  simp only [split0, anchorPart_13_0, anchorPart_13_1]
  dsimp only [acLo_13, acHi_13, anchorLo_13_0, anchorLo_13_1]
  decide +kernel
private def acLo_14 : ℤ := 0x750c5d5bfe8a23e48227ddc1ebe6d5f62f3b3c36d4cd6c77433f13a8b12c8f551d1e61092ca89fefb74ed81092d8899decfa841411b2d7ebadfdebfee3d7ce8f44ccb4b26f76b70c7059516f4adb79abd937b9da084f892df988a616f2d04475dc64375d21462bd4bba2e8ca2bb91c0d9eebf006dbd6ba5557c61c9e9fec172c76de233f4f7340ba7b2fa6ff11fea4af2d7d25526b82237c548051e9ec16e97a8de4e88146f0e27212b67d694ef03bb516814f82329de2b5503316f6fd8bed28c0012ed35a6c8217315b366fe8d08fc550cf3def65a776885e0f342a2f89b975ca01376b3889f3b285b16012a7a32e7ea57caf1aa2f6a736024fda775adccada64135f4752a3527afe7aff968eabb7e696d0a32cc20e271a59032d2fb0540a570130e2294
private def acHi_14 : ℤ := acLo_14 + 13616
private def anchorLo_14_0 : ℤ := 0x3c3e4faa94685c238cfee13a584f5a5f54f8fedb63923f298ee47d168d230a52bcc9dc5cc97c5c8c61c2be80a8eb7f9575b3ac4c8b7a8a662a79f14c140f531900dcc955456201412b35ca4cf9c19a97454ce42786b07df09ed74a3925852f7504bc188cd3732279488d4e7692e16ae0e89c2e1404919f4638abae5da2db22920698b6e9bf3b6b42410347ff8ea627f60a1aab896d0ea0ee0ae5d9312fcb0116ad4644f04cad6dd194fbaa7e4f3180b4a996863f609240d40040ea9f9d8e46b3947047dfbed402d5ef570557d5d88ce69d4c33645dda57f05f312e2ec2418a9e636732d100d5a200a4e0444e354b13856734c82127e4a711dc9cda285229e99104d480f38a1d3f0961d5ca0277586b65fa6d48dd51e4ed568405885cc05b00566edf205c2
private theorem anchorPart_14_0 : chunkAtan 802 50 = (anchorLo_14_0, anchorLo_14_0+6808) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_14_0, S]
  decide +kernel

private def anchorLo_14_1 : ℤ := 0x38ce0db16a21c7c0f528fc8793977b96da423d5b713b2d4db45a969224098502605484ac632c4363558c198fe9ed0a087746d7c786384d858383fab2cfc87b7643efeb5d2a14b5cb452387225119df1493ead5b2819f0b3d5ab15bddcd4b1500d7a81ed04dd3095b73159a5398d7b12cb64fc1f2d7451b0f1f1a6e40fd10f49a70456c559037d5783a2c5eff83587cb9236279c8fe73828e499a78b8bc4be863e09ea390fa4374a07dbad2eaffbebb006ceac942d20ba1e14ff22c575ffda6752b90e6f39b987f414204311812f802deb3830a8b07cd1e97fede05fb6d482ed7669a049a37b451b1e0d11bc472581af93e47e6f97b12002425b3004f08b2e1495f3ede53c88613719ca5359417534c809c635a4f702939c3d4fda4d2eff90a009251c1cd2
private theorem anchorPart_14_1 : chunkAtan 852 50 = (anchorLo_14_1, anchorLo_14_1+6808) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_14_1, S]
  decide +kernel

private theorem anchorChunk_14 : chunkAtan 802 100 = (acLo_14, acHi_14) := by
  have split0 : chunkAtan 802 100 =
      ((chunkAtan 802 50).1+(chunkAtan 852 50).1, (chunkAtan 802 50).2+(chunkAtan 852 50).2) :=
    chunkAtan_add 802 50 50
  simp only [split0, anchorPart_14_0, anchorPart_14_1]
  dsimp only [acLo_14, acHi_14, anchorLo_14_0, anchorLo_14_1]
  decide +kernel
private def acLo_15 : ℤ := 0x68b90afc56d637a01d276622c5fc2b7b65a1e4bdd02bf83fc86d7cd7532f4633108d366b88c85da307ad87e8b83299c66b95eaea08529fe7b178eb36e70be33bcaf86f4dc667964f9fdcdb83afe37d59e1cd791d4c30c3930b994df2f1fc6566afaa988bdfc2ba24a8d0ebdf116eb4df96befe8802d7773ae2fafc711abf4d3a5e74729301eeab2552221329759fe8ad0c7e368e97f5938f549eb5fd70cbfcca5af8d11cc55ba4a0248caf6ed4ddbc6b7713f39fad71d250462e56c26f99cc00c3ced43db0241d1d0137bb07a3758d1c3711d38602e9eb24a157ea48f8d2a685a52972c4d3e5551edc7438eb5ed8991a439b94e5c612d12e70bde3fd3b13b201bf6f16d4f800e71d21e399badd4473d1708ec4b710e7c0b5d8643f20cabb8239444ab60a4
private def acHi_15 : ℤ := acLo_15 + 12636
private def anchorLo_15_0 : ℤ := 0x35bce0bde7509df66b555aef6b805d368cfeec3883a0712583e8d77dde8e4f987f458f006e7bb9844dcbc20d9c495c5b2a20925c209af2374ded2bf928267b1a7a285eec7f4a3c2d324764a888418aae0a6052bbd0cddf8c231b9cc78bbbf3086781d760a17d69618b4ca6256a82f14edac3eceac19fce47835ea54f180bb18fb60b056c3bd8df3837ea3e6f59fe95e42abc40d5084db6d9608a2fd3850ca1dfd5b244b86c0022d67adf21182303f532a924a2b667f049f69bfa835d9023823d78adf9616d21aaab7a11ab5c186176fe6b8cb44362732a5125b682bca157c840c305cac1187dfb85207f00020ef0adc88ee51d2b8fa62d52d9cb8726c03170f2fcbb10349f6aecf41543857772d2d3c31ad8dbd0a76e474183bfd62ba0a282fa0068bf974
private theorem anchorPart_15_0 : chunkAtan 902 50 = (anchorLo_15_0, anchorLo_15_0+6323) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_15_0, S]
  decide +kernel

private def anchorLo_15_1 : ℤ := 0x32fc2a3e6f8599a9b1d20b335a7bce44d8a2f8854c8b871a4484a55974a0f69a9147a76b1a4ca41eb9e1c5db1be93d6b4175588de7b7adb0638bbf3dbee5682150d01061471d5a226d9576db27a1f2abd76d26617b62e406e87db12b6640725e4828c12b3e4550c31d8445b9a6ebc390bbfb119d4137a8f35f9c572202b39baaa8696d26c615cbed1a37d4ba1ba152c8e1c1f5b98fa7dcb5f4148629ebbf5aea85468c64595b81c9a9ad8e56b1d9c738cdef50e945818859aa33d364df7649c34b20dadc4302727187260fab8b14161dcb851f42a076c0d37ba1678c577ade44e223a803bb675999bbf538e94fe7eb51b4b677ba366ca3db96f25cd67ae2410ec2b406a05895fa290ca014436a71a00e55b5e8e66979797454a468f52a18ff3f43e1f6730
private theorem anchorPart_15_1 : chunkAtan 952 50 = (anchorLo_15_1, anchorLo_15_1+6313) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_15_1, S]
  decide +kernel

private theorem anchorChunk_15 : chunkAtan 902 100 = (acLo_15, acHi_15) := by
  have split0 : chunkAtan 902 100 =
      ((chunkAtan 902 50).1+(chunkAtan 952 50).1, (chunkAtan 902 50).2+(chunkAtan 952 50).2) :=
    chunkAtan_add 902 50 50
  simp only [split0, anchorPart_15_0, anchorPart_15_1]
  dsimp only [acLo_15, acHi_15, anchorLo_15_0, anchorLo_15_1]
  decide +kernel
private def acLo_16 : ℤ := 0x5ebf642e213db20cdbbc7f3c5adc871e6759bed48ea0e95ecb8e1164b489d55c11e60e034f8aeb07f977e6df0d07e4e9ab7ced4dd592c8bbc65cd470474294efddc27c3b853c26298bfed56e8c285ed34bf62884d38277ccb941be9e71b807bc79545a835c3ce9429bc319ada78d646ef73b01c787fd12a1377b909876068f487f80ddf4b364630139ef425d7f12dbf6d2a8b9013d6dcd64606a8bc3a879cbc5e745b574a44993448f503adffefb118c32fbef1edd51acf7d238bc881ac479e7ed4c9c39d16bc4cbbc99e2fde8609adcb4fa7a76c8c923a18bcb6a0d802bd8d613c3c1588c0fdc00d3f7c50a806f12a628633e49321c59f70c08aa6f0c63181e9a2d193eb718add5ffa919a24d19b37b2e15caefea451e0ebc07e659d878150e87462f495
private def acHi_16 : ℤ := acLo_16 + 12635
private def anchorLo_16_0 : ℤ := 0x3080259f732f99695f8518a758fe4b672e5ac6cb58c665b99972131e765f9ddef4407eb7c370c4aaf5a29559749e073ac5694beb5ded9c183be7782de73504c6f24cc0e79a8930ee5f4a43cd76cbd7bd320956b9379f4adaa811828089435ba52e6c538c9825e8ee8bdf6db609d4d8d9959d17cb97862616f23def0794f09356fece2d5966a7a3f1558af4c0ada64db62d493090c30f45ebd3022e09a855375e9a6ef505855139975d1238308cc309615fde8a7a208b0a50d37d91611d07a379e58d6b64fd7c8ceca5b899db910678376c57c720aca6cdc90ad1e6f4eddc36072d9bb363db57de4f820d22c14e78dfbf5ce348ef01940c7be153f3953edfa41fcce99c00517351d19bdf6416bdc0f5d9077d8a8e93bdaa5c2e4937841e347cd1a2cb6ab29
private theorem anchorPart_16_0 : chunkAtan 1002 50 = (anchorLo_16_0, anchorLo_16_0+6316) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_16_0, S]
  decide +kernel

private def anchorLo_16_1 : ℤ := 0x2e3f3e8eae0e18a37c37669501de3bb738fef80935da83a5321bfe463e2a377d1da58f4b8c1a265d03d551859869ddaee613a16277a52ca38a755c42600d9028eb75bb53eab2f53b2cb491a1155c871619ecd1cb9be32cf211303c1de874ac174ae806f6c41700540fe3abf79db88b95619de9fbf076ec8a453da190e115fbf180b2b09b4cbcbf0fe4644d9cd16c8e40a55f88707a5e87788d685dba002494674cd6c06f1ef859ad323e02af7238082ad31d64a4bcc6a2a6febb2b26fdbcd66e07bf30d4d3ef37df16e14922575a22a548a2b3561c2255d880f98318924fa2cee6280df4b0b7fdb151eaa24931f632e6cb7ff55a30884d7b2ab4b6d9cd8373fecd437d3e65a55c0463c9b58b8f58bda226984061568773b28dbeaed5ba43983ce47ac496c
private theorem anchorPart_16_1 : chunkAtan 1052 50 = (anchorLo_16_1, anchorLo_16_1+6319) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_16_1, S]
  decide +kernel

private theorem anchorChunk_16 : chunkAtan 1002 100 = (acLo_16, acHi_16) := by
  have split0 : chunkAtan 1002 100 =
      ((chunkAtan 1002 50).1+(chunkAtan 1052 50).1, (chunkAtan 1002 50).2+(chunkAtan 1052 50).2) :=
    chunkAtan_add 1002 50 50
  simp only [split0, anchorPart_16_0, anchorPart_16_1]
  dsimp only [acLo_16, acHi_16, anchorLo_16_0, anchorLo_16_1]
  decide +kernel
private def acLo_17 : ℤ := 0x5682328681361eb90cb283f20f04fd4f82f5113f4119e6f4a378dc4b174f47758fca28030babc1478dc171d97c18c26aa7c0f17a0d391e980a374a87975dc670a97adcf2825069c6b9b92095fc7691f74cb002c342bf28fb107031471ac630821f95d973596918f5c176166e028b4829f735ccb63a3797dae1fa3d3c9ce4c8f04dcbfeec75a3259c7d2c0e4bd252e0e6461c9c4f0a7cae50707b5a54b055ff046d53f4c98be68169c4830835eff683f2033ab4ceb1c8783dd44987649d414f10e99ed49a262d89df609ba631b982bab9fa0ffdfbead666aca90e638e5e2c1fd15641bac47fcd055586db887549d351a525d40efe04eecf40dddde29579e30217289a33f6d0c942a446c363589d4265f74a1844d5145759b18dbd6791b124a95c320072ff2
private def acHi_17 : ℤ := acLo_17 + 12654
private def anchorLo_17_0 : ℤ := 0x2c319481d7945eb61a368a7da8743a100f17e8d3153b2383b6cc12af7cc407ffb87b7699aaf79e42a3162975b38d52cad4ab90691cd9278d3973e66ccf0161451a8a3dddbab5b0b5ba64f7d2f25a92d31eba0d4347cdcf38fc7ad98e91f1722cbb0947c9612e51623e4ce72382ffc44bc0afe1d977bc461e5897737ec4e16ee77f9a226dd816e09c9ffc513626d6374771e56322ff9a72dbc7aab849723cdb997768f71928e819b68005f9239f9d0fa8c80270407c6a4bfc165acb9cf8171ab3b451ec7fd7da8ea4a8fa5f070098c1df847e70b5221656f5e87f69edecc7ba803491501ffbbccb4a603229134d25c25cbd38b281689d404319caa32a0e0c03e7d4a2d5fa600c05190d5f59c8ee457892664da7b124e10d3a152a93b73de3eb780000ca052
private theorem anchorPart_17_0 : chunkAtan 1102 50 = (anchorLo_17_0, anchorLo_17_0+6335) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_17_0, S]
  decide +kernel

private def anchorLo_17_1 : ℤ := 0x2a509e04a9a1c002f27bf9746690c33f73dd286c2bdec370ecacc99b9a8b3f75d74eb16960b42304eaab4863c88b6f9fd3156110f05ff70ad0c3641ac85c652b8ef09f14c79ab910ff5428c30a1bff242df5f57ffaf159c213f557b888d4be55648c91a9f83ac79383292f4a7f8b83de3685eadcc27b51bc8962c9bdd8035a08ce31dc7e9d8c44ffdd2fbd15ab7ca99ed437392c0ae23b74a8d0a20b3e19236af5eafdb062fe67b3447d0f12505974493b38448e355e2c41bdeebbc7a52a345d354ce81a4e52fb3ab7a1472ab8e9f8da75918d46c8c00fb6c08ef9a07164655121b06aa484103a0b26a95f61fcad8f48689b5c7c9c518efdc4133f6b6bd6fe2f53f75dfc70bd3d8b3964098faefced64e3ca9d23ef764c777892d3da7340bde431ffa8fa0
private theorem anchorPart_17_1 : chunkAtan 1152 50 = (anchorLo_17_1, anchorLo_17_1+6319) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_17_1, S]
  decide +kernel

private theorem anchorChunk_17 : chunkAtan 1102 100 = (acLo_17, acHi_17) := by
  have split0 : chunkAtan 1102 100 =
      ((chunkAtan 1102 50).1+(chunkAtan 1152 50).1, (chunkAtan 1102 50).2+(chunkAtan 1152 50).2) :=
    chunkAtan_add 1102 50 50
  simp only [split0, anchorPart_17_0, anchorPart_17_1]
  dsimp only [acLo_17, acHi_17, anchorLo_17_0, anchorLo_17_1]
  decide +kernel
private def acLo_18 : ℤ := 0x4f96a88c4c03fe6b106c158a513a4475069f6ea0b517012e5d5037c0f3090165a1ee866faadaf55c58a5441363ced03f4cff29f4b25f92db0718a48c26fde536a57ef498a1ef9e999aef0591a3ae025a39ded1fb177af64c3376d98a2b6b11dacb798daeaa135629c5e73aabbb8d65e4a1cc9a2be715e1b3b6acaf6cf1b9a1faf7b4c0db32fe2d9ffb56a1365f0b853d0715e3f88f26821905efb4aa4c9bd51e52e78d7e2892b6736fdaf04880c979d9922fb23f59a6dec1ad98005bee5f9b6852db76e68ec413140e4988637c8186284a14ab4b83f57998ea3b2883abdc91054b256f697361f08b4881f11ca0c21c53ec432dc97041b83f7dcb1157616127ad65342d6354347d537c30d2227a98232a728d24712294c67f902504d88213c7b5cb3916597
private def acHi_18 : ℤ := acLo_18 + 12652
private def anchorLo_18_0 : ℤ := 0x2896e2b9ac0220b30ae37646da7023020ee64fbe599ff8912384a9ced4526fcc7c5baec0b6de02475bb0db8e199f833f65b22adc610779e168e8c5561874037212f706d112cdfe33da8c736018de32ce4581465e49d15e9bc9d177ffe296f9f299911bec26f47f93ff3528f8704fb24bec50c035082851125f9970d02083cfd75979621e2386b8ed115eaad86b95720dc27adc38a741eaf7da7e90901428d0dac608b54d29bdc66da311a4b21e9dd001c49982655faeed688c0bec68d896722ad6993fda1c3aa64c4fd2721f17860323a6f4eef5451d9f52afb26f65900a0b506425fdfe920c082d2f58c5a6ef8091cdf61144fac43b09684d7b1afa4dc5753162f79df8c4b4e6728c1f4cb46f1df8040a79bb0779d0d7466efa2a30633643d254ccf15e5
private theorem anchorPart_18_0 : chunkAtan 1202 50 = (anchorLo_18_0, anchorLo_18_0+6333) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_18_0, S]
  decide +kernel

private def anchorLo_18_1 : ℤ := 0x26ffc5d2a001ddb805889f4376ca2172f7b91ee25b77089d39cb8df21eb691992592d7aef3fcf314fcf468854a2f4cffe74cff18515818f99e2fdf360e89e1c49287edc78f21a065c06292318acfcf8bf45d8b9ccda997b069a5618a48d417e831e871c2831ed695c6b211b34b3db398b57bd9f6deed90a157133e9cd135d2239e3b5ebd0f7774b2e9f7f65df376132f449b07bfe7e497212b71241a387304438cded830fed4f005ccc94b96622ba9d7cd962fd9f9f7f159218c13f315c9293d7c42370c72896cc7be77164464fb8304a31fbc563ed7da463a88b91e1bd285b4e6ff716ae155e85e19292b75b1418a85f631e8ceac06aed7304ff65d139bb27c023c8f6a8f7f96e0f011856e0b7a2b2668136969a8c3ef39212adaa81edd83e3766c24fb2
private theorem anchorPart_18_1 : chunkAtan 1252 50 = (anchorLo_18_1, anchorLo_18_1+6319) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_18_1, S]
  decide +kernel

private theorem anchorChunk_18 : chunkAtan 1202 100 = (acLo_18, acHi_18) := by
  have split0 : chunkAtan 1202 100 =
      ((chunkAtan 1202 50).1+(chunkAtan 1252 50).1, (chunkAtan 1202 50).2+(chunkAtan 1252 50).2) :=
    chunkAtan_add 1202 50 50
  simp only [split0, anchorPart_18_0, anchorPart_18_1]
  dsimp only [acLo_18, acHi_18, anchorLo_18_0, anchorLo_18_1]
  decide +kernel
private def acLo_19 : ℤ := 0x49b1aafa2f47d012010d78b6b497f2e334145ff338b104a3f6bc6d292601e2b15986c2e0169672870564c3685829c019be0c2911bd4e328e0219bb6acce11d12a341075239469c7567b8472818ebce479590a5171c521ec3f45afea627411a8ecf6de56ecf02b4d86ee5aab941b8448859a89017fe9fccc2451a58a7dbdbff7159ee4f61a85e3186492dd595dfa8089ce024bad10fae0fb9d858996afa8add0b27e0e1b2c1df2551f4584255ac1a4e63b9d1d693c4972a49a15659133d915fa2e7ea6f5d196e4ca9298098b75e0316d38d3a4b0dcd1d05658956956edc549b529f62487f724ef69818a056ea3b2cee46d852abc7bcb3106a8d072e503efedcf91be71aa5efa7b970b4d0a84790689f603442863a7dcf0b6efeac1362967cad9b0ea6c4a80
private def acHi_19 : ℤ := acLo_19 + 12634
private def anchorLo_19_0 : ℤ := 0x25875ca705a0a222a90776f8f9d062b875a01cd5240d1c02012975607336309644598bc35f9f22462e32ceb103871e4ab20cd7f2550006f818209607db05f7b70872f16c30fd4757bf97d6a5df7a7917496fe5e5fa902301ff3036841738f4d58376e949ff084da0f3d9ea6fe96fcea5bd3933b5b343701bf189da456305bcc815860025599f3350aee8b280aa98f2ebe5eb7c010c3b8eb79ae2821a8f2907d18ed01e6bdb84c727c97774fad60aab041d2d3c0f8c07c5960216ac1c87a1fdc36a96ba4421c79ffee29c2fa8d3aade967367fce3fc7270735995dcf0adef6901757e6c83a6ad38d5614aa1720ffd2e890e6d3e7ad37234832701eecadf0fb2706aaf978b70cc745799fc9ee18b15b8f00232a7003f5ddbafa319d2515dc43b68baff8d4c0
private theorem anchorPart_19_0 : chunkAtan 1302 50 = (anchorLo_19_0, anchorLo_19_0+6317) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_19_0, S]
  decide +kernel

private def anchorLo_19_1 : ℤ := 0x242a4e5329a72def580601bdbac7902abe74431e14a3e8a1f592f7c8b2cbb21b152d371cb6f75040d731f4b754a2a1cf0bff511f684e2b95e9f92562f1db255b9ace15e60849551da8207082397155304c20bf3121c1fbc1f52ac822100825b94bf6fc24cffa67377b0bc049584875e29c6f5c624b5c5ca653907e6278d642a944684f3c4ebefe359a452315350f15b0fa393ed0037281023d7617506b61d5399910c346e65a5e2a2ae0cd5ad60fa35f9ca49a84388f64b39f3facf6b5ef61df7d53b518f7a6acaa46e4690e8a58383d19d24e29d0aa94f22fc0b87e2e65325129e3dbfbcba1bdc2b755b5782b2fbfbdc9e56d4ce940dbe766053f855fef2a88b137831a7edb45191ad409660552e670320fdf3a3e712fbf5b92411138b8723253a7375c0
private theorem anchorPart_19_1 : chunkAtan 1352 50 = (anchorLo_19_1, anchorLo_19_1+6317) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_19_1, S]
  decide +kernel

private theorem anchorChunk_19 : chunkAtan 1302 100 = (acLo_19, acHi_19) := by
  have split0 : chunkAtan 1302 100 =
      ((chunkAtan 1302 50).1+(chunkAtan 1352 50).1, (chunkAtan 1302 50).2+(chunkAtan 1352 50).2) :=
    chunkAtan_add 1302 50 50
  simp only [split0, anchorPart_19_0, anchorPart_19_1]
  dsimp only [acLo_19, acHi_19, anchorLo_19_0, anchorLo_19_1]
  decide +kernel
private def acLo_20 : ℤ := 0x449cdd745b33437c3283440aa3c625340a9d50e147082b115cf3aab43864fbfe9bc8a98360c1865518ec081eb37de46ef65711117d59b75ad23bd4d71e77d7e013ed8edec9631452dd8f0dc27eeb79aa266517e1010c3ff46b236ba5a3703ff1757504e0b11e2035db3e8e6ccd46481f9c29f6014395b9c460512d426a79204cc26ed86261af818be19fd56f8e58d953ea164e4872e364a1aa7df3cb6d72a2da84dea5202f9b4f4042e4d0913302f5f9921442c8cec0c97b611dd9308af5005901a2b93e698501d7547810def4899862a985790d2996d8a949a77cc922c8071bd993dd223268b5a32614eb394ee2c697e08eb1b0a90a5e34edd607dde1153c7bfe662d26964fb7cbe71640eaf7fc493fac0633a73e41956f82581d0f36ddf6ef0db90bbc1
private def acHi_20 : ℤ := acLo_20 + 12601
private def anchorLo_20_0 : ℤ := 0x22e5ba27cf62dff53526dd8225774f34ce8bf11225b4980e32918e6d57970dda1cfe1ea4a5c7b9e3dbb677f5b00b59bec37e7530986a1277f89a1929696538301f631851c326544c7c0e8d993c04510abe355fc8cd4116a3067cb2651835255f68f59c7a175114859be66e9cd80196ed11d8bbbc12205454b3113a4aa6f29ab00412c2d34e9036efe2b347674869842b852a8a86176922eacffcd549104c21581150f951733e09f136897712e058ca989adc5cc87bc2e763d03846d847cccb47bfffb4d6ec3545d58f693ca9acb1974d72097a6b2f0d9faf3f0178d949e0649390875639f124e9731398f6b20806d44e7d0a7a7c44b667d409e5e807795903146bc4529fd1383ed11838c67943627b518729b3b31e3b2d98bdacb65d8ea205e8977f5908c
private theorem anchorPart_20_0 : chunkAtan 1402 50 = (anchorLo_20_0, anchorLo_20_0+6312) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_20_0, S]
  decide +kernel

private def anchorLo_20_1 : ℤ := 0x21b7234c8bd06386fd5c66887e4ed5ff3c115fcf215393032a621c46e0cdee247eca8adebaf9cc713d35902903728ab032d89be0e4efa4e2d9a1bbadb5129faff48a768d063cc0066180802942e7289f682fb81833cb295164a6b9408b3b1a920c7f686699cd0bb03f581fcff544b1328a513a453175656fad3ff2f7c386859cbe5c158f131f4a9bfeec8e0845ef552864ebc3c25b7a41b6da811e825d268182738dabcebc5d454f0c5b597e52aa2b60f737e60052fde21790e592584328351141a304677d4fbc01c50ed43547d80115377bfea1fa8938fa0aa603efd8e7a288490c86e84143cc30127bf48746dbf249638437346453f660e3f01fd667bc396792a1da86c51778facedd7a71b499cdee24dc7ff4200667d6c4ab66b1a83bf1067639b2b35
private theorem anchorPart_20_1 : chunkAtan 1452 50 = (anchorLo_20_1, anchorLo_20_1+6289) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_20_1, S]
  decide +kernel

private theorem anchorChunk_20 : chunkAtan 1402 100 = (acLo_20, acHi_20) := by
  have split0 : chunkAtan 1402 100 =
      ((chunkAtan 1402 50).1+(chunkAtan 1452 50).1, (chunkAtan 1402 50).2+(chunkAtan 1452 50).2) :=
    chunkAtan_add 1402 50 50
  simp only [split0, anchorPart_20_0, anchorPart_20_1]
  dsimp only [acLo_20, acHi_20, anchorLo_20_0, anchorLo_20_1]
  decide +kernel
private def acLo_21 : ℤ := 0x7c7c44478e4c5dea684d219e0267ec68d5a0436a1c20635c875723334eefcda64c7373fe918107cd55ab518a145ec96521087f99e31505b129ad7f40170a1b19b05c0f41038790589010513c7eb3fee0221f23a116ee2af58e4fb1e10156cf214758915c9350d303de0513ffd97e20b3dc12bafc573cae80f7360cdd27b2309dc00d4b407f818cf172d318d07baf70ab8a7cf1593866cd52906e1957a9f72ddd9c047e651158ba1d7bae87eb965f6c2d46f77a0ba71b4e16f6a086804e24637ff9939951e313fed45345a2b119ba2d2b9bea4f2280e9a2d2c4aee870769e2eb906e0106e79b5c8562fae2e8b9604c3a64e7a61a294ea8b9cf7d6dd62bf4d495a69182f0fefa41bb4f979552261ecaf60ffdbd6b88e14b4a5beb7c9df9cf1ec8d4dd3fa790
private def acHi_21 : ℤ := acLo_21 + 23665
private def anchorLo_21_0 : ℤ := 0x209c606377f1f70a11f12134521aaeb30dbb18bf15c9613a387d159e9cb5a35ef990477eab0e67fb6053848c865010d204ff9b4d8ef0ea5779866f77908fd9897073984910df5986cdd823cc3e56ee1167327294739d3889720f4d0264ad7d2d53cdc488c4969b73c23a6e0e10ddd58468d21c26391e1b9590a73485419d7515781c860a5f46f74c79ab65754c8a9bfce54e814fce186e687369917fdf601fecc5755be9105abdb4baa5c46306a401245c0fb19018d53f12b055bf52e33225f2578119e98a368bd28428253198f139375ea0fbc55b5435b444bb2c8ae6d5871a45781d36baa93bf9ea90d04e8ad99b7d0aab321859bf309f1b018184871922357905d046c27a969c48e5ab15764dfcf95c3a64c24b401a09ea2d02f3efc7eddb3c9cee624
private theorem anchorPart_21_0 : chunkAtan 1502 50 = (anchorLo_21_0, anchorLo_21_0+5911) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_21_0, S]
  decide +kernel

private def anchorLo_21_1 : ℤ := 0x1f938e4a6b2d6112d973d48434f01f63b9cd82679fd056de11a93fc31824c57e29d2c89e9445d8095dc1622b3584e8f680049e7cdea24ce2e5f9417121f05458c0e4239e08a4949ad330e9127a0791af6a363d047cf38030a98b59d01fa0d4d0c05c825f6d1296625394de2b81418df64a283c85a4a747d9e3eee0d23f5af13c63f4fd9753d7c6faa8713395d94ba8aba0e6329187b2d0b9f5800aa6122de03cc0b74c72bd7bcba6f1fa5768f6cc9283c44814d3099261996c1842fcb135d5d3fde5bfb40a1de70ac71984041d11b974d0781eb1a73e026fad73bb0bf0237748e6dec4d3ca1efa3906537d39a2c7af5da98928d483b018851fadcaff861b9bf63ccbdebdab6eeda714100357b195562b67463359516021b32202a7059789e6bf41f95e5a7
private theorem anchorPart_21_1 : chunkAtan 1552 50 = (anchorLo_21_1, anchorLo_21_1+5902) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_21_1, S]
  decide +kernel

private def anchorLo_21_2 : ℤ := 0x1e9b054e0074028946635a5cfc85b220a6e105783ba17f0c6096ff617073938d2e2c2ce01ccb6fe790125ee97664f335560ced27d7d1f5f1e8a36c67ff1cbc2615699e0643261b6dd7f9ba9f93cde035991a9f1704b5ab8e0817ddf187ccc110fe6c40d5d83640f0a6bd733708f1859d6594ff35e26b61f176acd65ff86b4de7bd65524d35d2560b5c1613d657f95c2626ea84f26c18afce0cf9c4f991bd584a1ba296368e4ff5197587eb8c569b483a8857a566256b4dc36422320ebfc882f894f02b286cec5fa35bd42ea17c8e8a9f839831a9a6c5866c1f86c7c44bfd59bcbfc73317e64d1bd900f4edee7acba23a116cde4f25a7b7745f79668b0b3114d07ba7f9155aaa2e56ea58c39435f72119b4cbd11c254851530301e8b5b0120449374cbb5c2
private theorem anchorPart_21_2 : chunkAtan 1602 50 = (anchorLo_21_2, anchorLo_21_2+5927) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_21_2, S]
  decide +kernel

private def anchorLo_21_3 : ℤ := 0x1db1504baab903443684d1887ed76c316736a2cb2ae52c37dc99ce7029a1d13bfae43701356157e107840be8e224dc6745f758a79dafd884e18a61ef656d3111699ab553a6dd86c9170d89be32879ee9b79bd4f121a7c6ad6a9d2d1cf53bbc1234c2099e8971603d2178548f3e6d379bc383631a970be9200bf32125ae4e7c64269675519690789ef4a06beefddfcfdcdd5db8857682de621a8ab83826abd569fa353fd2b5323ba8598680934253904a9e480e425f485fa776105221f9f3e4c10f3c948be1d32c53ac2fcad9e728afdfe9390301d791e442b2f9391553a7d6991ac1fb4c0ea0764a3dd4f314ed97d69188d9286691d38b045dae2a53a6e7765e379e86f62710691ab22ae32104123b22878f6d80cc2c2795af863730658e13a997f0f2603
private theorem anchorPart_21_3 : chunkAtan 1652 50 = (anchorLo_21_3, anchorLo_21_3+5925) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_21_3, S]
  decide +kernel

private theorem anchorChunk_21 : chunkAtan 1502 200 = (acLo_21, acHi_21) := by
  have split0 : chunkAtan 1502 200 =
      ((chunkAtan 1502 50).1+(chunkAtan 1552 150).1, (chunkAtan 1502 50).2+(chunkAtan 1552 150).2) :=
    chunkAtan_add 1502 50 150
  have split1 : chunkAtan 1552 150 =
      ((chunkAtan 1552 50).1+(chunkAtan 1602 100).1, (chunkAtan 1552 50).2+(chunkAtan 1602 100).2) :=
    chunkAtan_add 1552 50 100
  have split2 : chunkAtan 1602 100 =
      ((chunkAtan 1602 50).1+(chunkAtan 1652 50).1, (chunkAtan 1602 50).2+(chunkAtan 1652 50).2) :=
    chunkAtan_add 1602 50 50
  simp only [split0, split1, split2, anchorPart_21_0, anchorPart_21_1, anchorPart_21_2, anchorPart_21_3]
  dsimp only [acLo_21, acHi_21, anchorLo_21_0, anchorLo_21_1, anchorLo_21_2, anchorLo_21_3]
  decide +kernel
private def acLo_22 : ℤ := 0x6ea28dbbb71a560d3917164f4cd34853b7cdba728a8910d42dc13771bb789980c16179d8a4e97b8324e8d2d79e19366019ad2b1089624b76335b6b43d87cb86d02962f9feeb3239d1047177d600999a02df9d1a0290c4979ec002a2852958f315223769d122afbba5800ce2af477b6533e7956bf6fe4893a2602264410984699620c5ff2bb95a55681c079b0bae1dfb6f5ca8a3ab79f48a770b5a6c5c1019ce6095b7f91b90a2ffb690e99138352ee52494c03ce8549039c5d5b59accea1a072a6bb95325d5445733394514fff09be2fee572c978eaefbd81dae9bef3e530a098d42d42dceaf54b13462cf0c510573fa90d66f58b9b4c96c0229ae85a83c54cb0c7c2a046ee850f95eb16b8622fe93bc378e77e7647216cb4c77bae4fac6aa06ccc0ba47e
private def acHi_22 : ℤ := acLo_22 + 23634
private def anchorLo_22_0 : ℤ := 0x1cd5255e6c9a0b8599edea44f3beeb3cd8ea4c9ac6d5786f1a02a390d80d774bc27239f2516359afa116c3c7f17e02b7e3319f445a3be560187b7bc20fd95fe2ece37ddb63cb3e3fef1c333c31cbdae2f896bef71139ca209f26791f065cee84eef21dc9ffe41c7a5d10d775c41cf9be2fdbf25c1d0dbc9acc47cfb7d4c29d0795979d40281c67128c2309233ab65e081ee9d3464e0ff78f12c2643494207d3a7453bad21e5b91e44d79fcf312fa7be2959f818dd860de7e3c1d67d3527a2945dd401047380e459e8fb520b7afb4194d86b09717ebd603895db8aa2922f6c7ef1b358f5d1e58480eb88f3e04234ecd30da2518b4b485940ffc0904241a05cc7da514689a54288db15bc0e09c1d70bfe2c22ddcc1035aed670804c1c7d83b15593efb17690
private theorem anchorPart_22_0 : chunkAtan 1702 50 = (anchorLo_22_0, anchorLo_22_0+5910) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_22_0, S]
  decide +kernel

private def anchorLo_22_1 : ℤ := 0x1c055fc8677f894412f2df375477230334150003ab9b7c9e02ab5f918e094b3d162597001f9c42265daf7ef39b523a1f6a4356aa43338c53c462c23e8d26913dc023ba1de575b36990cb201733c4de61b80034f66ecef48f7820c544ab62eda3042163f35b1c55626e059c3e193b09e63c1bef55ddf7cab88cd8ffdff3819b12be5424be9afd61c113af6f4d120149b28469c2be59c96fd5de88be09a83c17d44cae7fc3d8e4beaacf9d76f01fcf3686847b44d33d517dffa55932d0715e56aeb814b972bb8a95a298c3edb1caf1d5a8e611a7b458cf7858acdf4078241a32b13c2e32073d8b100f156efabdde3b514665b63126f3349820cf65cde23605d59d1e1b6c90583289275bfc2fe2c1ca86eed8b0f5b2347f2bf3b129fb59b9f3529d204d8a933
private theorem anchorPart_22_1 : chunkAtan 1752 50 = (anchorLo_22_1, anchorLo_22_1+5911) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_22_1, S]
  decide +kernel

private def anchorLo_22_2 : ℤ := 0x1b40fadc82bec9297a3a1582ec408cd3d68a7c3b490529df45f28d732de894933d3b69c35d9c5e06732f6eed9d38f2b581afa1818988b381a34ea581cbeaed9ba47b5932fd94f4b6660c2d83d1653cd3f2e834fedb651ff22a53983f105c8af9e88468597c39e2f4c66e4cb8b74817582fbc2ac0f29b72a00655a263a497ae28d5f292999e3646575247ce9869532a0e5a9533591a1365566165d4e95869fd4f434b7043f0c5b8e5947f4d7123f2fec0970391c6cdd4a5ca4731b9f6c4d58206616411710983eff0851421c290246a093310d36c14c6676d27a2dc6ff5fd56d8bff3a1a16ab4d3fb93a46c029a1be4825f8aff498b4b5d7f6157126b3db3a58c9d5bf04bea1c65b51850f783dbdc0428e447ff680b198dc6af612bd3f86777edda42568a6
private theorem anchorPart_22_2 : chunkAtan 1802 50 = (anchorLo_22_2, anchorLo_22_2+5916) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_22_2, S]
  decide +kernel

private def anchorLo_22_3 : ℤ := 0x1a870db86041f81a11fc3750185cad3fd443f198cf12f1e7cb20a6dc27794264ab8e3f22d64d81a6b2f3212e741006d34a8893a0626a2640b32e87c16f91d9b0b1139e73a7dd3d3d2a5396a62913a3878a7aa8b3cd9e6ad7aa6553859079280f768b8c863af0a6e8c67c0dbe5fd79b56a2c54a4c82438f46c68bb448a3bc6056382e0b5a5a45962b8fa632a804d70dedf7e1c0dcf5b27bec1e04af9e2c3b0a88050dd4b7d1042686b777d7bf2c963d28982daba6a1c2015434b3051245f39e77b002ba0760377a4186072123f43f65304e841a5f35431888eb73d4de0144b89075eb712808172897d2c02a47b55f7100f170263386af3fbbd563ca141a7d0d23abf0648dd870d46b8ea3638367e748c1b867a60c217e6fa9e3e7d1ef7030ca229335c1c15
private theorem anchorPart_22_3 : chunkAtan 1852 50 = (anchorLo_22_3, anchorLo_22_3+5897) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_22_3, S]
  decide +kernel

private theorem anchorChunk_22 : chunkAtan 1702 200 = (acLo_22, acHi_22) := by
  have split0 : chunkAtan 1702 200 =
      ((chunkAtan 1702 50).1+(chunkAtan 1752 150).1, (chunkAtan 1702 50).2+(chunkAtan 1752 150).2) :=
    chunkAtan_add 1702 50 150
  have split1 : chunkAtan 1752 150 =
      ((chunkAtan 1752 50).1+(chunkAtan 1802 100).1, (chunkAtan 1752 50).2+(chunkAtan 1802 100).2) :=
    chunkAtan_add 1752 50 100
  have split2 : chunkAtan 1802 100 =
      ((chunkAtan 1802 50).1+(chunkAtan 1852 50).1, (chunkAtan 1802 50).2+(chunkAtan 1852 50).2) :=
    chunkAtan_add 1802 50 50
  simp only [split0, split1, split2, anchorPart_22_0, anchorPart_22_1, anchorPart_22_2, anchorPart_22_3]
  dsimp only [acLo_22, acHi_22, anchorLo_22_0, anchorLo_22_1, anchorLo_22_2, anchorLo_22_3]
  decide +kernel
private def acLo_23 : ℤ := 0x638f704dee0f66b22fdf0926fd30cff0242be873ea9c4e14d2558fae4789f566bd4e22e400b5aed7737ca1f46b99a06a44e2ea7f2756db512b83ea9f6d3f800195c3453ea99dcbe3b4bd5efa67561bc3e0d6cebbc4b70bf8be35ec1d11e7e5b9145b9fcf4919ebb096cda3c1a82f23c40f8b39a409a97e5ffd9ae894781342fa64d41596238294774c10a8507771c7a0398f4907ed3bebc926b36fbca72ba95be8cb6eb8bd9eed765611fbdd48825422fdde8a57a297f84d8ed71b9b71481fa97e8c007f35d9b7e920abc3f0585bcbcfb5201332e21d25570c003e49b30ae3a99b3a7a2ec93a8864eaf6fe20dc9ce0c08eedbe44d52e2a434489e02256b2cd0599ad76527447725c56c81b9fb2763f42e50019aeb1a96d1947ea0512b83836f5b1d0fa5fb
private def acHi_23 : ℤ := acLo_23 + 23672
private def anchorLo_23_0 : ℤ := 0x19d6c7a8c1ea37e5e7cd4d33e69cc5794d10b6b2fdd95e18fef1b4de0a2c9368048ced9dcfa75542a3aca86a48514c85c463fdac7f7a5bd5fab854d8a62ddbed187e8539a4f1a4d284ecc053456c97a95b7da61a87028c3727d80c7d8974189ef73994f0561de1bcf73794c7098d37dc590918b795cb64182c70d1a2c47714efe66618de4bdd6920f58a62b8df69520d37aea0fe2ac70b2783d4197297eb4128e5c0dbe2a656517f7769e52db29150edbacf6e8272e20578eeffacb21cbfc110e53dec86a55fbddfd1ec61649099068db6082c7b4b4910870e0fe982d23aa48fd7c404652c8bbc2dd3e3f3f5cc54dd894c26604233bc3c1c66e16438b53bb7fbf6981cb7770ebe27ced29daa00b6a527d36aab36cf600fb1e604a1b8fec3abaf471ca341a
private theorem anchorPart_23_0 : chunkAtan 1902 50 = (anchorLo_23_0, anchorLo_23_0+5919) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_23_0, S]
  decide +kernel

private def anchorLo_23_1 : ℤ := 0x192f6d1a2d889afb170e21e02ec6faeb388a15b1c3e384570b5f9ffb92e5f0bc7eac5d634abc08eac00d0e16ad8b733c6d434816a030072d39d378214e36c1bf136838ab6d233641ca71fb0b8b48d943803517644621b7c0498bf65f60ea427244ff09a118b90be4958b6d3a6727ec51da9dd0d327896e2c578dbc33f4b25178f6fa9bbfa7f8ee7b53231c12cd3eba5dd3c7e2116bfb0c1bb44f1f9655bd40bf01926302f20ae23bc27ae0758f6c8f3daaa3b6033c4d72a5202b4682324c169ba9620d3046b3d8ebbdb73492ee613976d48b5b3c25118983ffaeb25eade8d72fa8155dd9ae1af6c2baa7067eff48e0cf8138bb867e7187c2d3d1e77dbf2aec5783451dec09443ac8898375b206b100f3db75a56fd21717b2c709659002a3441a6a5386095
private theorem anchorPart_23_1 : chunkAtan 1952 50 = (anchorLo_23_1, anchorLo_23_1+5909) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_23_1, S]
  decide +kernel

private def anchorLo_23_2 : ℤ := 0x189054fd93e0c223bbf018a7dd811f8cb8439d4b8ab70fceae3beb0521d2fde02c7d1d5550da6577d8234bd80f9eef4033b82cf53161c28e4bbbd64d8f383c867b47b398c9e6b87f4e50a2635a33d233928f311d11f6fbb91fbbbb51d9c27a04ea83d90922c92a9d397ab95443735cced90abd6e93357cc4bff52d801c8260b3c2c319b1c95e2c87272456942d538a3c58aae855a5d046696c8f401ef6007d33b7145299f099270e700592a25eff9b482fc8b36f84c9b70f5ae383c1941b5e4244ca55b78d5b533ecb52640307cb213e27f621b41fe9a35c57fe433e208c13ad380f420a8bb922d28126e8c2334c8af5186fd84d79cce20be75eb0c0e932918d70762b536849b84fcc7e70c9d73e9367fe02fefec6cb3f2e27bbba233fcbf725c7597f73f
private theorem anchorPart_23_2 : chunkAtan 2002 50 = (anchorLo_23_2, anchorLo_23_2+5921) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_23_2, S]
  decide +kernel

private def anchorLo_23_3 : ℤ := 0x17f8e68d6abbd1ad7513816b0a4beffee64d7ec39e285bd619c84fcf88a473620d97ba8d9577eb32379f9f9b661df167df8377c6d64ab5bfab3c4757e9a2a5ceee94d3c0cda23850170e01383c6cd8a37294e01fe59bcc482d162dee4dc710a2ed9f2834b779d371d08fe86bf406a2c702d992aab91f2f56b9a72d3da2677bddc4b04746664e1053dc3ed2f09d7630f8d56ddda2b0a98e1c8200f694c382aa404a63dd3934a492acac27a397a784d8af68a2b2626e9ec92024c8a4a58e20e9baab21b110bc6acddec5b5c9f5d1966a8d029669c751d8e7efa6435f2a125b543ce351d5e562dab2a1db451ae9ddb29772a91eca2ea93384582277e3aaf9199724af5a105b8baac11c31f39779d3d005bf381cca0949670686732043a677055006390751a0d
private theorem anchorPart_23_3 : chunkAtan 2052 50 = (anchorLo_23_3, anchorLo_23_3+5923) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_23_3, S]
  decide +kernel

private theorem anchorChunk_23 : chunkAtan 1902 200 = (acLo_23, acHi_23) := by
  have split0 : chunkAtan 1902 200 =
      ((chunkAtan 1902 50).1+(chunkAtan 1952 150).1, (chunkAtan 1902 50).2+(chunkAtan 1952 150).2) :=
    chunkAtan_add 1902 50 150
  have split1 : chunkAtan 1952 150 =
      ((chunkAtan 1952 50).1+(chunkAtan 2002 100).1, (chunkAtan 1952 50).2+(chunkAtan 2002 100).2) :=
    chunkAtan_add 1952 50 100
  have split2 : chunkAtan 2002 100 =
      ((chunkAtan 2002 50).1+(chunkAtan 2052 50).1, (chunkAtan 2002 50).2+(chunkAtan 2052 50).2) :=
    chunkAtan_add 2002 50 50
  simp only [split0, split1, split2, anchorPart_23_0, anchorPart_23_1, anchorPart_23_2, anchorPart_23_3]
  dsimp only [acLo_23, acHi_23, anchorLo_23_0, anchorLo_23_1, anchorLo_23_2, anchorLo_23_3]
  decide +kernel
private def acLo_24 : ℤ := 0x5a80a0a069c7cb4c104616a6988891ee5f48f505709084617cbcfd5072a0d6c8de980ae127ffdd4abfd91ef8c9a432f0547da1fa4d4ff42b56eba9e2504e4e06b76722cd2e439f7977ac2258d5bf0fd99c8d9ad70ed4fbcbc630b096030814e1c66550bd29dc568b1ac3d7f880722521c183041e642108455468f9fd6be1f7efcf4d47106fe65b7baeaab07febd3e59c009de2a5d78d4d4bec3efc25915a81bec711fce50bbc4365feeea0cd692c2da92564bbc9cd8e7bcfff415529e592f38e4231922d94378b93d6fb09136e021fdc76e5f58a089d292616cdad4724bc65145f7e93481c9d8eec0e03fcb0ce2e1ffab48ecd4db5aaa55a1f091053ed7131e0ebc3dc90e0a2e0bc5cdbd4d96add541d7e467b721993224ee2b7f7e274e2d2b982cb71f3b
private def acHi_24 : ℤ := acLo_24 + 23654
private def anchorLo_24_0 : ℤ := 0x17689763588444f318b8253eddcbd926179669b0eba7260a83a0147d6640eda54a38ea7f4c47f1c3e806747dd5705ac3e51112ca5c9940013e3caa020f2307a5bf1070276c11e0dffe8c7af1eab18c2f4b46156e8e36cdfe228c14210875a4054ff6118bbd4fdaf14f24cb375a3431d6a6c7109472035501c9e35eec0a39d9dd2a396c89e1e4c69609252d702be1c9e6d1deda00c8c9e59635493b9fb9b0f614a1f0626f750baa80f34ed0ed3ed51c96dc90a9bb171f18496cd591ef0e5868f5a908932fbc1e7fec37979ed719af47bea89043157037f0d1d78ef3f440db1adb90799a6f3309db628ca587109bf1712e3ac713c19f61c00725656ff6c98b73415ab82e68ad53cbcf999eaa6208272278984d1774764e15bfc45547b2aa96994380f60bb81
private theorem anchorPart_24_0 : chunkAtan 2102 50 = (anchorLo_24_0, anchorLo_24_0+5913) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_24_0, S]
  decide +kernel

private def anchorLo_24_1 : ℤ := 0x16dee9d17b61c3e74c90c084dae133306f15915c7f28698257301fe26eafed22883cd7992c21822d578ce210a2aebcdf94b0a1c4498c7687d5848e0421796b6c0ac8039f5794cbed163b04a57db70f0a971cb7802b019e7b10410bfb05b7a345a1fe2a8651516846adfbb602b457858292293dacbbc271ec1ce31e1649016cadaaf335387e4f3a7b75ea6018915610897ecfefd98a1f272d750ebe2800f35cae8d5cb185d7de457a9fdce393695dd2859a20be5cf477ef24b3d04dd248ec0f4931f60f39487013177f10ad77f85d62c2ab7cc0eccff154df9c41f68d8e05ac20ae1a007fdc7fc6412523223210a2a4d6b17f6400bf56ab2bf2fc654260c9a913af7ed942f800b9c8062234b1228af0c82627bc56a1d6bca8b5bf41b8d0b5fd9bfdbe0f6ec
private theorem anchorPart_24_1 : chunkAtan 2152 50 = (anchorLo_24_1, anchorLo_24_1+5905) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_24_1, S]
  decide +kernel

private def anchorLo_24_2 : ℤ := 0x165b6b74aa24edf91ae4799115850d77cd42c6b3cab75d6af50409ff67d456835f06b9fe215997a75457f1efe12f3067bde65de9f88036e1a9115ad77ef054303e491ec90c4d8da250f72ed260dfcd17cb3505752c61df0d0bf3c68e22fbf682aeccc4c262fa127d25e38b1ef41857035b11c1cae77d69cbf167bac41d4f18d435ce2bc3cf6b783c91c12abd9c94b8a1c16fd1faf79a6cc722d0d7c35aa0da72adc16dbb58a8adf67acda4ca7010581da6c6f98b6107ed53a7dde431c2028c407a1512a6fec46e130f8b09f373c930be8430c61d44661353f346ddd2cbfb0f170dd16157310d6cede9e0408c2f7b44ed91625a1fddcbb2b6f973b35fa274c76409cb4bb15c101c9450c679a749a74b2f542c7dab5a5a14eee1ceadd4eced1d64acf702fda
private theorem anchorPart_24_2 : chunkAtan 2202 50 = (anchorLo_24_2, anchorLo_24_2+5936) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_24_2, S]
  decide +kernel

private def anchorLo_24_3 : ℤ := 0x15ddb3f6ebbcd4789018b751ca5678200b5a33443b099769ace8bef135dba57dad1b8eca8e3cd1b22bedd67a7055eae51cd58f81aeaa06c09a191704a0c186c4af45903d5e4f650a11ed73ef0c76a787eef5c873293ab045876fc9ebd1ded71425a44fe8b84100d5f7bfcb9f7dce16c52d80f4124eddd78b7c3ac236fb579890c452798a4046e22d9dd9f83992075289ee7f46d08d09d3c11f162a9a7c155488ea037b346629a573f0f5478250e8e66f07ec5a2660ef870e36bd9136cc4bef0eed1ddd1d90e48a7d10c7b2d0e82c449c9ea82b6a840dd020afb5e4f289e08f0113199701dc06805a725b12e1f21ec50836e5fb6b792687700d3387bb20a74e27d7c18933df3e3e906c547c1ef683f5ad6ba529fba7143af786d4c0a20ca91e75572053cf4
private theorem anchorPart_24_3 : chunkAtan 2252 50 = (anchorLo_24_3, anchorLo_24_3+5900) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_24_3, S]
  decide +kernel

private theorem anchorChunk_24 : chunkAtan 2102 200 = (acLo_24, acHi_24) := by
  have split0 : chunkAtan 2102 200 =
      ((chunkAtan 2102 50).1+(chunkAtan 2152 150).1, (chunkAtan 2102 50).2+(chunkAtan 2152 150).2) :=
    chunkAtan_add 2102 50 150
  have split1 : chunkAtan 2152 150 =
      ((chunkAtan 2152 50).1+(chunkAtan 2202 100).1, (chunkAtan 2152 50).2+(chunkAtan 2202 100).2) :=
    chunkAtan_add 2152 50 100
  have split2 : chunkAtan 2202 100 =
      ((chunkAtan 2202 50).1+(chunkAtan 2252 50).1, (chunkAtan 2202 50).2+(chunkAtan 2252 50).2) :=
    chunkAtan_add 2202 50 50
  simp only [split0, split1, split2, anchorPart_24_0, anchorPart_24_1, anchorPart_24_2, anchorPart_24_3]
  dsimp only [acLo_24, acHi_24, anchorLo_24_0, anchorLo_24_1, anchorLo_24_2, anchorLo_24_3]
  decide +kernel
private def acLo_25 : ℤ := 0x52f4c77d8561888c525ba4314299884c3415b64fcb1d1f65a35e72d14e39f36677b5b6c4040e811b1d988f1a7841f3e76646bef1f15e9a50793483c8a71ff9699dd2773f017425a6ecdb2433d5b47b90a859809ca11807f3ab58c0c3236fe9924191c157e8fae474b65863400b8e65c57409f4447a777bf107f3f599e5fafba467492a874d6ba5aeb082a562f75dacdc66e19d4b9a4581d4653703f201952f98dc6cbd8a2d89ae4fff00cb8dceedb2b2b60efbe6df7794b715a780ff29ff15dced6a17206d32a6474c3ebee02a7b315c53ea580a34fb74cbb866e9066b1f0ef06a6cb89338aa537a75e5c6947256a17a9756f13e12adad9715c026fc375c5052c4206b8266c26130efd53de058523593563870ab4019cf9b15450af7a26fed1993466618d
private def acHi_25 : ℤ := acLo_25 + 23641
private def anchorLo_25_0 : ℤ := 0x156563fae3c635904841bc348d4eccf108cfb3c4acb0cc4d5641e64e97b70696dbdfc1160f910fbd35696a4589aae5c1762486ca6c5894bdeb8380f39ad19e708259551f49d9c69e784dfde08131b8a937ffe5a136dbf4670f416b03bec34711b071c0f5a0876bf5d1e0a6cf58ad8591129b32b28e4c853771f3c4d748d18d1f49398d1ee231adbcc12142b719d87f8af4e07d32e9d65bfefcabac55772a8bd7bf0758491026841cf121b9ff47c3e9477e0a9c1ffdd1e53cc879d2b84d04c6d8422f498f6cac90db40fe7cd54289c89fca25479854c813d6e5eb667750b398939119311b715cf563f005eaa168d1488d5c8656f78f723b70aabf8fb0400ad0e9d577f7e200a7a2cf2d35958400d624d32d0826d3dfea01993060a25548d18aae13d9086ac
private theorem anchorPart_25_0 : chunkAtan 2302 50 = (anchorLo_25_0, anchorLo_25_0+5918) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_25_0, S]
  decide +kernel

private def anchorLo_25_1 : ℤ := 0x14f2242a2b83e95ae790f82eb5bb05e0dac3c860e01248f659b28eeee55c93db70603ca307dc2f3aafdcc7ed6350af137bed12bdf7d21ba9f4df75cfa3320a722439137e7c3b21d73a95246c89853737ef643d6a3bdc3001731c169c2da45d7782c9780d1357c7f1610624a5f9a3ce59457ecf1a1cda19e48b1bbe9031db39d8bf239115cb1673000a66d634af16d23c2cea5fc43089bce5bac581ddd9c6ae1b30d25986a31996d5af83ca14dd029625348ad62ad617ebb04d97c6e9271e1bbc2e93e64c9e37af1182ede3569dc14d754c23a2bbfe54ab971b6b244df0a8d7f87951438a75129cecf29d8379087c3242269331df04fb01261bf911fa14dba8f22bb1dfa413374f2df39c7207299c4d4bda0c1b1ced2f9d61727cd988e5c382d4c0043b659
private theorem anchorPart_25_1 : chunkAtan 2352 50 = (anchorLo_25_1, anchorLo_25_1+5913) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_25_1, S]
  decide +kernel

private def anchorLo_25_2 : ℤ := 0x1483a4618d4995c59c58800b248102fe5c1338f1759fed2c40d76c0e7c183360152c875f3f03e5405d526541636532fb2ec012741412c99a224ac58f883ee2fde2dc3101f721768907614b1d7741344255cdf842146a8b1c15efa68c171d2baca005c4f72a60d5952663f99538a96b0dd10647f8385f8a35e6bc3f43fa0808ff335528789e6a84b747d027f703e30a4cf069aa3e9a2ed0d02d339229ee1ffb8758f59402c6082c970f072c8ee630aaaca4bd927821ec957714777e6bda5fb8757d580aefd3b9130ccaa1abe285f23571bbe9fed38f1dbab865a9422dc42d23e613cd122dc869e45e95289a79c1a9069b43b3648bd0dc24247bd60e7c9bbf52ce0cb65af7819d60b30d44a25d8f47fcf9d9193a6f2400b3e7853bc0a34f24e4b6534391a76
private theorem anchorPart_25_2 : chunkAtan 2402 50 = (anchorLo_25_2, anchorLo_25_2+5908) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_25_2, S]
  decide +kernel

private def anchorLo_25_3 : ℤ := 0x14199af6e8cdd3db86306fc2db0eb27bf46f0138c8ba1cf5b2929185550e2594164931abad9d5ce2dafff7a627e12c17457512f57921204e7686c775e0dd6d891463dd9f443dc6a83296b6c953bc576d2b27654f19f5586f130b98971feb195c6e50c35e0abadaf85d0d9e358093a6cd4ae9aa7f96f1529f242832ee71462bad2b96e3da01b9003a9d2a64802a8b50c854ad1615e5b6981f80924394c283fa1e939d77b7b44166c64f541aeac3f688995ebbf723e9a12e52eb1e68f1db7c7ad2ff4edc548e95534dbdb0b2d1c43de5d581b76ee252c0faa551671c1365957a7e4c3531bf89d0dccafe19be003f60200fd08a03dbad644cdbd33176d546b683a8b6403904d1460e80c1be93f79e97c67a760af44b4eff7cb8ed2bce7624b5fae06c2590a12
private theorem anchorPart_25_3 : chunkAtan 2452 50 = (anchorLo_25_3, anchorLo_25_3+5902) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_25_3, S]
  decide +kernel

private theorem anchorChunk_25 : chunkAtan 2302 200 = (acLo_25, acHi_25) := by
  have split0 : chunkAtan 2302 200 =
      ((chunkAtan 2302 50).1+(chunkAtan 2352 150).1, (chunkAtan 2302 50).2+(chunkAtan 2352 150).2) :=
    chunkAtan_add 2302 50 150
  have split1 : chunkAtan 2352 150 =
      ((chunkAtan 2352 50).1+(chunkAtan 2402 100).1, (chunkAtan 2352 50).2+(chunkAtan 2402 100).2) :=
    chunkAtan_add 2352 50 100
  have split2 : chunkAtan 2402 100 =
      ((chunkAtan 2402 50).1+(chunkAtan 2452 50).1, (chunkAtan 2402 50).2+(chunkAtan 2452 50).2) :=
    chunkAtan_add 2402 50 50
  simp only [split0, split1, split2, anchorPart_25_0, anchorPart_25_1, anchorPart_25_2, anchorPart_25_3]
  dsimp only [acLo_25, acHi_25, anchorLo_25_0, anchorLo_25_1, anchorLo_25_2, anchorLo_25_3]
  decide +kernel
private def acLo_26 : ℤ := 0x4c92720bbceb67ead24ab58e5c659110c36597494ef0a5300850c8e9774e524267555ec4279872e07e2b339e7c01bc5aff4eeb179ef2058f3d944fbba842951ed362b3498f7b6079dff07e9bbdac1d5bde6410427593869e149bbb2e852ecc58e2e6d873897dc8d8c00fde981e68f7c1319d9a0f615af865279543ef04452edcffc4175b0966728aff267a516b48a5724fa2a0be273c051c8b6af55d6d1a2e7b6315745e34d4784b5590519b9c68a760e4475a796d27efd5976ce3dce38462e789eed026812e467c6b528a233da2639997f3eee097b1c307f43ec56333678c1757160de2733835daa60fbeb784d8004fe93c445edcbc25a3363c64c3eb0f69140b7de117ad45eaa372b68950c5a263e36ab984d2bb407f9dce982030d72932e52f7c4ffa0
private def acHi_26 : ℤ := acLo_26 + 23685
private def anchorLo_26_0 : ℤ := 0x13b3c415322241ca89a5d150f0aebac6775367e2d179db2d42b4b8dce2888fb0b6846fd958728d941a407af5313b2a5dcbb100dac67902f8ac825f4c5bbe16930421b04c425cd627713f2deeb68a0bece026cefcf1a51a8800a1ab633b51577b454e278dd6f3c68495ee6608452ebb418681772b8d59d770cb60efc8e61a181f00d772b2d3e2c876688f9a74d2cdd887e65dba15fdb0dec3452adf86d334fb874bfda8aee7831e2bb116e1178e07fe93f9795ad878046b29057cf84a6e1a5947bad44a92ce53550a7a7a2ef1a5f45e51469df319701f5097bad934c687f9822829201d950b45e8ee20d1a17ab85d6ae0116e29cfa81a164183db4ce1c07197bce62cb8840aa434ccb55aad7e367a70b20d9957e1d5d3a4f2d16120a977fd12487775dc948
private theorem anchorPart_26_0 : chunkAtan 2502 50 = (anchorLo_26_0, anchorLo_26_0+5925) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_26_0, S]
  decide +kernel

private def anchorLo_26_1 : ℤ := 0x1351e12b8a6c23d95273cb774984df5e71bb18b16b04dfb590e4ab5cca611611d2dff97618162a70092ced7a6f7da54f28939cecafc9aa5f0fc20e0152d5411292f10a8015472a9c44c26c0e3176f86083cd251867da38f9e48fa5370334114cdcbc24e952db58ebb9cc941fb6d743c2b21657abe030d555db266096aef9570ffdb9a81c2570c33696ba92ce90f727c0844a976e458171d0502deadc5d43a6271b0a9fe6adc2509a83f04358c1348aad7d7a7ec9b6b260f6ecf9c4c9cb2e684ae5860b1802fd82aa47a1ce6c4a8ec08c8cb7a7222cd5426c06ae61361968c05273192af02d1e14c9cd22a7a43fc1dcaef6a69d5a8e48e840222fcb2b8f3bb9d6bdcf71ec90b0356b74a833e59b2ab4fbba83fa29ea90c8704686cba013c651d28c94724ca
private theorem anchorPart_26_1 : chunkAtan 2552 50 = (anchorLo_26_1, anchorLo_26_1+5897) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_26_1, S]
  decide +kernel

private def anchorLo_26_2 : ℤ := 0x12f3b86ce69a2c8e82ef07990ef0b3394bc7fe558f9bb6342b4d0364e05ef2b993f820f3297ba542911c279d76a21806b15b01a0fec3ef53f86187b294b7c4fe80919bc38f9ac1b94c8bfc387a5b53637ce116b98e8f6278d2d5371f7cb8faa4435bb1318f626de5c1e33b760e2b8504852f84b783691a70e2294fc10702b94fe85b2b797eb0f53543243136836c0bcc9537ace90c3ef869bb2aca2588d828294e873befcbe90e1dfd270c575e453b73e9bbf25e3fae5d115c4ca0b843eb441dc2cf081bdcbd68bf9f6b3f078646613b4405c889bfa4125337b419c4d4b3cd487e1c7d7abbf9c4aea61e8505995908d4609cb55dec4537b82cc7edd7d68d11324e22c0cb51eac5983ea329c86937e5f9e72ee67ab034f25dfab04ca41d2868edea77c52b1
private theorem anchorPart_26_2 : chunkAtan 2602 50 = (anchorLo_26_2, anchorLo_26_2+5937) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_26_2, S]
  decide +kernel

private def anchorLo_26_3 : ℤ := 0x1299145e19c2d5b87342112d134143b28e8f185f82d63419096a614aea05b9c649f8d4818d941599c9a1a39164a6d4a759af4baf29eb68e388ee5abb64f7787abbbe5cb9a83c9dfcdd62e8665b4fc5aafd8f05738d84d0a35c953374c9f068ec7d80dacad04c3b82ae71a8fa143773b873d646807067312d9ee4a3ce682f065e18d7d1129161f1a8bcb81bd78417995d4fc2a250d7cabc1f3ae760d4b3c964a3ad85efd8d3a5fb67236220d3eee6e2ab83978e78fec2c6a448a9861066505d3726c5725fd320060809cb4dbdc6d8e38080988c1b3b191db0fb0315a1bd517c543cc047e27eda737411fcf092f35fafec808ac7d6ba13ef6963695edec4d5064e195ef5dbc006bad30a107e248ac5583bbb6d4c4c4aa71fdcbbffe7432e3d65dc40fa3bedd
private theorem anchorPart_26_3 : chunkAtan 2652 50 = (anchorLo_26_3, anchorLo_26_3+5926) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_26_3, S]
  decide +kernel

private theorem anchorChunk_26 : chunkAtan 2502 200 = (acLo_26, acHi_26) := by
  have split0 : chunkAtan 2502 200 =
      ((chunkAtan 2502 50).1+(chunkAtan 2552 150).1, (chunkAtan 2502 50).2+(chunkAtan 2552 150).2) :=
    chunkAtan_add 2502 50 150
  have split1 : chunkAtan 2552 150 =
      ((chunkAtan 2552 50).1+(chunkAtan 2602 100).1, (chunkAtan 2552 50).2+(chunkAtan 2602 100).2) :=
    chunkAtan_add 2552 50 100
  have split2 : chunkAtan 2602 100 =
      ((chunkAtan 2602 50).1+(chunkAtan 2652 50).1, (chunkAtan 2602 50).2+(chunkAtan 2652 50).2) :=
    chunkAtan_add 2602 50 50
  simp only [split0, split1, split2, anchorPart_26_0, anchorPart_26_1, anchorPart_26_2, anchorPart_26_3]
  dsimp only [acLo_26, acHi_26, anchorLo_26_0, anchorLo_26_1, anchorLo_26_2, anchorLo_26_3]
  decide +kernel
private def acLo_27 : ℤ := 0x4719c8ea19eaccb3f92515c8dd648cddfa070949ff3c9f0ed2b98394b0eef2276600358036e56988c022fe785a60cf8f728176ae8b4b45170d3c89a3848533cd54aaa628929a9112167c66adab0f1d6ecd18c03ca4ab92bfd5b1d8e7201801427bdde54faa9c5b62b8d06db4f1c378564f5b9bc940bc76621c32f6217f69eca64e0f7bdfbe8efb06b2305395eb6c45e0decc7f573f8727d25641f4a2dd78fe5ec24a5c673700f3bef1c8514aa5443cb117f23dfeb504233e7db6b59309238f1bf0e1125e5f306a0204be4ac362e246ddfe98cfb02b82d57bab184fc80eabcd81d5bed2d51ed0f99a66f89142d6ed05b778a115e172cd52b865f8c4d3a90ec749f18d93606c59e2b0b2476a5d530180f1b00590e0cdea0d6c8399c460a1a0df8abb06601a0
private def acHi_27 : ℤ := acLo_27 + 23660
private def anchorLo_27_0 : ℤ := 0x1241c3706a2f87f237da60cc9264768f10e3d5be5487a755e9e682c79bdb61172d021d5c36adb27b04581bd78320764f45608d1b091f63d0fb508a4c27bb65ad2bc737426f54be4479e63841847b89759ab66ada73205cdbb289ed51813550605b3a8add3cbd5a2e5b9af40432bc7b7e8848dca48d848f6b5801ec53911d21ac7b6f248ff2d1907f9a2c1f6105be3030d80b3191901efa8864f7f0055d8675d8d3ea70918431afe6a51f649bd12c1a812ff260e570ede955a6238916847d8b7e0ab6b322144569944c525598a0e39853a014c4e4dd3e31c229e7ab7a52cc01edb60f7cd1eed3d417fac052460c1db403b20a316cea16e8e1ad20176a564b02a7c98636a979fbd3a1e2a8387188b0333f1cb38bdb0abaa5c1b20c75390ecfa8ca8b9db705c
private theorem anchorPart_27_0 : chunkAtan 2702 50 = (anchorLo_27_0, anchorLo_27_0+5917) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_27_0, S]
  decide +kernel

private def anchorLo_27_1 : ℤ := 0x11ed97a71c41771ecd85d11f62f2c1fa020ac278cb34f8aa6ab29ffaa101b3c93d7603f0d31b2a5645d12be67be52248e6c140f6d800c303f2b7921d18b18f1e0fa2f9cffb0d50019b4fd8e25884d0623aab255bbccb90c026b50c41054fa6799fba7a78a8e78e5b4369a4c8087243d1396968cf988d7735ab5548199c66c804f688da2224f80c5532ba53d4cc3e4b105e8d53773826546fa601b18b0299ab3c8f0a91c1125d6b38cb24172e3ed2c27d58378aa0573f9467fac90158e8f8784e412d82ef5d64a127d7c824df234f0446ac87ebc9f51addbf7192c74f36bf225d4f7f3d38403c97c083698dc5d2117fdc4883ea2fda4d9d37ca5aaf5f6ca1eb96e30b74999c209814e33f360fdeb36f2e3259f8eb1f5f2d289740bb05ada3c154072629fa5
private theorem anchorPart_27_1 : chunkAtan 2752 50 = (anchorLo_27_1, anchorLo_27_1+5930) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_27_1, S]
  decide +kernel

private def anchorLo_27_2 : ℤ := 0x119c664697ab046829da9549c376a3ede58244f0f61df883478a998ba57c580f7692a175d0821777aa9508936746976d46259ab6348d48277e8ca67e42fe97814c759fd41d823bad297e5e6c5764454fc501fc07a54292cc818a1ad9764f0fcdcbf376e027ec8862c9b18163a3c0ea07b249f1284e6a1db4fce8bbd0a798822865ec62e5431127de8802907e6198014c52996d217f4722d1345a5953b2fae0da7412e0400ff703a19379cb7fc07d782ddd3c67992e09a5dc1ec31bcce2fd12a90e278da926e4240dbf4cdacda82d21bfe9e8d7e691d0ea7e98816faa558019731d3f1cf05c2f72c2862019d437dd60f96da412331b2560163ece549a16a37868bc7cf0375fd893fd0adfbc6e1415fe64cb2ef80989277bcaad7e57b0c6ffc86199bf69aaf
private theorem anchorPart_27_2 : chunkAtan 2802 50 = (anchorLo_27_2, anchorLo_27_2+5912) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_27_2, S]
  decide +kernel

private def anchorLo_27_3 : ℤ := 0x114e078bfbcec93ac9ea4e932496b06701962c21e962068b3695c746ce95853784f572bd5c9a753fcb64ae26f4149f8a003a0de6759dd61aa0a7c6bc0119a780cccad5420ab6471ed7c7f71d76aa7e4732b533fecf7d12577ae8c47b2343fa9ab4f569199d0aea76501a538512d3cefedb5f652ccc40520c1bf305e3aa4d80cc762b1a4863b436535d474fe1b7d7c953559a8d2cf7fab60916edf9beca5dfc6eeb4279d4907ad4fdee0b0a00d4c7e784b28beadfbeccffa4be070f56b8b078a696d54ea3c6a23b382156f57df6828883c813471ac758db7b771c6d542fa08fc3b2f0fbda93911aff62ae9762c0e070de106ee81193436c88afafa96fcf7e60a2887ef7e5f664e2fce1803f6dd787e01f95c914111aa8beb78cce3c711e2dad0a8e83156f0
private theorem anchorPart_27_3 : chunkAtan 2852 50 = (anchorLo_27_3, anchorLo_27_3+5901) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_27_3, S]
  decide +kernel

private theorem anchorChunk_27 : chunkAtan 2702 200 = (acLo_27, acHi_27) := by
  have split0 : chunkAtan 2702 200 =
      ((chunkAtan 2702 50).1+(chunkAtan 2752 150).1, (chunkAtan 2702 50).2+(chunkAtan 2752 150).2) :=
    chunkAtan_add 2702 50 150
  have split1 : chunkAtan 2752 150 =
      ((chunkAtan 2752 50).1+(chunkAtan 2802 100).1, (chunkAtan 2752 50).2+(chunkAtan 2802 100).2) :=
    chunkAtan_add 2752 50 100
  have split2 : chunkAtan 2802 100 =
      ((chunkAtan 2802 50).1+(chunkAtan 2852 50).1, (chunkAtan 2802 50).2+(chunkAtan 2852 50).2) :=
    chunkAtan_add 2802 50 50
  simp only [split0, split1, split2, anchorPart_27_0, anchorPart_27_1, anchorPart_27_2, anchorPart_27_3]
  dsimp only [acLo_27, acHi_27, anchorLo_27_0, anchorLo_27_1, anchorLo_27_2, anchorLo_27_3]
  decide +kernel
private def acLo_28 : ℤ := 0x425c02310e402dd8e78f3a6b777433f428ae777056743c7705318b13142d6979edf4d21ff672c58fc1ab12ccf04f42814f84d71d3d9d6f1a37ba322f967d84427e4c2677a1bf6fc0cb8696112b25fce0d401652e752aed2950b3225620607ff7ff13d11636b7184902d944a566b1f756a84447931d8836287741ea451293e78ea4668aead1315588e7aa4ea3a491a5c46a603f3eb7a774bb2c831081aaa614c3fbaa0c169b969a8329b1514a425437e8bbc7dad2703005232e343a5ca3c7da6d3059f3eb74a7217a90c73ac72942052860dc291f8b9014a579de15fc0336cefed28c84a92ad6ed94a4024d01142739f2473bc8128a70a16e82fbe5b80ee95bffb7ab2da55d0bb0b706f6505fcf8188058772b21b4e42df5c7c72388ba61aa3bad150d77ee
private def acHi_28 : ℤ := acLo_28 + 22626
private def anchorLo_28_0 : ℤ := 0x1102566c20fc7cff46ebb37ec5b1a95c70bf49fafd1d9476cb3454a92f80e00b0a5c5060e7b7926899d94c93d36f0d1c974ce727e1273fe5703a2a8fefea71fb909e9c336d708e2e51f163ceb5c69417e06fc71c247d73fe8ead1a1ada5449198a88bc849c836b9a0394b744a4d2e8cd698785bf8f4b35d23463012d53a304ad5fb5ff1883b631595b8be0f5db6c07b3bd952bfcba33f70f087596ded2a1ca2db719f16dca68b6182ed99ed8217fac0e3c865a60c480a4396af5cc6e444ba6c9fa3becdb4fb8f596235c6b656d7cf85b9651a801c729150934658ef2cecb4b77fd3dad67e7348b40fe26c783141c323fa89bcc55aa6259d462a81bd896c3c109b765ef9c36756dafafdd8e9fae16c8601465801e8796cdc72a45d8c139d13255434fb8d80
private theorem anchorPart_28_0 : chunkAtan 2902 50 = (anchorLo_28_0, anchorLo_28_0+5911) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_28_0, S]
  decide +kernel

private def anchorLo_28_1 : ℤ := 0x10b9305926fb7f5bd2d894adf62d617a57c3a830ca5e15d36bdcb53996ecb588cb5d6ccc7d68e57960409d80a6853c149d7e2007724806edf5bd47b9f95b619b3f4478fcef8b451fdff46c3e760327db477857bba5e404176dc389cd24e2f10d4b6775a57f05eb83b36388447a6a61bd0af94e6c9a36f131cf8ebc1484b55d3c92f7e0938fcfa7f87469bf3b406374dffe9c0ff8d071641f9c4b1bd79a20b99866ae2d47cf718a4003a78ead65a7b68c2378f297cf9a2d87a8298406864f8d5c4e16d32a7cfe5c98ccebd28810e8889147c7139ff2ad91807ab3cfa9d7ff2e7e8074f5d958090aea571740e345ddc1c052d4265b9f4030a875723fa8c77d41ece55c549b225cd143f5a2b07e0b8f4eb1a237ffe13856be1b854f0fff2334f6f1ea6e988aa
private theorem anchorPart_28_1 : chunkAtan 2952 50 = (anchorLo_28_1, anchorLo_28_1+5897) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_28_1, S]
  decide +kernel

private def anchorLo_28_2 : ℤ := 0x1072750dcee09e51f0123c5045f2345645915a110377c859a3118af27a5a5f7afd63efb62930285c92d5173e3f25d646750b27a596b542430da4c28a085a20f3380be8d0ba44e04bef0d3fdc145ec3d4a2b2cd977bc610ee7805be8c6bfe4645a597e3baf4be6f11e6903ed6dceab1f8835d42ca8d2d63773134797f841d84776e7b1651215b24bfec99c4dd440583d6d9efa21d21bb9d3f247e9f4ec279c157d6ae5ccdc123f69f072179274f8688df51b08a0e4161e7e0329045fc07dd6e1bdfe3af10707ed631d4eaa7ebc39ad920006458ef7f8cacf2722b3373dbfb1c580e1269108ae1e54d151ce177bdeded06ace645edd370985b2075e5c8574731042b4524098530971d28d58b2827fba584c4191a3a25f6bbcae9fb95e029863a24c1f3106d7
private theorem anchorPart_28_2 : chunkAtan 3002 50 = (anchorLo_28_2, anchorLo_28_2+5417) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_28_2, S]
  decide +kernel

private def anchorLo_28_3 : ℤ := 0x102e065df767932bddb8b5ee75a2f4c71a9a2b338b80c9d32b0ef63dd365746b1ad7253c6822255134bc117a37352309a5aea8485378e603c41dfd5ba4dd8fb8765d28768a7ebc26aa938627eafd7d19096678bf2f036424dc3cbfe1b52aff8b838bbb31266f52196550c6456a89fad3b066309c66d8abad421bb383b61e012d433d94ed9c5057772b1ae99544bca559d43f612c0b467c4d6343be7c7b69cfa6073390934098638bf00eaa9d6ba64c6f0a1803cb9ab34b81e884a3ebd14f382b082384d53770f919cb9454ede741ab1b825f148e522cc129589983eb807138b046c7785760b7721c39a76322fc3f58eb9ee58f736d5d7e968a6ba46e59612804efa3c5647f08daa638a08619eddfcb6f0cbc17e1685e97aee2e1b9eb1f8e404ee19f75aed
private theorem anchorPart_28_3 : chunkAtan 3052 50 = (anchorLo_28_3, anchorLo_28_3+5401) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_28_3, S]
  decide +kernel

private theorem anchorChunk_28 : chunkAtan 2902 200 = (acLo_28, acHi_28) := by
  have split0 : chunkAtan 2902 200 =
      ((chunkAtan 2902 50).1+(chunkAtan 2952 150).1, (chunkAtan 2902 50).2+(chunkAtan 2952 150).2) :=
    chunkAtan_add 2902 50 150
  have split1 : chunkAtan 2952 150 =
      ((chunkAtan 2952 50).1+(chunkAtan 3002 100).1, (chunkAtan 2952 50).2+(chunkAtan 3002 100).2) :=
    chunkAtan_add 2952 50 100
  have split2 : chunkAtan 3002 100 =
      ((chunkAtan 3002 50).1+(chunkAtan 3052 50).1, (chunkAtan 3002 50).2+(chunkAtan 3052 50).2) :=
    chunkAtan_add 3002 50 50
  simp only [split0, split1, split2, anchorPart_28_0, anchorPart_28_1, anchorPart_28_2, anchorPart_28_3]
  dsimp only [acLo_28, acHi_28, anchorLo_28_0, anchorLo_28_1, anchorLo_28_2, anchorLo_28_3]
  decide +kernel
private def acLo_29 : ℤ := 0x3e360aab6d5ecd3282dfc6361fdf503df54c9d13bd42312f9290efe2c6d6b44ccb258b8389f381ccf56804f79f8c058f8983f3d8e0cb3afff88862a06f9f9f9dfa00927473c2b109c4ded72c75f8a650100e1ff3019d16f4c4daa195486a6990b6f569e1db84bcd5a4658e0b557cac837027f2a16691e23989909eaba2d6f409dcd893aa7123eeb85b83f3542e7477de15783f3c1aff9829ae70c575de77ca1a7baad20bbc137bb8014359823393e38feb677c4012a3aaa74409f8727b281385ea9d11032757325e4a513f9361d9d3b83a10b5a64b8edfc775f0d1ba9beaa8326e26da4d464f3eb4020f49c1523c66de22eee2d853051fcd7e2703fb13a8843a5b5a6acbb7329b2ff95f80150b6212975f54407aeb6d62d24b97f34b3ddd3035183f64708
private def acHi_29 : ℤ := acLo_29 + 21668
private def anchorLo_29_0 : ℤ := 0xfebc80ba8a1bbdee5fd819fa7f8ff971157327d342e31b42f63d62cd67f8fd9d6136f388936485ddcbe5c8ac27a45e670dc4fdc9706e553a909161a8d9ad93ae9564c8d64e738a4e50991a179653d4d22645f81e5884b12041e9d08576eb85f288390a888bc7c4a21db6af537dee42f7b83ad876a5385beaa50bb0323cb19f54984121fcb4b972b2e37aac0ca9f48766d4a37072ce98733f2623da48c42cd129dd02772847c46c3b888424b332657268527be2f88d84eb245fc9ac61e4ac80ee8b92e97d3ae2c4d741fc928001deb77577c0799fe9f24ed193cbbae68257315d18bf880849de3ea1bf08eaa106d40e3a9f26bdf7bb2090aeab39e7b26041071920720f2928f5dca172506c79d14b5bec8cea74d4239644d7937016af1fd0eae803703fcf
private theorem anchorPart_29_0 : chunkAtan 3102 50 = (anchorLo_29_0, anchorLo_29_0+5430) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_29_0, S]
  decide +kernel

private def anchorLo_29_1 : ℤ := 0xfab9fa02e552e993af8cc784def648d95d59f1edb06c7c3deb3ef5fb997822bfd827a379c31ef3b47eba9e6f2772baa7f48be6606fb6e2d9efd71dd4534d3786096c943b1ae226ac4c6a17d94369b2744451ddc5ebe482763a12375816cf66463910f5ff0c8fd4af710211c68223ab9526e13283718c3aa427721039ce6059baa22ffae46ebad54463f084edb4bb16fb015f3fb746e6f8b2db46552c64b349f519c50c1b44b605b10289434bfcead1ea885d83b8a41d6872b04020b6caeea34c106c6fa2e386fc20d5e671b9c2ec2d816e5dee76622efd80025206c696d1b21b080d21eb9d0ecb38a30d94e50861b94bf9c4f0ce302c087d3b1b188c68b1346597eb4e2462fb91aa613ab81926bfa3fe9bcf2a377b180ce54e71f045df72e719db6e4482
private theorem anchorPart_29_1 : chunkAtan 3152 50 = (anchorLo_29_1, anchorLo_29_1+5405) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_29_1, S]
  decide +kernel

private def anchorLo_29_2 : ℤ := 0xf6d7448d05ada9578c8179f35f4f8d059a03b5304b7c1c64219625b906c3cbc1f2c45096990b32d706663130fc5c7313f0371d9be5e6f8226c1dccd1b55f21dd20970850e5c18663fa0d469cfb814cf12ec66f497fc928fbf3dc5b932bccdc96779a8a8ded64a9f6cc99554b8bd5fe391cddda4c0bd1312bc1755f757d9592d2c9c5fe8417754c6cbcffc752675348f912efc7fcabd0397cb159495f7d839effeefa297e29de2d24b1c171fde3aec67bcbf9875cb381259c445d48286b7fff01b258057c9196bd96b574918fcd7f56f33d5a3003530a469b641047a40b2917bb0991af69fbeb09874c4c468a7a6dc79365c9445ba114e6c41639485be41afdc614b0e14f20f819f73abaa04f75d5b58e3455a84b2ec6f12e5309dbb09981fa5ae3a3a1d1
private theorem anchorPart_29_2 : chunkAtan 3202 50 = (anchorLo_29_2, anchorLo_29_2+5409) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_29_2, S]
  decide +kernel

private def anchorLo_29_3 : ℤ := 0xf312eb6c60d0824e921607ef401f348f47f9024a95575f1425fc7faa653658ad8635d09fafa970660579b72dad4cccd5a5b73bc846a77fc89bffddb817a00ccde0a0c1e4ed13d93db6dcfa398a4b90c96783ba02559f12b9ddd1b5e3cd1ed03c36721308328f8a11eb06ca4fcbe2db71068544d046885bde0b16cad8a4c7b4bbc9521f41d7555721b3d43cf6214496866e917b9aeea9dd2c3448de894118e788d4eb73fa0adf1c6ed766be26263f2e300fa4d5f345173140ec3871e6976615225b79b195c572a755d7bc636c8b52ff997d92c24b19c2698a64df12589a5887f3b80f4b76821bd7de7291d6049a22dec830393a63a3f07ce7e5e1f7168d7b0a60e8986e1ec6402abc87b23c6e484073fc9834c057e960ea398493520e450d36f4c17420e6
private theorem anchorPart_29_3 : chunkAtan 3252 50 = (anchorLo_29_3, anchorLo_29_3+5424) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_29_3, S]
  decide +kernel

private theorem anchorChunk_29 : chunkAtan 3102 200 = (acLo_29, acHi_29) := by
  have split0 : chunkAtan 3102 200 =
      ((chunkAtan 3102 50).1+(chunkAtan 3152 150).1, (chunkAtan 3102 50).2+(chunkAtan 3152 150).2) :=
    chunkAtan_add 3102 50 150
  have split1 : chunkAtan 3152 150 =
      ((chunkAtan 3152 50).1+(chunkAtan 3202 100).1, (chunkAtan 3152 50).2+(chunkAtan 3202 100).2) :=
    chunkAtan_add 3152 50 100
  have split2 : chunkAtan 3202 100 =
      ((chunkAtan 3202 50).1+(chunkAtan 3252 50).1, (chunkAtan 3202 50).2+(chunkAtan 3252 50).2) :=
    chunkAtan_add 3202 50 50
  simp only [split0, split1, split2, anchorPart_29_0, anchorPart_29_1, anchorPart_29_2, anchorPart_29_3]
  dsimp only [acLo_29, acHi_29, anchorLo_29_0, anchorLo_29_1, anchorLo_29_2, anchorLo_29_3]
  decide +kernel
private def acLo_30 : ℤ := 0x3a8d1271d01621413373921a6b3088ec33698425ca199fac5d4d99655e83ab7c66fc950f45ec87919f9dc685c1b736cfc6d7046ec599e1210aeaf1e77fc1241874a3f6c578632a367e1fbcb68613c35d018825e2c6de0d2c9f342c961c63d074727c9421cef2570f7d49917db44a8386f4347664db7343abcc9830418aab11d19cb6d169b2cb6d550304a221d653af12b4c2aa747a2e907dfdf7b866b9ba982cf5a3d33a973863174891b51d97b7761e37d483482d55e1c49c19e7654545bcfaa07eb6e16084867abba142956dffb03b0fe8eed8b20e9840c5dc9a075c7dbc50e3c63e3a9f39b024ff8345475e05b95da2f16f40f6baf0d44969ff707b6f6f22bd79dee2972adf60389cfee0a0d4dc76861f871808f4027772498f0ca3caca4f276c5eb7b
private def acHi_30 : ℤ := acLo_30 + 21641
private def anchorLo_30_0 : ℤ := 0xef6b9020dbd883d97a593ef7bcc5b5595104ba13e6f7bb7255a8fb936db6203d09f90710949c30ed99cf60f355ee0f9f1843b240e8f83fa552913c60b8a0a361709a37eb476b6f2d018d1c6ffe0482c910c912f014310c1563bebbf24a8605ff36ee6adb02a7a94abaa60c3a869852915399d92b5134e93557399b65c42d24315bd48db108b1714670898f45932b2dc9fcbf992484fca4eea2a4efb94b5ac30e44fc54fc13e1d4ac7da580682f29ff46d91270084ad53945a3edca839f55aa8d969cf191a43ef1ca124e558734f2021250e6c1cf6107e460f87f33f4b314749713adaecabcefe50ae128b5c1835c7f8239f4224e2a4f0e39fa29286912812d66d76b1edbb82da2b1cd83bd643ce79eb087858fc51695fb9ba3c94795744c6728f0125a12
private theorem anchorPart_30_0 : chunkAtan 3302 50 = (anchorLo_30_0, anchorLo_30_0+5414) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_30_0, S]
  decide +kernel

private def anchorLo_30_1 : ℤ := 0xebdfe8edb7ada22dddbe940e7c8274d4810c068a1816594fb43b142f354ffacf47fa02a3d3fbdf242da57e21fffd86b7f06e9fa3f452ccc4a9e7345029dea4e2eec1e3032f2c66ea0c113645807e6a5cf695f874d4f8ced2228b29681949d03f1686999a9238df45cd78b00c1866743a50a5b04944bebca1141b1b8c1e2d820938b8c1af9d4106f9e45bef6b6217abeb551d41f09603b08033832773be0670279fe3134af7d1b61f4bf88ef8d745a922c5c3e5ea7762f51056ba3ff2f78a6dca98d80efdbff0672a1fb215523fddfea8a6f234bd6c965cba5caba9b628c74957a665320bd924351a679b15646594152c27f326ce3e89e3f44c72d635659a90054e8cdc36414e67c674190717083c987fcdb5de391e797046f6861effc914dc180f6dd47f
private theorem anchorPart_30_1 : chunkAtan 3352 50 = (anchorLo_30_1, anchorLo_30_1+5403) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_30_1, S]
  decide +kernel

private def anchorLo_30_2 : ℤ := 0xe86ebf55b60bed4aef312bf7f270878c6a29a3bad67664b0b7ac5dbcbc21d1e8eee1a26d0fbf0afc5209b5780423d27bf242a3e2f0d3660cde39eb32365a7731b9aa5366f04ed9a775d5e2da77ae6a6c0a28f24b120aad1ac86ae40cbd98339df27e2add0fc9f9c1f21152425fdf48284b08321f1584637fdc7388c2074899b7f98f04cedb144bd1cc527f944da22c685129b952dc8cc6df9954748d7aa541dbf8a941bf5ccc60b97e5c4905cc87df1c2957cd4250bee01c54fa52efcac3fd4a076d25d2b0ea8d162a4a8b9fbf2f0d468d51c351b1043b63785a497849067e87123fe3bd4ebddeb84ef8e82ad837541ff0b9d6b105879570912ee573c297e500992aa3aef34d8ae9ee271c716fe8bd4370161843d101ec1e9740fbacb0d22d60a23043d4
private theorem anchorPart_30_2 : chunkAtan 3402 50 = (anchorLo_30_2, anchorLo_30_2+5423) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_30_2, S]
  decide +kernel

private def anchorLo_30_3 : ℤ := 0xe516eeb8b7d000c0eff022a8874fdd08fa5dde03cc158153134928d68912cad12ef4a4d2e6715e0be05dd3cec1640429727b51248b7f9f99d3fcc294e33882113138fe021f4bf3a95e8795d86b0ade3e06fa607c72ac4ac7a48dfffaa4d4fd6ae7d612ca4a7aeea55a69095245ca297b53ffaaba0bbc316681bac464c10ddd273d50c26babb0113e0f1223d82255eb0da92412dfab5beb916ffefab117a30dbd7cb489a30b0645ef4120f972a87fda5db51a114dc2670dd771fc18edf2b7ba07d10947b3f32e81a15dc932ddabfbf5af796433aca247078d90447952a2f9889870111f160ec909726077a1251f33ad0bdc75d441fd4e85a5bed512f57c434fbf187b4f6885e460a15a0c0d1d5840d2f49ca6eb3e892ecf75f3088e884e793450d5157916
private theorem anchorPart_30_3 : chunkAtan 3452 50 = (anchorLo_30_3, anchorLo_30_3+5401) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_30_3, S]
  decide +kernel

private theorem anchorChunk_30 : chunkAtan 3302 200 = (acLo_30, acHi_30) := by
  have split0 : chunkAtan 3302 200 =
      ((chunkAtan 3302 50).1+(chunkAtan 3352 150).1, (chunkAtan 3302 50).2+(chunkAtan 3352 150).2) :=
    chunkAtan_add 3302 50 150
  have split1 : chunkAtan 3352 150 =
      ((chunkAtan 3352 50).1+(chunkAtan 3402 100).1, (chunkAtan 3352 50).2+(chunkAtan 3402 100).2) :=
    chunkAtan_add 3352 50 100
  have split2 : chunkAtan 3402 100 =
      ((chunkAtan 3402 50).1+(chunkAtan 3452 50).1, (chunkAtan 3402 50).2+(chunkAtan 3452 50).2) :=
    chunkAtan_add 3402 50 50
  simp only [split0, split1, split2, anchorPart_30_0, anchorPart_30_1, anchorPart_30_2, anchorPart_30_3]
  dsimp only [acLo_30, acHi_30, anchorLo_30_0, anchorLo_30_1, anchorLo_30_2, anchorLo_30_3]
  decide +kernel
private def acLo_31 : ℤ := 0x374c408303d75f92c973247e9d8e09468007c8c3a51c51084da5dc4f2f8cab5aac67c0c6bbec19a7a6a73745368e3a52959be010051ffad3351503c7f3179d355d75ade280d8c993de04d4d03eb91fedb06a4a5898d31815892e762a92d6d0a52f6b8ecffb1d9142880e1b0c540fe30278ab2669e962b9aa70be1a655f1cc6fe81f2269568b1ade0c482efca56e71d5d3f5e8a02d043f574d574c475eb9b09d988ed3117be67d85f31ea07544373e05049ac972099bc0c5a427c2518cfd6adaf783cae30aba84926597dfc30c628f4f662ee868939ebea3d15280402a94d5d1d6c61e9d93f21f474167af547f6edb02489ad23fbe011d092eb9f10a93d366d94b4b549bb5adff2aafe327c50ccf921276193d59e81527146425ddc4bd71c7fffa8566ce15
private def acHi_31 : ℤ := acLo_31 + 21666
private def anchorLo_31_0 : ℤ := 0xe1d7630f81eb5c7b6b79c1830736cce075bc066411c6c1138c7bdb17135a1494ccbc6af4bdc566c6ff91fc715b924cc77704bb9e0ff1ccff041b28d4af770c48b92a1488f73519ec46d980b3bd097d3b0797ef0495e4eb2fa8d3db777615fcbb8edcdf41284165425ddfcd153c66702d3f839e82917ccca9938a4d978c7b2f1b2f96d067f259d3668973e0462cb712a0fabd00e8f6865b174ef05667a34cbab06664933e79ee9f363f3e63b8cc797e7981e03f5cc6e0d32584d3a24eb845d0afced27b93b32fd23660d61638f86ae720dc7dabf02a5c8bf7af96a4328ce2b0b8e700187e7af4939fe3a36769f2d1d2346b9fa15a1b61163224b4ee84979f57fd918fe0f9715f9b069c71ec4d7c26ab05e0cbae7a8ee322a48b9cb6ff4f36daf25b6aa546
private theorem anchorPart_31_0 : chunkAtan 3502 50 = (anchorLo_31_0, anchorLo_31_0+5411) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_31_0, S]
  decide +kernel

private def anchorLo_31_1 : ℤ := 0xdeaf17c2b58b21504540722d66033cfd9d8b169d6fa92a2cfcef63eaa7b0453b2558b0bdcd03a7eb782500502738763e22878514cc20149a92c29c2d55102713b8a4fe722ee63eb18e7a70d36eac64e8515eb27d6bbe822c85b4e9210a4a70ad5d9404308b3c96418199c76e4f1f44ca321e43824fa534840a5e78b53937b6df7777f3a82b8a03f926f8e660395576069e6c6dbee9a868dc280eaa82bce2d691a3350fcc47c5e443256b5b5efc0a5a64727b9efa100ea5cba7668b74a52269c2860900c4d641cf803e1eb3df9f4fd45b6d447bf45f18c682be8f1065969853e228699ba336a6860b007970a2c6c83b36f3200e72ff1b5395f03b0b1e3669632c4790e8d8405e3b7468e6af909e8cbfe0a166af12e31a5b6317249ae0e34d0eaf4d0a3817
private theorem anchorPart_31_1 : chunkAtan 3552 50 = (anchorLo_31_1, anchorLo_31_1+5415) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_31_1, S]
  decide +kernel

private def anchorLo_31_2 : ℤ := 0xdb9d169a5b527a625e185488caf5c3cefdd386d495b23f78203897dfa0bb680eb17cbb421f852f8fb7566b8a0d1c4a5e514fefbe3b27b10e2d4abfacfe1c423c61790fbe03e7a2f8789d8265f8ed9ce927668e1ecfc372502280692d14d570e99e0a945279593a2406f8bfebf3886ea882b8c3dde5c6e2334d7c55de10beb2b8de04e3066943ed9844aee2472b60fe3a5ef94ead540b65b3e1ede4924b371e621a8256961fc5e048154b436e341b03e41ac3996e868620f79e901b6e5c4b1aa1e02ceb76862fca8f010a0364a29046ec3b1ca1b1aede9227118d968e2548df4dad9f9d8d42f87c8fb8f856ee2ce952ba61a488dba28d6ed5f355e863d1e14d7fdd0a273b77b38d270cf4ce950d31e6f1b6ec860d9d245a7d282c97b8446296281e3a27c6
private theorem anchorPart_31_2 : chunkAtan 3602 50 = (anchorLo_31_2, anchorLo_31_2+5421) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_31_2, S]
  decide +kernel

private def anchorLo_31_3 : ℤ := 0xd8a076c3aaad00fe885fbfb0a0b0c6baef61e8643aa2e5cc30b9ee119d04f3cc22ea357714735c383b660c07d8fc97c56ee1d08f3ac61a8b8d27b7d02ed65dbd0412bb6ee3899da7925bd916c6ee7fce864775e8bbcaa1ac41de34e398372c006c3d753b8501de809a6f5c55c1f00c879657c0bbcf42b746207c8a2b1b5ad7349a0ec24003f31914531353b7dd044ef1fdc5e2d7d0052da5fe5f61e20e49edf46ab717db05032231a4ab72be3a9f28428ba9fa443e4b2bbb5cf8085b43b785e34ec27b3baae3261ff7e0f58f28444cfdaa099efd666abf2fd2ccf5044c11edee09154be4fd8bb106ca9a25848857a222da6e071544133090b1ab288d337cd0a19529aaa8848dc70dd0da5a99a7acc09de01e764d06053bdf5aefdb24fae18030beb7c8f2
private theorem anchorPart_31_3 : chunkAtan 3652 50 = (anchorLo_31_3, anchorLo_31_3+5419) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_31_3, S]
  decide +kernel

private theorem anchorChunk_31 : chunkAtan 3502 200 = (acLo_31, acHi_31) := by
  have split0 : chunkAtan 3502 200 =
      ((chunkAtan 3502 50).1+(chunkAtan 3552 150).1, (chunkAtan 3502 50).2+(chunkAtan 3552 150).2) :=
    chunkAtan_add 3502 50 150
  have split1 : chunkAtan 3552 150 =
      ((chunkAtan 3552 50).1+(chunkAtan 3602 100).1, (chunkAtan 3552 50).2+(chunkAtan 3602 100).2) :=
    chunkAtan_add 3552 50 100
  have split2 : chunkAtan 3602 100 =
      ((chunkAtan 3602 50).1+(chunkAtan 3652 50).1, (chunkAtan 3602 50).2+(chunkAtan 3652 50).2) :=
    chunkAtan_add 3602 50 50
  simp only [split0, split1, split2, anchorPart_31_0, anchorPart_31_1, anchorPart_31_2, anchorPart_31_3]
  dsimp only [acLo_31, acHi_31, anchorLo_31_0, anchorLo_31_1, anchorLo_31_2, anchorLo_31_3]
  decide +kernel
private def acLo_32 : ℤ := 0x346320762aa392a4574f2ac589834d47780103fe68beb233c0e17348893648fd8a08eea0bc73483907a443be63fdfcd97a32fd73c174b9169c3a5cf67819a2f597281df0598449b572108b19eb5bddf3b7eaebe11b032bbc73c1403397e9b5234daaa0718a2663bcc02410f45b35f3cd8baab66acb6a2d5990b3aaa33445f1a8e690f2c813225598057e11ec05cb451a68dd11bf120b3cd6dbfcb81dfef725d1cdbad32de75723c73916127c97ce2a5fe6e8683f5e29f56d1f6c8f71ca1c99e991893469ace3f15058cce028c59903cf7bba26b310f8af1480340f437a67ca813e328bb429bc8d0be3085bcb4d418dd138b593750f28fb4636a89feb21b9651f7471e7412e2f9b07be0f8e357aeba27fd823f2133bf4a22ad62ddea87e39d7c85a1e6ec9a
private def acHi_32 : ℤ := acLo_32 + 21638
private def anchorLo_32_0 : ℤ := 0xd5b85beaf68b229294a1432e70415735af2a1ef3d37b3eaf0b07623b92c5a93115f2f822c2aac30dfee47aa9da8d9e0a2e862ffe0d4608302384a2ad63de3b38541a34fe760577e3c8f1e4dac992a387c600a0938b85e861456875afc3a6a12de9eb0df1cc33feeabf295c99a89b8c529219a8fa87b224223c182cae71ba605fcd2c29803ffdb9d8f8adf7ca3e31397978e83ee66826d7351c26e0ce439def4753c49e469e1ff07e73b844f6b478faa79eaa874592391e7ae712f76bfa81e1e0776b316a2ee069d6023f3c40347f73162eb1d73c0e6a1b053849e354960af99c1e37919edf484d179feda461116ab42777274430fda70838084663452b71093ef347a4bab488c110519a9300934115d56c381cf797bd26f4ef8a8f6ac2ca8e15282c2935
private theorem anchorPart_32_0 : chunkAtan 3702 50 = (anchorLo_32_0, anchorLo_32_0+5401) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_32_0, S]
  decide +kernel

private def anchorLo_32_1 : ℤ := 0xd2e3f567e17e70b503a559ae32c2ab14bfe4a1455386de2a515ab39741bf7a5c828e5003fc17566e75d13b054caf86c7b9d7ac64ed95474cc8d574fda21106a0a5180d57ca0f4dfdf5185a87b4f1e7477341c5757a8577c7e5ec39816013587bd54118d1985d63bccdea74b72e7cb6e063249e1ffcbe286f97f26bfadd81e132cbddcddaae68faff3091a3f51df3aef791b847f611f542f1d6c4090a3a5cdcd5329c3ffc1d94200eaf31bf75ee44a507462cb0c6e7027d1e0b336b586e7dd186d300f2d6520bcf381063cbab65446f4e9fc803cd09b6731c2cc08a5348ad6172c0bcef1c1e483f52d3fc2bfc0eb45f0a158bf3c2d51ec75abfa41f6fd9b6c0c78488f1346c26670ed81842af50c8c3256be102222725bda86d458d17e719ca101b5f7197
private theorem anchorPart_32_1 : chunkAtan 3752 50 = (anchorLo_32_1, anchorLo_32_1+5409) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_32_1, S]
  decide +kernel

private def anchorLo_32_2 : ℤ := 0xd0227d7a2d262e9d592948e8bb58e94e3bb9f0f75648b6158effc5c9b5e889c7d73a9ea58910b4a257091b4d9d02d1427369c21ce9c9577772358e6948f53efab24862e30d655abf7f818cd45dfef788718c2735754794088c4a12157edb61e1bf7f9424a1fc45649119d5c6519d64e98bafd8367ee3557d38826b851d01ee4e9ca97fd1cda15c7512325039beb83a93a477ebca17ce08be584f0c1e73905e454b9535e82f2e10f04f8c5997900ef76d5ba88ba428a92d1a67e5463b6f36b8c94e671e21bfb03ed3cecaa86f1cbefdab819e6aafc850d27fa66f1fed63ebfad046e4c0660adcc77baecbde8b073bf716134ddc3ba1c1ac1dc882546f09ebd8b4a6a969fd55c8a1ec897d8de33a8d6a3970106d2dc4f25eebbdb1e9ace68ed4d88d0af491
private theorem anchorPart_32_2 : chunkAtan 3802 50 = (anchorLo_32_2, anchorLo_32_2+5407) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_32_2, S]
  decide +kernel

private def anchorLo_32_3 : ℤ := 0xcd733895a50968608382c69339d7e8ded5478eb60ea0504d22b558ec08f6e28330d3033f7f61b571ae856ae97b9fd783476838bc32a6ea756516295332b5ae85c70739cc4aca7ab5e37ce567d93a5ce3d3e030d334dfc795847541f2dc05f6a95bfe4c309bd893bfe413682e8aa994bc39bd475bb34f3389feada604d820eaad335bb554761d48331c6f32c741d72ea1deb8a94a8ec9aa8874918be8fde732bb09b71eb38a901af61eeac9c54a160ee22e06c04540ba8e1e9c9d4e1cc99332687fc004388da29d23ab605231a30d5ce76b8a25782f1990a6f7c766a263d85234bd4f7a21935b7cd80dd00dccacbdd2cbeb5823217e0838b2da1d278e0c82af3c28a474266c81e6702dc87fc49022e4c93a1594ec3b74df24485be458532a4f87d1505d3d
private theorem anchorPart_32_3 : chunkAtan 3852 50 = (anchorLo_32_3, anchorLo_32_3+5421) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_32_3, S]
  decide +kernel

private theorem anchorChunk_32 : chunkAtan 3702 200 = (acLo_32, acHi_32) := by
  have split0 : chunkAtan 3702 200 =
      ((chunkAtan 3702 50).1+(chunkAtan 3752 150).1, (chunkAtan 3702 50).2+(chunkAtan 3752 150).2) :=
    chunkAtan_add 3702 50 150
  have split1 : chunkAtan 3752 150 =
      ((chunkAtan 3752 50).1+(chunkAtan 3802 100).1, (chunkAtan 3752 50).2+(chunkAtan 3802 100).2) :=
    chunkAtan_add 3752 50 100
  have split2 : chunkAtan 3802 100 =
      ((chunkAtan 3802 50).1+(chunkAtan 3852 50).1, (chunkAtan 3802 50).2+(chunkAtan 3852 50).2) :=
    chunkAtan_add 3802 50 50
  simp only [split0, split1, split2, anchorPart_32_0, anchorPart_32_1, anchorPart_32_2, anchorPart_32_3]
  dsimp only [acLo_32, acHi_32, anchorLo_32_0, anchorLo_32_1, anchorLo_32_2, anchorLo_32_3]
  decide +kernel
private def acLo_33 : ℤ := 0x31c48907eb2a8f5424b2ede01ce6cff3966ae3d8a3501bed708610f33b4dea89eb239604a3be85fae4cc56c2afab87b5d705a7a981a04a3154a7aecf98b430bdbc604695cd73494c74a924c2c4e945500ab0bf59e54802844086f09aeaf89e013b93f39ff7ff3b23294c2f7d0ecf9ba6286ba0e3be7c1f16104e0e2fcf335a2f1ab868090636b15eaee834ac961b487845c0f1975aea39a1c5ca00ac18685df02735ab9e65a7352ef4485effa1cb5d9f0c160ba87802ceb6c443601be630a33b6727d9c65aaaf296562033b8e161a5e3c0022a3bfeb12becae17d2257babee419174e4935e1f2240f7142ec3a209dadcc85c57013b1f565c88061a2e0fd75e6205d43da8791a0cc2b8b342142ccdd8614d7ceaa472677a8f9e72615e0f13d08b315823853
private def acHi_33 : ℤ := acLo_33 + 21640
private def anchorLo_33_0 : ℤ := 0xcad574bbcc18968b67e1c2391a50537eab5c20f860f146ebd15bd82adba9641151e8bfd682cd45416af6856b1410a6dc2c14036235e8ef8de238cbe8b7c1350f2b4053245902f16c4eb9dab12c7f947ec2c9242faf8a232404c1294ab413a41d818a2c641d8d041ba3bb66d497f7f1f1f2d583a1960c6ad9e24920ab960adab3654393d9dfcf87fe3916ce7dcace154edd92fee81c756bacf65094e6c45b56233dcc7e6007e657605a712f991336f80c8891b8687b0ed37c0fec1c6c226fe4aa3fb083779c779e0ace0399c6a03a12d9d961dedf8cd8b4161f165321aa9a2d146bb4d5799ba58b7a64bbcef6b177e8bf0b5f6ebc1a2a659fc27e505541879a56811253e62d03e9f280a1939de114e6e757d545fc81eac480c22bd2a6ff28ed429991da4e
private theorem anchorPart_33_0 : chunkAtan 3902 50 = (anchorLo_33_0, anchorLo_33_0+5414) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_33_0, S]
  decide +kernel

private def anchorLo_33_1 : ℤ := 0xc84888e216c0483b7878b2a2ca11beb1e2f53ac8cef820fda60bdcd35ca6422946ab724bf4e24f11b38274f26f4b47ec6dd391a023903b9eb62397fa5ec9c9262085a9ecd40599a24da6ee28d34158471aa6503cf94aa72083bec9a364029e43400db5a4bd98b9a1930ef4f2567a477817cf58665d80eb863a54cde0f5986c19ad7a593244cbb8d2b46ef383d536b7bfe51a8c351e6f0293509dd9c2ff4aaea920bc8dd7750148e7e660fd47c59da5141d47a6601e424ea8069ab9f6cbe59e761b8b0bfef5b8a913d302764996e19e97fc3529c291a3cb5252c39c5ede074c67d63c712dd5e19a9ea7c254d3587cc9e92e4acd4abfe4462d9caf87ef08288f84a6b2e9294cc50e5686850c1d50f44efa1476e109c80638c40fdfb68b281c29ac1d62ab88
private theorem anchorPart_33_1 : chunkAtan 3952 50 = (anchorLo_33_1, anchorLo_33_1+5406) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_33_1, S]
  decide +kernel

private def anchorLo_33_2 : ℤ := 0xc5cbd4639a4545350c96bc1ea8e155800fcaf04d02ccc401625f40fbcc21c0c374ea677495a0d63ad772c4c3cce79e0c199d84b5757343947db8def8d3e60e7c1e7db4185622b3840e779f8d29bd74944b09db3dfee5712dafdf118f1f87e5ba348a52d55f4864847ea1b696012579f9f012d28909e3a67ca96af8059bf5096c0d81b566cf94eaa030733692b0fdbc104f64dc93f99cdbdbf6006f049f7789816b1691f5b8a51c08fe68e9726a36ce9be8e839b63945e6c09fef7d6ebdf83cebdf7ccf6c72eec44ff4ddd82d00bd30fd6b181bb246031094e2e7ca88fcf06060961c8bb912e6aa03fffdd0ad01a8391bca9d8502f5f1f6e0b1573e167d0ffe83e4aa2b812dafabf66ef5175110e365df58e787d129fcb5ac53999177954423b3028bf77e
private theorem anchorPart_33_2 : chunkAtan 4002 50 = (anchorLo_33_2, anchorLo_33_2+5412) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_33_2, S]
  decide +kernel

private def anchorLo_33_3 : ℤ := 0xc35ebe7d358ad1465e3dad0741299788c891f17c024b92ec2e9a1939b06d41a0a4bac6b32e97f52056d9ad09aa74ee88bcd560e04b1834543465aa1da0d1ff2a5bc0b833540956349fb9e3c52515f3a68292a5f3acc5ecd1d010053177ebb7f8c31d052145858ff0df56e573fd6206fe8c025faaea50f4843ed7fc6acb9d52b88b46de1d6f3aea79d08a523510b1fe6549fcb1c47a2250001fb12d13236850b4a9bb1bb924e6969e054ad9a6d9aa6e34329f2208ad95e2878dbfadecb6bc73aa37c53d82a5901df6cc1f5350de417bccbf737f6b86932ecd8cbb684e352d0a3c3f4076d55d8453f264c6f7c31500c208817daf09e1f4c31a6fdc8c8636b5bdc150d471f6ea2827ec15186a3689f0ea54129afb6fb289f608c180fb3734b3ce115c01baff
private theorem anchorPart_33_3 : chunkAtan 4052 50 = (anchorLo_33_3, anchorLo_33_3+5408) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_33_3, S]
  decide +kernel

private theorem anchorChunk_33 : chunkAtan 3902 200 = (acLo_33, acHi_33) := by
  have split0 : chunkAtan 3902 200 =
      ((chunkAtan 3902 50).1+(chunkAtan 3952 150).1, (chunkAtan 3902 50).2+(chunkAtan 3952 150).2) :=
    chunkAtan_add 3902 50 150
  have split1 : chunkAtan 3952 150 =
      ((chunkAtan 3952 50).1+(chunkAtan 4002 100).1, (chunkAtan 3952 50).2+(chunkAtan 4002 100).2) :=
    chunkAtan_add 3952 50 100
  have split2 : chunkAtan 4002 100 =
      ((chunkAtan 4002 50).1+(chunkAtan 4052 50).1, (chunkAtan 4002 50).2+(chunkAtan 4052 50).2) :=
    chunkAtan_add 4002 50 50
  simp only [split0, split1, split2, anchorPart_33_0, anchorPart_33_1, anchorPart_33_2, anchorPart_33_3]
  dsimp only [acLo_33, acHi_33, anchorLo_33_0, anchorLo_33_1, anchorLo_33_2, anchorLo_33_3]
  decide +kernel
private def acLo_34 : ℤ := 0x2f65d32a59b80b519aa5052832b39c15d2b828269d999b8adcb3a5863ac4a2df769f440683421b83a2cbc1cd5c4f5d0bbd543ee5ada392792077dcfe69308708dbd4c1c57fcdfe492ce2af8a66716217c01ba12a5fc5fd22e2836368d498a07106cdd52606c7d2341c6a90cac1442e019eb38db6fbe58a312702683ee61780d446fb64d6a33fdc6663fb295debf5bb0af3424750069e6502f21f04c3f1820af721551ec92505e851a6f22b838caf55a24e675de179c54d8dc5284a8f091c8741271fc797e461f6ff6866d1d1d06a0f24dd124adc8ae88b47e4ea6181dab9beb4b384d5fc31e8f680ca3244d1f104c5b87a77b8753c2fa2c01771140265bc666d42b065c257cda2086ea478639416607c25de5e1e649ce3957fec876ee978fa54ba3f866e2
private def acHi_34 : ℤ := acLo_34 + 21650
private def anchorLo_34_0 : ℤ := 0xc100b5d34fceb825c21468dbe8680fb38c5af3cb543e9f50b8da812785052911d877befb1d68bf68e8a8977cd302600bb60b26b3fe9c1a726448f33bed79e148ead0aad810f39cb654fe8d616ab3f7a49aa35cc2cea94b9b63681c66ea70336a9eb2422b55de7839668065264e5a3453ccf5f223ee01c6232ea9e3bbb3976c206e86aa9f40f461b750393dc748c650007dc6bd7f05796121d08c5b40975fcd416f2575dff7a471c3ae58ec26fa630f69352ecd989aaca4f17e16626924d144e467c1cf699ac31b1abc0be7b1338820072157008ca3dae3f52d332f50b773126caf01c899779f7beb9054d30abb776106345f5068c80148ff5ba75741e162b9c299519fb632210603119b55a10390fb0d0eda16100690afe189b1f7ee081c8ca6f2d88ca0
private theorem anchorPart_34_0 : chunkAtan 4102 50 = (anchorLo_34_0, anchorLo_34_0+5431) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_34_0, S]
  decide +kernel

private def anchorLo_34_1 : ℤ := 0xbeb130005fb02c980ca0755ab13e91326ef3dcbbee5fff84d153aff67f343a3f8cbd834c5ab221a55b16f4e486ee1aa78d42e0df61b81dcd51a6602cfcb9cc73626fed4534e5fbfbdb2e96dd57eeb22491cdd787415ba87a6411621733cb1b7a942fd8cd2faa94b7afb769c889afaaf3a5b6982b9a9fedc29aa12bd4e65a4c99f940a03d6e6bd2face4e3d672e3561bfef06f279a01f03e4c0e10e744e5e5277f459b2ad1bb69b99fb2439b42d3faefa912058908baa73415511c5bc823d4ecf771fbbecca6ca56d2fc4f626f2437f2ea4c23e3878b967b437e30972b41e3d1c60ca6df5b11a30c1d6fe1e8683fe748373137f32fc3e2f46280178955f8af73bb323965e2375d97093278e8651c0bd585a37cb579da187acab11dd51e37e1a5529a01d54
private theorem anchorPart_34_1 : chunkAtan 4152 50 = (anchorLo_34_1, anchorLo_34_1+5403) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_34_1, S]
  decide +kernel

private def anchorLo_34_2 : ℤ := 0xbc6fa92b804e01f0cfaae0ee7b7a636df0236228710f8567732d2fa7cd8bdba660c299dc3908b71e7c4973448b9cc53f304de82ae132ed76f7e3ef3a69875d1c39af1d274d3e88b3aaba3e45ba84ea216372a834c40a65f5ed4b3b4945b214bebf18effe6dcdbe4e673a6661ac6b228637b7810aa9e70a4c5f10ec232558af87ac73a37bb031170fea2c5f49ec30df5b3d2f92182b5dfc8b69a2572a0ba944733ed8de9104fc7c29cb1607f840b88146cb5cabdb88875b47059ff67748bb3a464a3544f04459f1c3a0b33045a122238a34976348c53f6e5bcb68fe5c902eec6b1dab51dbac0d4729aafe6310fc21028583cb999492d871b467d395f95341ebba4ae96372055d6e15a4af3660fe7649dfd21e5c186b8ec3abeb0de618a68732a377260b87
private theorem anchorPart_34_2 : chunkAtan 4202 50 = (anchorLo_34_2, anchorLo_34_2+5407) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_34_2, S]
  decide +kernel

private def anchorLo_34_3 : ℤ := 0xba3ba3a66bb3ce6b0bf0935e1618bd0940104fba25eb9470cddef79dda84eeffa3fc644482fe200d6cb31d2fdf6890c961a7fe9c98b201db59aa8d433f4d65b5365c671369c7c32cf3439621e9ee8d9171d636272850782273717cc5e59ca36c7ae24769792658024936d75b8fcdde4c40d4d0158bcfe4e047ca883aa22da5025b7b5f11d46c7aa436febb665c2f1f938a2732ef98efee9d26e08b6026b94b4572f9e5743806fb92fa8f8a65629a1a7a54ca0c12ed76656279bc8a53a1fea61848e5a9379c95bdaaf9e90eff3fb32f8dd6740bbaccb4fa791e26e0fdafdbaf570ad5d75849c8743590d2f87cd4b583787c3d1e236be242078b94da55c796ca1b93a7c29f21e5d2fda0d56bb0ed9e057d22b5a4663a0d3e1ddef6bb96056dcbac1059b167
private theorem anchorPart_34_3 : chunkAtan 4252 50 = (anchorLo_34_3, anchorLo_34_3+5409) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_34_3, S]
  decide +kernel

private theorem anchorChunk_34 : chunkAtan 4102 200 = (acLo_34, acHi_34) := by
  have split0 : chunkAtan 4102 200 =
      ((chunkAtan 4102 50).1+(chunkAtan 4152 150).1, (chunkAtan 4102 50).2+(chunkAtan 4152 150).2) :=
    chunkAtan_add 4102 50 150
  have split1 : chunkAtan 4152 150 =
      ((chunkAtan 4152 50).1+(chunkAtan 4202 100).1, (chunkAtan 4152 50).2+(chunkAtan 4202 100).2) :=
    chunkAtan_add 4152 50 100
  have split2 : chunkAtan 4202 100 =
      ((chunkAtan 4202 50).1+(chunkAtan 4252 50).1, (chunkAtan 4202 50).2+(chunkAtan 4252 50).2) :=
    chunkAtan_add 4202 50 50
  simp only [split0, split1, split2, anchorPart_34_0, anchorPart_34_1, anchorPart_34_2, anchorPart_34_3]
  dsimp only [acLo_34, acHi_34, anchorLo_34_0, anchorLo_34_1, anchorLo_34_2, anchorLo_34_3]
  decide +kernel
private def acLo_35 : ℤ := 0x2d3e47f0fccfd9bda41845fc2a86120c333837797ca9958b20384dd9680ad3afb8d3aab8f61fadac631a06794cfaafea87d7e2f30529953df04eefc8793415d23682ba2a5205a4fe06ea5dff66dcbb58e3822b646d5e1df2b6dd330d39789683432e64d0b686239816edd2cd0a5a672e1cb8ace1abf110d55dff8d126ff448943eb2881e2bac0cee1e9e59ec9278c10d5949dca71d207cdb38e0354e2e69ba74aa17f04c425b1ab22c7a50246cd92954f78bd6ac34e9e7968fe61340805f307e62516041bf2a82bcd9131bc4dcf7a5d15ce64f68d0c2d1c63d9e8df74be69c48fa87e2f7800407443e723d163808043c2dd555eaf7a2edb311c2c4046bb22e46a6dab337b26891e91cda5da420087d5d0ad409c5f44059956610c2dddb9b59853463be281
private def acHi_35 : ℤ := acLo_35 + 21620
private def anchorLo_35_0 : ℤ := 0xb814a7924168b58c65a0180782361805262f46a9baa4657227d4db0cd835e747af629a4a1c0c26ab4a3f99082708a1cd090407025b9b7294fd187e59900f9e26763a32a56c6ca959b2b15bcd1ffcd9d514949c9ecb7984601c6c12f83cba876753e2200eab6905d2ca1187d7256e173641bbd3d603af2daab2c3adcafb18d16355b9e8afa5bd66f009cce7a3af65afcd63a7611ee4be6b3af67108b1f66d808e27aa0e9a47ad9bfef7642c0cb5a7cd0b5b2120ddc3bf5b6fc76091e62f1a60f6db754163144db98849c63e39733e39b7a66e28b1fb9a4b63bb35ac8d523a49e206d3f91d5b7fcf4b9b27082d70e1597be902f2df3c83c53d2b672f9b1202b2ad407b2629047a468e3ac9bcde07a5078e294cc822156f3be16423b0f178f50a5f23daf5f6
private theorem anchorPart_35_0 : chunkAtan 4302 50 = (anchorLo_35_0, anchorLo_35_0+5418) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_35_0, S]
  decide +kernel

private def anchorLo_35_1 : ℤ := 0xb5fa428a8df2f3696d66fab508aea003f6b9ed33445c1a05dc70ede9216bcd0738174b81262ee8310bb5a4ac6bef9e8cee971aa8e0c05b8bd55bdaa0d08f85e97eb3416bc78d809eb406ecadb3098375e623791ee714b93572ddef1065ef081449ba3111959d8d9c9b5cb33e03bb4d4296398357dc5b5883733041bb0120b0c1c573e6cf157b9390d9bd33e8aaaa473061d40246576631adbe27d0b8da6742080dd50a71e2a4b138abdf40aaa862dbfd19c9e7ebaa90f1fb777a4abe5f1d9ca1adc2c1fe7867325148e9ebc482099d974165de0806bc34aef5695272976b2f4cec49d5d629c6cdbbacc876f48c4691c37b1ce20bf20beddb8889fcb7343224fd90bc81d78e85325f3641d61ca7058750ec8cbdc1560e11ebf9c0474ec7bbf240837e3d09
private theorem anchorPart_35_1 : chunkAtan 4352 50 = (anchorLo_35_1, anchorLo_35_1+5419) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_35_1, S]
  decide +kernel

private def anchorLo_35_2 : ℤ := 0xb3ec075614b72dd8e65c30929c25229d2b56a502f7a208fcfb1f8cf666b340f778be202d7f718398c4de4738227015e6463c1999db85438405d8ca43db8e001fa86dee5c7c1f62363c92009c1f2c5c2c0c37bdceaf4c63074613219df85aa7ef7be6e27474cf316fbce1333c6b4ddeaf8e3888d4689f9a25b3292583381c8c5e4c79e82b9fe462415623ed7280657b6a21550140f09c35b5e860bfdd6941808936e1ffee1a43c44ebd05d136687590cad8330e335015a7d13559e10a1003c8a2a148ed3a138781372387993ce6893069fac1190789856fd972189f9c6e6df53527793dab9ebc4612406ec967d3502a82e9a7cbf219cac126ace4adbde264ff023a3de193c76262cfceec20b23ca9e597fdc9d15a78ec136fa01f40634090af9c58bbdb04
private theorem anchorPart_35_2 : chunkAtan 4402 50 = (anchorLo_35_2, anchorLo_35_2+5406) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_35_2, S]
  decide +kernel

private def anchorLo_35_3 : ℤ := 0xb1e98d9ce8eac50b88211c738157461ceb439eb7d3f6d03d041f87aa205845b52d02a596a04e485116cce2a81a42a8683fa6f3eb3ab8423a2ca1d949571438f3cad040377040c3b1cb5b96df7b98fc173132e2ba74073e8e98760d2cfc8530c919631976b28c74a24c8dbe7f112f2fb9655cee187666ed0206dbbc1dcaee7ac08380ca385fa3721fb03795ca4d169e6dadcd65cba546fb14f109bb9aac85642b351debc9e11b999c675bc45907125b7c2b9f53c69038842c8a2c765967b741aafa951380526bbebcdaf9f912f3a9555cebcfd6cb80512c77b73140d86656562b8de722d8dc3d912a5ec588d9b0082e008f8dbdd231d466f1bb56663692890dbd6235a9e6cc2742d48dae269515336159999d45215f9c38196308f53a3873ec174626d47e
private theorem anchorPart_35_3 : chunkAtan 4452 50 = (anchorLo_35_3, anchorLo_35_3+5377) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_35_3, S]
  decide +kernel

private theorem anchorChunk_35 : chunkAtan 4302 200 = (acLo_35, acHi_35) := by
  have split0 : chunkAtan 4302 200 =
      ((chunkAtan 4302 50).1+(chunkAtan 4352 150).1, (chunkAtan 4302 50).2+(chunkAtan 4352 150).2) :=
    chunkAtan_add 4302 50 150
  have split1 : chunkAtan 4352 150 =
      ((chunkAtan 4352 50).1+(chunkAtan 4402 100).1, (chunkAtan 4352 50).2+(chunkAtan 4402 100).2) :=
    chunkAtan_add 4352 50 100
  have split2 : chunkAtan 4402 100 =
      ((chunkAtan 4402 50).1+(chunkAtan 4452 50).1, (chunkAtan 4402 50).2+(chunkAtan 4452 50).2) :=
    chunkAtan_add 4402 50 50
  simp only [split0, split1, split2, anchorPart_35_0, anchorPart_35_1, anchorPart_35_2, anchorPart_35_3]
  dsimp only [acLo_35, acHi_35, anchorLo_35_0, anchorLo_35_1, anchorLo_35_2, anchorLo_35_3]
  decide +kernel
private def acLo_36 : ℤ := 0x2b46b4a19837914ab6ac9bee20fa9dabcb9b90bc1d788e30c9dcede1ca5ccae1dd77cab3c8748ab3d3330d86addaa6c3e03e30b18d6981ba982c78bd42f4c4fa8211ddb969333499aaa64642cbed80b6f6a932bafcd99ef6a59354e828335955a2872e0280b9e43085fb553a12387f117761287db9dcc661e39ef13bff9d60f5232dbc5433c8d8f49b8e2af151fb67a51e6fa344d1974c900c9d57adf4aaefd53284863406d83ff329983ee5f9f28f7d1ea4109c58a6bbef08c792e64220680c3daa3c12d515b3583ae51626962d71141f91eeb62183371f6dfa3bcc2b77f6610ac3cf79295769ea616cc9c9a3510609c0fe0104f727d94f3f39e04ee9d7dc12efb7af8f9c8ae321e81a58bdfe483281cb6456f62abd97b2e5fe7139f5a2a5731ab33300c
private def acHi_36 : ℤ := acLo_36 + 21660
private def anchorLo_36_0 : ℤ := 0xaff271a36c809cbd2c35bda708cf3ac9ba2db4395deb2fe321dd2e9ab9e92df23c4ebe4186297e8480affaae82ef0d88d7c403a4142057ba5a0a25630bd09ae608ca6a07d7d2bfe8a1bfcc2a93b543290cf8c5bcb02b57b88c93fce27fdbeb0eff863c1ce3433f65b134dcd10a1feaa6b385fa39df231a7330d812f03188d8d1bc4ab3aa53e78640f8d3cbd52854caa9feb1c120f97da05954f454c3fbbb7d0705c67144f66dfcbc11cc9d0264dd4bae746addb4a4935f856738221d18e19a7232aaa4b6f47aa01f6298aad86d630983cb973d6f36c65af0dfc06e9729f12471ef266807eabd2e38e5696c38650aedf9d460f6132d395b560a1c76d043d0edb6ae33adb94894bdee5250884105db345c3f66046a4d3d76896afc9a19ff217e4f9995f354
private theorem anchorPart_36_0 : chunkAtan 4502 50 = (anchorLo_36_0, anchorLo_36_0+5406) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_36_0, S]
  decide +kernel

private def anchorLo_36_1 : ℤ := 0xae065409d527990d2b2d93d1fcfc0298c605c25f82cf12c62817f6a749f8e73f94e4f56d64da03c07e58554c7a435d32987d38bde2c17d19f946f4a95600d593fae7cf97124d62e532becd3cba6f231319431c7be3ba5be380fc39d7431e3ab53506cc10704ff2fb8dda7c7a4cee35af1212767d860e57c79af3b2858dbee5dbb68b52e09942435eb36f000054eebdcea8162b9c06dc958bf5061832978dc84dd23b5ddae7d95363f5c34e7bbfe4b2dce58145325eaf176885fba703b7db48f5fad2ae1068ca845efdf433e70d2085e0bcaf15c9c85c24b7b5373785096f3ff863a1921ff979e927f356d4f9b9328f24e3688703fec99b418826221f75c47a5b89b923c5749f9298834a1c95da90fda586382394f4fd990fd187b5e4abe32457955b8e11
private theorem anchorPart_36_1 : chunkAtan 4552 50 = (anchorLo_36_1, anchorLo_36_1+5428) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_36_1, S]
  decide +kernel

private def anchorLo_36_2 : ℤ := 0xac24d98fdfbd0713a60b932b03dd48c6a4acb7543edd34eba08b76dbf1e749299bde3d7afb47d661be36bbb13619dfeb26e9e1c1da15b1e34ceac0d61f9adc7bdd81a2192eb5e1bd1441241403228cd9bbcd30fb2ac387f186d0ad313a3f0480f0a2a5f7582cee48a41f8efd89ea9c6b622286f623978df9a68709d8196729dccf2d6ef92c3ea91b236ab54c22f798f1d672e169d58f279db9bd81ecd9588ff858b904e8f71dcba3ade6adcf6c381eafcd25ca20a76e6c3d1f51c39046fed929e28b62c21df8ff96c897659f3ef4517f014e32877a268c0002471a2a2db894cd6da63f4e7232d5af1d79cc198a2dc03a3a02abda95eb2826ba019afc6479489b642c0bf817f9980f59df1659f9616fd875eec21327c2b670cab3d05068a76f6ca0eef2b1
private theorem anchorPart_36_2 : chunkAtan 4602 50 = (anchorLo_36_2, anchorLo_36_2+5406) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_36_2, S]
  decide +kernel

private def anchorLo_36_3 : ℤ := 0xaa4daadc6213d7cd6d5ada3e0601549394d8ddd4b7f16b77b34e41feb0034fc26a6aba12a0fd529675f1ccbeaa5e21976cb7ecf505a094f1e28bb0f1ade002b23fe9ffde7a5d450fc1a4a6b16d911859888a187c0ef0b3dcc4d46a9785fc6b15034332035fde225e7c866b58428f34564e57902e150365e9c79c4472212726c7f0d84fbf23251c8ee9352df37f7b58e769bf6626438b6b7dc61d8bfbde0d2805f78d8f37981ee36ee40d55120e2eda96c32f1cbddfbadbc57ff3a1b30a4ac431ca9b0ba3d61d116e852d1e0aa95f305e6f8a65a19eea664e4864fc7c56666cd8ebcebe1c3f0cb19620928f4e8ca523431e13e75db08f7635a759d1027f6f10815f621b82f3804988522bd0af0ab586427ab8855041dbb52458aef350467e451ddb52bbf6
private theorem anchorPart_36_3 : chunkAtan 4652 50 = (anchorLo_36_3, anchorLo_36_3+5420) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_36_3, S]
  decide +kernel

private theorem anchorChunk_36 : chunkAtan 4502 200 = (acLo_36, acHi_36) := by
  have split0 : chunkAtan 4502 200 =
      ((chunkAtan 4502 50).1+(chunkAtan 4552 150).1, (chunkAtan 4502 50).2+(chunkAtan 4552 150).2) :=
    chunkAtan_add 4502 50 150
  have split1 : chunkAtan 4552 150 =
      ((chunkAtan 4552 50).1+(chunkAtan 4602 100).1, (chunkAtan 4552 50).2+(chunkAtan 4602 100).2) :=
    chunkAtan_add 4552 50 100
  have split2 : chunkAtan 4602 100 =
      ((chunkAtan 4602 50).1+(chunkAtan 4652 50).1, (chunkAtan 4602 50).2+(chunkAtan 4652 50).2) :=
    chunkAtan_add 4602 50 50
  simp only [split0, split1, split2, anchorPart_36_0, anchorPart_36_1, anchorPart_36_2, anchorPart_36_3]
  dsimp only [acLo_36, acHi_36, anchorLo_36_0, anchorLo_36_1, anchorLo_36_2, anchorLo_36_3]
  decide +kernel
private def acLo_37 : ℤ := 0x297919c6abff491d0d6a723ac149d09b3ac180f87584f90a7cf2c04bbd4fde58633ab3bb8a02f11ae350101914ee65c46c87c5e662e2a2799e145a2359739f669515ecbb4c8ee602a152094d385293ec5080c9e69baa67dc89554e96c61698185e8345ecf6e0e5335950334154a72fe006d29de02ac200a67009fd5b0874ada5cb1d36067420616cc8bf39bee7629e5e037d37f9a892338e1da178b3b0eb6806aa6d71e7ac5290998966a3d6b71f2c57fe5278e7c8ed239db42821b5f44ca16df558b613df7f01aa0553d3ca774f9e149b503064e3bfb635e9312fbe40f8761779335a94e526d4b78378f454fe5cad99fadbfd6b9ca1fa4b54c526958fe215a868c871cdf21fd37dcd8cccfe7052b8ab0bbc531944d06a85956320f65afe294561f8cae34
private def acHi_37 : ℤ := acLo_37 + 21658
private def anchorLo_37_0 : ℤ := 0xa880744871b991782cd841de477d7dfcb6f5aa4ba48341e75cd04a9bd881d7efa35722d8f4a2913dc5849ef5cd45ebb0c46c4ecddede54a5557f1794a14feaaa58a218a102db754f619fae65bef69cf67fe5cb4223d204558632fa0e07cdc331ed22b6b62acad76fbfa375564a5b44cb9d14386549ace4b3fbfe5bae3e8b71a39e5b4157a17b5685c4b11079752a5fc4fbab3b63416f29771125d4b84f9fc44baaf9c0e8fb95e63ff1f01af0c9fd04b11f475242cc11aee37d2b13159eb3f26e92738eb489c637230c60eaca1efd40f0713c506e9f7950a9f44976c97f52af0c68670c842317fc406a271d17be16b16a9a3f30f09a5d422c423167d50b19adfd9d45eb7983f0857ee97eb6edd67ee5a95989b2bab1f46aac33c63100ebaf3cc4526ca420
private theorem anchorPart_37_0 : chunkAtan 4702 50 = (anchorLo_37_0, anchorLo_37_0+5399) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_37_0, S]
  decide +kernel

private def anchorLo_37_1 : ℤ := 0xa6bce5addc864836f0b2c46274369d325aa7921ee7096997a4d81d53eddf5f22cce6f702dac20fa521e9ea4920581afd62343c576c75e925e7ebb8a3848e3e5f7e8e933985dc7ca7a1ea64074581de0d76cb3c3d0bbda4309a4bef81d96b84745a6459b9f48013a8df9a7ad3490fb982845057ada93415f86c8841184ea35ebf2efd02290151d801c5ddb86b433f9d436a75d9106f6cba59063331df40af1271e26bca356cbe4ba83ac8008ce65fcc3715c63996df691ff8c2f3325578c39a5933d3663b56418ca9f1bd407399f0a40980e2f524199364e5efda7ca477f3f43c299ecf9357882436dbb5aba61eca6250cf47b4c06c54dba372e48efa6d92577413b2c237a7f729fba407b9990906ba455650597e0eeef69974257308fdd13db0b755ec8b
private theorem anchorPart_37_1 : chunkAtan 4752 50 = (anchorLo_37_1, anchorLo_37_1+5406) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_37_1, S]
  decide +kernel

private def anchorLo_37_2 : ℤ := 0xa502b238b556bd132ecc5c8b9056280053fa31eafd99440487ba42249b8570ec02e6b1ed41d1ecce12c4bd5dccbdb1c0bdfc51a50563353fe89e23edc7ec90f18bbe71d275e319e758603316e9464ddd87454063f7e91dce146e40956dd7823a8a46326c02f4fd6893d420556654888cee8ad335fba615a11962245ec8f5bcbc98952370bd628f7c684e168bce6a67a6e2c9088f0c22f2c5008ba8f8ddd880072891f845a446da20ad59fdaeddd86b66c7e03ee654d4e7c8764ff24dde62cdecd4b2c1b243fa37af960149d20a54954ee395860508d07adca22b0d85295b61e0c6a90cab6a1ced5202593fc49a733f4be5c4f129123d708dc3e93eb02752d3c34991743be324698235aaf61ecc3b52fbd5c15238d901f4a89b62dc2a94fe9d54d4997adb
private theorem anchorPart_37_2 : chunkAtan 4802 50 = (anchorLo_37_2, anchorLo_37_2+5430) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_37_2, S]
  decide +kernel

private def anchorLo_37_3 : ℤ := 0xa351903bbc5dfb0e8a4fc0dfc892c6844680a131cf29a12445c95aa773173d87c0866fef8ef883fd3acdbaf4948aa3d7e3df819bdd72b48ebb3cae0fa96f3c6dee6fae07ca53544bb9364f4f976a75e38a165686932db7746067bf471258b7a516671bf34bce6ab461f1239650b377255d3a7ab9bd98fa197eb7148b31264d3d4be5f975e1d658c89916bc7def558130eee96297cc24624cc232dbaaa08f29a5f0df9b16b88dfd8fbc58243ee3bd8930e839c3bc8e8283368c13e3a64eefbc2aba91aa9bd3ee1f23c11dc797b1b76700df4e3ab67a1e32f20cc3faf0eee55c4e3a86c08b6db03daeef593ccd6e7686985e73ffdfb1301657d35333d95e22815191fcfaf212f11ee0159b6941596a97c63629d322b321526b12e38f3131637c8c4130a2ae
private theorem anchorPart_37_3 : chunkAtan 4852 50 = (anchorLo_37_3, anchorLo_37_3+5423) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_37_3, S]
  decide +kernel

private theorem anchorChunk_37 : chunkAtan 4702 200 = (acLo_37, acHi_37) := by
  have split0 : chunkAtan 4702 200 =
      ((chunkAtan 4702 50).1+(chunkAtan 4752 150).1, (chunkAtan 4702 50).2+(chunkAtan 4752 150).2) :=
    chunkAtan_add 4702 50 150
  have split1 : chunkAtan 4752 150 =
      ((chunkAtan 4752 50).1+(chunkAtan 4802 100).1, (chunkAtan 4752 50).2+(chunkAtan 4802 100).2) :=
    chunkAtan_add 4752 50 100
  have split2 : chunkAtan 4802 100 =
      ((chunkAtan 4802 50).1+(chunkAtan 4852 50).1, (chunkAtan 4802 50).2+(chunkAtan 4852 50).2) :=
    chunkAtan_add 4802 50 50
  simp only [split0, split1, split2, anchorPart_37_0, anchorPart_37_1, anchorPart_37_2, anchorPart_37_3]
  dsimp only [acLo_37, acHi_37, anchorLo_37_0, anchorLo_37_1, anchorLo_37_2, anchorLo_37_3]
  decide +kernel
private def acLo_38 : ℤ := 0x27d06db1f90d824186fbbb6cf89581b8f2795856560b8e3f18d5069c71409f3f8fc6dc6eae1bcf4a1a048d9d5c54f7e80a9b8fe245c406f37c9509bfb77e88594bce3a9f0ea4cf8ff78a7fc5c469c45a338d09bfef41b51e71789c716405fecd12480ab6d90e80be21b2c07f670bbe29c5a40edaafb0c72cc3ff02a9186f9dbefa5fa64e844772fcfef88c08a126b2f7f1aac6851bd9a41d23cfbda314da5e3e7915a1530b309beb467ebcd27e373beaf84b2ece13ee3b36486c83591ec89f4bebac703679e19ec9c76c30bca60c15cf77470fc106736f2e7c2771871a5fd16a97c8593b1ee9d9b226186d84d2f856990e7834c3930092d41bed423e83802f3f184425fa2aa4bcd7b32b7d74e9000038b9480c5b7bbde48496191c264952689574988dbea
private def acHi_38 : ℤ := acLo_38 + 21649
private def anchorLo_38_0 : ℤ := 0xa1a939076f13c825d07d70cf338cc791e1d8e209968fd83d709b08ddaf1353d0d325d85a299252ca8872225b4891ba83c329b5eb913fcb257b4adfa4662a1d7292590715aa9d284795d4b7632e6173555cfe564d7e8d6033647cac1f356c126731316c86acbf948ec3ea65949016b98b53136ad9ee17e0023f57292b2ee26b96e7c8d7c1175eaaec5b6713635ef026844375cf65e43cfd7827fbb8d64cf76fa521fbf0804f20e2552862c5e516ee5050fa9dc3fd60e89bf1aac2c8f8b82f1463a24e18400d0d16696d3df2847928b96de895cd1ec087eb12d11d7a799855fc102f3a971ce9db936106a4fb240456021a1ceb375061e3b07366cca2013dcdb9a1f37e0ca723d9ef67fb846ab80b19b678a21e170a8c11b7275feb96b41c4132e67c8f2a5c
private theorem anchorPart_38_0 : chunkAtan 4902 50 = (anchorLo_38_0, anchorLo_38_0+5424) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_38_0, S]
  decide +kernel

private def anchorLo_38_1 : ℤ := 0xa00968c38ff2e51a010e49d07c60fd6005f2e93ba7dd40e388c49c80312004cdc12c3362dbb9b457b42a7210231ec2eda49a87c6acdbda181917dacc105fea540a566947155c7046ef19c90ad4571879a801fc7bf0db42c19f64179c566b413c4b482fefb9369c9a35be486bec0c6d15be7989b22e7060e138ede7564197f144c5c517284b92c733a6f0f42bc549da9246f61da7456bb9622b1e858d5c23ca5af44ed029020c5e6a7fcf12f13d98a9294f64d09ea9ed046fc19f79b6cddbe1bb891d3116f9dcd745b0f1c2ef7ac780dceb4222e3e7ccbece99f18af70567281f0053c0b5177d8efff04f025ab524ee9aa8ff4713c7dff3e232f922d917025af9cac656b36e80723c231855abe943038967f2e9c540b7c58d2022d3e60ac2cc2ec754fc96
private theorem anchorPart_38_1 : chunkAtan 4952 50 = (anchorLo_38_1, anchorLo_38_1+5404) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_38_1, S]
  decide +kernel

private def anchorLo_38_2 : ℤ := 0x9e71de4afa07f6fdd60a53d77652e7859dd1f053084f18098a0399237495b28cfdb55c73d3ea03d70b57e93b4b3b29712131516a9215ea6802477972c388aebc70e1bc2f63f7af85a810cabd654a2f9d10e9fdb122830285931bb6ed78b35e4674fd9ef2ad9b4786b97b15f029399b2bd0debad7d04a08c0baeefe0521d8ba9fa2c4a91dae7d3d72876875bfa2bedee416cfe514803d2b005d4c52199de956b85be01246c7dac6910f8ba131f029e5aa542c9235af9e1d8a24f78faa999d7cd1dfa6c7e236a6fcce212fdd45952a5a2dabc0ef10a368908c9e8b8760be7a580a687ea515ac1acddc1cfd5621609870d2740e6f7082919576d34e13fc89c0f48c237151687017a12cc77116fcf25a7aaf9307c824350d148c0054d8536e3cd1be80f3ac1f
private theorem anchorPart_38_2 : chunkAtan 5002 50 = (anchorLo_38_2, anchorLo_38_2+5414) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_38_2, S]
  decide +kernel

private def anchorLo_38_3 : ℤ := 0x9ce25b0997c97fdac825a85863176f17a1f7c9cd19fcb2c709ed2b45bf40e8cd6a665eba0886e9a858545c2f0e63d79e20c36f078c0edf9232a668183dd5cf11af527d64c65bb0eb4ba8b130de998a3722e64b84622fac6c808d4c6d3bd53ae7330970047d56933268084405cb5f20cf77d53e470e3a29280cbc1c0af4a6c47455a7cce13308803d65c8433b4b724f847970963013b45ff78c9549b406a1532f1f2f42409a01b763b02e531f9ec2df8ae683c60f846ff578f56e6337cce181cdafb4f22e6089021f37637910d7a6c87ef4d81cfd1b79b879b8dc8ba049c59a6fe47896ca4129aae54d9584ad15720809ad8a5e6483b3f37551c04b115971eac9a28caadfa7d9caaa4ca9ffeda948ced9f767fcc3ba07b708e12e7f76ffe5b88384b108d9
private theorem anchorPart_38_3 : chunkAtan 5052 50 = (anchorLo_38_3, anchorLo_38_3+5407) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_38_3, S]
  decide +kernel

private theorem anchorChunk_38 : chunkAtan 4902 200 = (acLo_38, acHi_38) := by
  have split0 : chunkAtan 4902 200 =
      ((chunkAtan 4902 50).1+(chunkAtan 4952 150).1, (chunkAtan 4902 50).2+(chunkAtan 4952 150).2) :=
    chunkAtan_add 4902 50 150
  have split1 : chunkAtan 4952 150 =
      ((chunkAtan 4952 50).1+(chunkAtan 5002 100).1, (chunkAtan 4952 50).2+(chunkAtan 5002 100).2) :=
    chunkAtan_add 4952 50 100
  have split2 : chunkAtan 5002 100 =
      ((chunkAtan 5002 50).1+(chunkAtan 5052 50).1, (chunkAtan 5002 50).2+(chunkAtan 5052 50).2) :=
    chunkAtan_add 5002 50 50
  simp only [split0, split1, split2, anchorPart_38_0, anchorPart_38_1, anchorPart_38_2, anchorPart_38_3]
  dsimp only [acLo_38, acHi_38, anchorLo_38_0, anchorLo_38_1, anchorLo_38_2, anchorLo_38_3]
  decide +kernel
private def acLo_39 : ℤ := 0x26486d3230f310a86ab3b578d558aa8ef9820001f174915087dc7d6ff7a4e8fbaedab14ca2814a051afce4eea9a457821997b48d14b384d9e997ce79132ad1b96b2bd09d800810109fcc47bd2e6026eee8d48b72c16c64a3d7c5c75d8e9831395df74b9b4baf9c417988b2a193a0ab8cbd6c1c72039d5d673cd0b3e8667c2cd2c307d2907a2e8d3eb32fe80b60945f8b6ce53cdcf11252a3b76ee2b221970e43a24347f8f2b842b2df7e0ed5b2c40ed583e4d63b2b1ea872a1fbf6960a2dd5f9f83f02d3d72f717b3ebdd9972533d3bfd161be694fa76ab6e394c12a0080da29ceb6194a0c126efeedcf49e6a0adfedb3b3a29c3a72ae1c7e574a3faa8f0de08f9a30e1c64b076050cd83ee6fe2e2fa136068c145d3c9c1d8288e23f59ce70548d33135ce
private def acHi_39 : ℤ := acLo_39 + 21652
private def anchorLo_39_0 : ℤ := 0x9b5aa2dc57daec17c0478ae885ea02ccb8ff9aa66aa01fcfa298776316f66b93aed401c95492613fc0e022d9013464b333da2d0dbd987e8762eda8334ec0b8ae6163f961842efe9b189a627868f3c83719fdaa050ca40bd0d7956936de153e60557adaf129e0749bff4e0e768b3b96cd181323e828b7356e410c19d1a72122590ce2c0a622ecc3236cc9b74ed3f5a9b3449028311c50323ace1f2f1f9ddc4237021d014f07a687988f56c485aeaf700093932d253076093736b5a1375879a7cfbe1be3af436fe2252735f74277c931b9257a07211420e658d53a986a18ef3e74c8e1d3cff055b2b72620fc9844b1f8a9c4ebeb66bbf20c863807a8ea5e66edf296a8c47bdbbaeb3e908e69f216197f8162e877e3cc11032b4639120198190d37eb3a1e7b
private theorem anchorPart_39_0 : chunkAtan 5102 50 = (anchorLo_39_0, anchorLo_39_0+5405) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_39_0, S]
  decide +kernel

private def anchorLo_39_1 : ℤ := 0x99da7bf2fd3ff768ea4674a719a5e7e0ee43a1c57ee2f0ca7d91cc14447c0c07e6d56e4f5bfca5bea9172941ac10fec3167df7f4c5ef680e0657d6b5876e88970b8626885cc316f927fb61b0935adee814714427940a68510932551036b84e3b1b182078726c2067349aefaad3198e475093f373ba990510f2d4609d2d9ec5f543aa630874eaa8500a74610d922fda97e832afff056927efbf1ad78eb4917d87d2a6357841d033e75d0e94bb334441de83eb8f10dd528d2729311d577c4991b66b7deba138ba008b7d5d59d2bb0ca23ece55904bf3696fb00d11f395095cd54d0f7f3f3e5286e691c31900baf8cf1ca7b1845cb5ebae19221cdd8fef0b2bf0cfeafc9a7cc71d02954eb5ad8ce34593e2a8cf563a45c37a0fad8cafe3f0917988644d093e
private theorem anchorPart_39_1 : chunkAtan 5152 50 = (anchorLo_39_1, anchorLo_39_1+5423) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_39_1, S]
  decide +kernel

private def anchorLo_39_2 : ℤ := 0x9861aeb3ab2941ef86b148c1e53a0ffefbd479a7d595ed0a1db786a5eee41b16b046941d11ea31b7a270a69c579af693b6d03f38eb9a7f42ba2bb55b7f57876e9195f48b136842f31f0f4c0aa2c2fd920735b2298cfe733d2cf83398fdf81ef041357cbc42811dd7e1d4dcf8dd51f1b4cfd07b3838bbea3d99433cf6e10ecba1d0d6348ca9060b9a8d8e4bb0d25571108268ae77720af8d432d4d513ad5684a5e199f9ecb01f001e881d1c574a44320e22200ae12ffdf6d5a0d85628bd67c9789884c62900ff517d68274eb74267588e42b53bd3cd1d72d6723e9267fc851891fadfe123fc4cebaf0c05d61d919b9d20442b4a40b502df7dd76fc2cd26b7a2422a655c13fe902812675b38c4677a29c90ae267e1784a7b018b61edbb47437c799f552322
private theorem anchorPart_39_2 : chunkAtan 5202 50 = (anchorLo_39_2, anchorLo_39_2+5412) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_39_2, S]
  decide +kernel

private def anchorLo_39_3 : ℤ := 0x96f005a00eece51679fc0f3bd0c0ae42f5084a0b583017643fe60ce22ff7fd08a7bb1094659b679ba3665c3395651e179852e495dc15e7c6760bb34cdd2652e2b43cf5630c26a8829d1f6b9f46f0ca3d57a416d5e91962de6e9c83f8d6bd680a2dac418edc2c113c82cd4efefe63a2029e4a348c1dc9b1b6ffe78720b1f4193c0f19d0cc620b5cdd2e321ca8d0cb035b1f2847277d60d73cb6df4f6019ac9fd56dd74edb31ee6f8f835e77c30009096b04ae9c9b7423f9f61f0054a910b25ca0c1d197c3f5cde385df22f9a5de000f76df97135425cee28ee4c0f438e93c76491820a06e81fd6af6e7b4caf93bc33b41f90709dd160b17582af54403fec35f8aee2626b9a99f4a6a86e49e2c8209bce649ce8b4649aac99ba9667454ccf9020ee454eaf3
private theorem anchorPart_39_3 : chunkAtan 5252 50 = (anchorLo_39_3, anchorLo_39_3+5412) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_39_3, S]
  decide +kernel

private theorem anchorChunk_39 : chunkAtan 5102 200 = (acLo_39, acHi_39) := by
  have split0 : chunkAtan 5102 200 =
      ((chunkAtan 5102 50).1+(chunkAtan 5152 150).1, (chunkAtan 5102 50).2+(chunkAtan 5152 150).2) :=
    chunkAtan_add 5102 50 150
  have split1 : chunkAtan 5152 150 =
      ((chunkAtan 5152 50).1+(chunkAtan 5202 100).1, (chunkAtan 5152 50).2+(chunkAtan 5202 100).2) :=
    chunkAtan_add 5152 50 100
  have split2 : chunkAtan 5202 100 =
      ((chunkAtan 5202 50).1+(chunkAtan 5252 50).1, (chunkAtan 5202 50).2+(chunkAtan 5252 50).2) :=
    chunkAtan_add 5202 50 50
  simp only [split0, split1, split2, anchorPart_39_0, anchorPart_39_1, anchorPart_39_2, anchorPart_39_3]
  dsimp only [acLo_39, acHi_39, anchorLo_39_0, anchorLo_39_1, anchorLo_39_2, anchorLo_39_3]
  decide +kernel
private def acLo_40 : ℤ := 0x24af22b2bcca70a38815b2cc441e0da806cd98bc6016bbe5fdf3ed5568eb38a1499a4fc0bcc7ba8ac2e02f1ee644f7b46c765046b3bc950804a326c90b6eb94487f513d4c4f136cf54339a8ec1c4cf1a1344fc3af75017228abc9e30622aaac9a0df18c51a6d9ba549d02b27eefba7442a40f6a25dd13f86924b4af9912a2004971166e1e179f4fb7c660dbeab45137562731c9c52852a4e4c816ffab9d492465888c61652011b187f8d7e0a2cda8c4ca0c576a09c0448709c22821fea7cc690162abc861c07f7a7112d45bbe3f890d6630c656c02ce781834de83895a531e0ec550fa8c084a5926dc05e7bec9be4a21a98e08648680ca860faee8c518ed398995214770b42bc40adc34e920b3f7e6cf96ff30d70ff7a7787a8b95405761ca99db1ff4210
private def acHi_40 : ℤ := acLo_40 + 21540
private def anchorLo_40_0 : ℤ := 0x95854d3c0cf398704277cfdfe4f3d8b45e0b02a8c53c2ef424ef658436df8a078a747d2712509df6a0a881556e01c28c1514a51a367f32108751f877225bca6d4b7eeae13e31b5ff622080c8621224095c8c65b7d4b89c17e8e4c58c2081175bba3d650a6921d5c8d34da588b9bdfed7e4e7b471e17d160b25cd26d4eb633c454af2be4aa77678421d07ed1d7ea51cbafe33815eba2137e4fef3f3c242de2018e59c35a8f3d0d3b3de9cd6f1134454b0a614ea1931cdf91a3dde00a03202b9c847b175a6491836ff3f8b2a59b7c47193eb60f84376fec3b5e6eb0e9f06cf3a7f96fb906d43eae645ce347de031a5f5e294699067a50edeefa9f7c8df006a20d2d0eba6d388f5c1b44b9f7e8862c5b810c8ce6615c646b979bf4e922c7b6d0c6cee500529
private theorem anchorPart_40_0 : chunkAtan 5302 50 = (anchorLo_40_0, anchorLo_40_0+5407) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_40_0, S]
  decide +kernel

private def anchorLo_40_1 : ℤ := 0x942153f5d7695c8427ce8c60493c1ccb924eca11b37bb224a3fe31e02202f6f567d344884b18f658f21cd7a2a3ef1fce1e6ecba2b2d436a8620f60f44fae83b9e145268bd662dee9fed027172741fdf2746444c0ae9e7438644737578e75b51b9e5fb07f7bd241dd7fa3a369816ebca7fa4b713ee4ff36e7d282afce60047b513541c44cea71b19d6bb9fe73337110b29f388b2bb10d0a8125c6728f6a62966c626802a770d8d01b71145c438f4cc2f6ef97511dd02b19bf40ae4bc666f4a0169b8b6b1d5c949ffd866430ed9ef2a8dff1bc3fa0e8807d44ce28dfada931274ab1e6b52517368f01a58eeb9e4758beea176bcb4dd44aa1033bb3ec708d1961748e9f210147c72ea3dfd111b4735bd559c66dac1c1b493db661ad3ecd92f711628edab645
private theorem anchorPart_40_1 : chunkAtan 5352 50 = (anchorLo_40_1, anchorLo_40_1+5413) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_40_1, S]
  decide +kernel

private def anchorLo_40_2 : ℤ := 0x92c3ea0f575c09303983b03edbec8d239ae488ae290c4da9f79378d8938d97fb591ee97eed8b20b1157b453a8ac1b259891339c6e1808a93992dbf919ad67b7c514177918e6511e7eb10cbdc0125f109adccd603a5c9dd42301ffb3ee999e6390b749ce2f75432f5f473615196d7fca12bd44412fd9eda403c0e19d0c13316ac5164aa3213ac3eb6300677776c000239d96eb94baf5ce702d92b4d39ecb7619ff17caf506424bc968a30a969bfc98282de58b4c3237475aade600f08f627a03f58aae50f4ea22f1a5e1b8cab33b315e51a823539af429748a4b2b44edad76aa8a808129fcbf9be16589c52d7a0854afebdbf87141a2c6ef93d7bd3546b2bf8a7db0660c871b64622413ac63838fb867646acae65cb1947a4419914db0bef934bde9a9e86
private theorem anchorPart_40_2 : chunkAtan 5402 50 = (anchorLo_40_2, anchorLo_40_2+5410) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_40_2, S]
  decide +kernel

private def anchorLo_40_3 : ℤ := 0x8e879fea90ee0c13dd91204537c457dce19b365d5fa78f9d1ebdc519a243711c4e3e50dd8186f3ab85c253bbc79ce6930ace59e770f55d33c7a35393aa0acaa5014bb44dac19c623f738353091d2de9bb59243334be084962e7deae38a19f9e9a9dfd9e4ca916fb8559e083b1db5bc219908006218f8d135f056bf25060732069f7d4154720ae7220d9878e2963b07aeb05703ef0dc77b7bca314c2003510c404f0b79c4574351221ef604046b4e2a9f98527a0f9ad6fe85653bc68f18ad6ee326c4028ecc307459eec973cbb51edd0d3926e9a21e25a93ff42195fa1a5a14796425508e5d8a5f0ff3febf968260a24f2f4ba37ed486b974d7c703ad96241daa17834e6e00490a3356a33b96306159189a0a4cd952d138b346246e305bc8f8825639e81c
private theorem anchorPart_40_3 : chunkAtan 5452 49 = (anchorLo_40_3, anchorLo_40_3+5310) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, anchorLo_40_3, S]
  decide +kernel

private theorem anchorChunk_40 : chunkAtan 5302 199 = (acLo_40, acHi_40) := by
  have split0 : chunkAtan 5302 199 =
      ((chunkAtan 5302 50).1+(chunkAtan 5352 149).1, (chunkAtan 5302 50).2+(chunkAtan 5352 149).2) :=
    chunkAtan_add 5302 50 149
  have split1 : chunkAtan 5352 149 =
      ((chunkAtan 5352 50).1+(chunkAtan 5402 99).1, (chunkAtan 5352 50).2+(chunkAtan 5402 99).2) :=
    chunkAtan_add 5352 50 99
  have split2 : chunkAtan 5402 99 =
      ((chunkAtan 5402 50).1+(chunkAtan 5452 49).1, (chunkAtan 5402 50).2+(chunkAtan 5452 49).2) :=
    chunkAtan_add 5402 50 49
  simp only [split0, split1, split2, anchorPart_40_0, anchorPart_40_1, anchorPart_40_2, anchorPart_40_3]
  dsimp only [acLo_40, acHi_40, anchorLo_40_0, anchorLo_40_1, anchorLo_40_2, anchorLo_40_3]
  decide +kernel

private def angLo : ℕ := 0x22aa4d23e34475cfd1ca799d30ec8ecb63897f596bbdc6884a63cb4bf6d954e52036b53a06e12e667e58e049300782296ace16ce63e08dd93b4cc70113feb7171014d9d80283ee5154252d53a535f216dab5ceec7b3841fb091c112da679eed362d86f80be736c8341c4c79d4934d694b56b597cf3841c0aa9b60c259157aab6cc74195b084862edd4afd532da1fd8da147f049c2de6c2c76990a0f9a0952f63f14b8d5ce4fa98dd4aa6886a93ac52e96dfc9941156c733e049ea9b696c4008c750462f254335caae7f45a4af821334bbecee913e2514ef55e9b890961e5a9aea0b7667c895bcb2c1b40251663ea7df06ad5f7db1dcc810d15d4ad99f3b4e4899ac9041c04a4bed8906f48ea257600687616e3ea9fea85d4876136be661401fde0fbf174a31
private def angHi : ℕ := angLo + 672783

private theorem angleSum_M_bounds :
    (angLo : ℝ) ≤ (S : ℝ) * angleSum 5500 ∧ (S : ℝ) * angleSum 5500 ≤ (angHi : ℝ) := by
  let g : ℕ → ℝ := fun k => (S : ℝ) * Real.arctan (1 / (k : ℝ))
  have hIcc : (S : ℝ) * angleSum 5500 = g 1 + ∑ i ∈ range 5499, g (2 + i) := by
    unfold angleSum
    rw [mul_sum]
    have hins : Icc 1 5500 = insert 1 (Icc 2 5500) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Icc 2 5500 := by simp
    have h2 : ∑ x ∈ Icc 2 5500, g x = ∑ i ∈ range 5499, g (2 + i) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show 5500 + 1 - 2 = 5499 by decide]
    rw [hins, sum_insert hnot, h2]
  have hsplit : ∑ i ∈ range 5499, g (2 + i) =
      (∑ i ∈ range 15, g (2 + i)) +
      (∑ i ∈ range 35, g (17 + i)) +
      (∑ i ∈ range 50, g (52 + i)) +
      (∑ i ∈ range 50, g (102 + i)) +
      (∑ i ∈ range 50, g (152 + i)) +
      (∑ i ∈ range 50, g (202 + i)) +
      (∑ i ∈ range 50, g (252 + i)) +
      (∑ i ∈ range 50, g (302 + i)) +
      (∑ i ∈ range 50, g (352 + i)) +
      (∑ i ∈ range 50, g (402 + i)) +
      (∑ i ∈ range 50, g (452 + i)) +
      (∑ i ∈ range 100, g (502 + i)) +
      (∑ i ∈ range 100, g (602 + i)) +
      (∑ i ∈ range 100, g (702 + i)) +
      (∑ i ∈ range 100, g (802 + i)) +
      (∑ i ∈ range 100, g (902 + i)) +
      (∑ i ∈ range 100, g (1002 + i)) +
      (∑ i ∈ range 100, g (1102 + i)) +
      (∑ i ∈ range 100, g (1202 + i)) +
      (∑ i ∈ range 100, g (1302 + i)) +
      (∑ i ∈ range 100, g (1402 + i)) +
      (∑ i ∈ range 200, g (1502 + i)) +
      (∑ i ∈ range 200, g (1702 + i)) +
      (∑ i ∈ range 200, g (1902 + i)) +
      (∑ i ∈ range 200, g (2102 + i)) +
      (∑ i ∈ range 200, g (2302 + i)) +
      (∑ i ∈ range 200, g (2502 + i)) +
      (∑ i ∈ range 200, g (2702 + i)) +
      (∑ i ∈ range 200, g (2902 + i)) +
      (∑ i ∈ range 200, g (3102 + i)) +
      (∑ i ∈ range 200, g (3302 + i)) +
      (∑ i ∈ range 200, g (3502 + i)) +
      (∑ i ∈ range 200, g (3702 + i)) +
      (∑ i ∈ range 200, g (3902 + i)) +
      (∑ i ∈ range 200, g (4102 + i)) +
      (∑ i ∈ range 200, g (4302 + i)) +
      (∑ i ∈ range 200, g (4502 + i)) +
      (∑ i ∈ range 200, g (4702 + i)) +
      (∑ i ∈ range 200, g (4902 + i)) +
      (∑ i ∈ range 200, g (5102 + i)) +
      (∑ i ∈ range 199, g (5302 + i)) := by
    have s0 := sum_range_add (fun i => g (2 + i)) 15 5484
    have s1 := sum_range_add (fun i => g (17 + i)) 35 5449
    have s2 := sum_range_add (fun i => g (52 + i)) 50 5399
    have s3 := sum_range_add (fun i => g (102 + i)) 50 5349
    have s4 := sum_range_add (fun i => g (152 + i)) 50 5299
    have s5 := sum_range_add (fun i => g (202 + i)) 50 5249
    have s6 := sum_range_add (fun i => g (252 + i)) 50 5199
    have s7 := sum_range_add (fun i => g (302 + i)) 50 5149
    have s8 := sum_range_add (fun i => g (352 + i)) 50 5099
    have s9 := sum_range_add (fun i => g (402 + i)) 50 5049
    have s10 := sum_range_add (fun i => g (452 + i)) 50 4999
    have s11 := sum_range_add (fun i => g (502 + i)) 100 4899
    have s12 := sum_range_add (fun i => g (602 + i)) 100 4799
    have s13 := sum_range_add (fun i => g (702 + i)) 100 4699
    have s14 := sum_range_add (fun i => g (802 + i)) 100 4599
    have s15 := sum_range_add (fun i => g (902 + i)) 100 4499
    have s16 := sum_range_add (fun i => g (1002 + i)) 100 4399
    have s17 := sum_range_add (fun i => g (1102 + i)) 100 4299
    have s18 := sum_range_add (fun i => g (1202 + i)) 100 4199
    have s19 := sum_range_add (fun i => g (1302 + i)) 100 4099
    have s20 := sum_range_add (fun i => g (1402 + i)) 100 3999
    have s21 := sum_range_add (fun i => g (1502 + i)) 200 3799
    have s22 := sum_range_add (fun i => g (1702 + i)) 200 3599
    have s23 := sum_range_add (fun i => g (1902 + i)) 200 3399
    have s24 := sum_range_add (fun i => g (2102 + i)) 200 3199
    have s25 := sum_range_add (fun i => g (2302 + i)) 200 2999
    have s26 := sum_range_add (fun i => g (2502 + i)) 200 2799
    have s27 := sum_range_add (fun i => g (2702 + i)) 200 2599
    have s28 := sum_range_add (fun i => g (2902 + i)) 200 2399
    have s29 := sum_range_add (fun i => g (3102 + i)) 200 2199
    have s30 := sum_range_add (fun i => g (3302 + i)) 200 1999
    have s31 := sum_range_add (fun i => g (3502 + i)) 200 1799
    have s32 := sum_range_add (fun i => g (3702 + i)) 200 1599
    have s33 := sum_range_add (fun i => g (3902 + i)) 200 1399
    have s34 := sum_range_add (fun i => g (4102 + i)) 200 1199
    have s35 := sum_range_add (fun i => g (4302 + i)) 200 999
    have s36 := sum_range_add (fun i => g (4502 + i)) 200 799
    have s37 := sum_range_add (fun i => g (4702 + i)) 200 599
    have s38 := sum_range_add (fun i => g (4902 + i)) 200 399
    have s39 := sum_range_add (fun i => g (5102 + i)) 200 199
    simp only [show ∀ a b i : ℕ, a + (b + i) = (a + b) + i by intros; omega] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37 s38 s39
    linarith
  have c0 := chunkAtan_spec 2 15 (by decide); rw [anchorChunk_0] at c0; dsimp only at c0
  have c1 := chunkAtan_spec 17 35 (by decide); rw [anchorChunk_1] at c1; dsimp only at c1
  have c2 := chunkAtan_spec 52 50 (by decide); rw [anchorChunk_2] at c2; dsimp only at c2
  have c3 := chunkAtan_spec 102 50 (by decide); rw [anchorChunk_3] at c3; dsimp only at c3
  have c4 := chunkAtan_spec 152 50 (by decide); rw [anchorChunk_4] at c4; dsimp only at c4
  have c5 := chunkAtan_spec 202 50 (by decide); rw [anchorChunk_5] at c5; dsimp only at c5
  have c6 := chunkAtan_spec 252 50 (by decide); rw [anchorChunk_6] at c6; dsimp only at c6
  have c7 := chunkAtan_spec 302 50 (by decide); rw [anchorChunk_7] at c7; dsimp only at c7
  have c8 := chunkAtan_spec 352 50 (by decide); rw [anchorChunk_8] at c8; dsimp only at c8
  have c9 := chunkAtan_spec 402 50 (by decide); rw [anchorChunk_9] at c9; dsimp only at c9
  have c10 := chunkAtan_spec 452 50 (by decide); rw [anchorChunk_10] at c10; dsimp only at c10
  have c11 := chunkAtan_spec 502 100 (by decide); rw [anchorChunk_11] at c11; dsimp only at c11
  have c12 := chunkAtan_spec 602 100 (by decide); rw [anchorChunk_12] at c12; dsimp only at c12
  have c13 := chunkAtan_spec 702 100 (by decide); rw [anchorChunk_13] at c13; dsimp only at c13
  have c14 := chunkAtan_spec 802 100 (by decide); rw [anchorChunk_14] at c14; dsimp only at c14
  have c15 := chunkAtan_spec 902 100 (by decide); rw [anchorChunk_15] at c15; dsimp only at c15
  have c16 := chunkAtan_spec 1002 100 (by decide); rw [anchorChunk_16] at c16; dsimp only at c16
  have c17 := chunkAtan_spec 1102 100 (by decide); rw [anchorChunk_17] at c17; dsimp only at c17
  have c18 := chunkAtan_spec 1202 100 (by decide); rw [anchorChunk_18] at c18; dsimp only at c18
  have c19 := chunkAtan_spec 1302 100 (by decide); rw [anchorChunk_19] at c19; dsimp only at c19
  have c20 := chunkAtan_spec 1402 100 (by decide); rw [anchorChunk_20] at c20; dsimp only at c20
  have c21 := chunkAtan_spec 1502 200 (by decide); rw [anchorChunk_21] at c21; dsimp only at c21
  have c22 := chunkAtan_spec 1702 200 (by decide); rw [anchorChunk_22] at c22; dsimp only at c22
  have c23 := chunkAtan_spec 1902 200 (by decide); rw [anchorChunk_23] at c23; dsimp only at c23
  have c24 := chunkAtan_spec 2102 200 (by decide); rw [anchorChunk_24] at c24; dsimp only at c24
  have c25 := chunkAtan_spec 2302 200 (by decide); rw [anchorChunk_25] at c25; dsimp only at c25
  have c26 := chunkAtan_spec 2502 200 (by decide); rw [anchorChunk_26] at c26; dsimp only at c26
  have c27 := chunkAtan_spec 2702 200 (by decide); rw [anchorChunk_27] at c27; dsimp only at c27
  have c28 := chunkAtan_spec 2902 200 (by decide); rw [anchorChunk_28] at c28; dsimp only at c28
  have c29 := chunkAtan_spec 3102 200 (by decide); rw [anchorChunk_29] at c29; dsimp only at c29
  have c30 := chunkAtan_spec 3302 200 (by decide); rw [anchorChunk_30] at c30; dsimp only at c30
  have c31 := chunkAtan_spec 3502 200 (by decide); rw [anchorChunk_31] at c31; dsimp only at c31
  have c32 := chunkAtan_spec 3702 200 (by decide); rw [anchorChunk_32] at c32; dsimp only at c32
  have c33 := chunkAtan_spec 3902 200 (by decide); rw [anchorChunk_33] at c33; dsimp only at c33
  have c34 := chunkAtan_spec 4102 200 (by decide); rw [anchorChunk_34] at c34; dsimp only at c34
  have c35 := chunkAtan_spec 4302 200 (by decide); rw [anchorChunk_35] at c35; dsimp only at c35
  have c36 := chunkAtan_spec 4502 200 (by decide); rw [anchorChunk_36] at c36; dsimp only at c36
  have c37 := chunkAtan_spec 4702 200 (by decide); rw [anchorChunk_37] at c37; dsimp only at c37
  have c38 := chunkAtan_spec 4902 200 (by decide); rw [anchorChunk_38] at c38; dsimp only at c38
  have c39 := chunkAtan_spec 5102 200 (by decide); rw [anchorChunk_39] at c39; dsimp only at c39
  have c40 := chunkAtan_spec 5302 199 (by decide); rw [anchorChunk_40] at c40; dsimp only at c40
  have hg1 : g 1 = (S : ℝ) * Real.pi / 4 := by
    dsimp only [g]; norm_num [Real.arctan_one]; ring
  obtain ⟨hplo, hphi⟩ := pi_bounds
  have hloZ : 4 * (angLo : ℤ) ≤ (piLo : ℤ) + 4 * (acLo_0 + acLo_1 + acLo_2 + acLo_3 + acLo_4 + acLo_5 + acLo_6 + acLo_7 + acLo_8 + acLo_9 + acLo_10 + acLo_11 + acLo_12 + acLo_13 + acLo_14 + acLo_15 + acLo_16 + acLo_17 + acLo_18 + acLo_19 + acLo_20 + acLo_21 + acLo_22 + acLo_23 + acLo_24 + acLo_25 + acLo_26 + acLo_27 + acLo_28 + acLo_29 + acLo_30 + acLo_31 + acLo_32 + acLo_33 + acLo_34 + acLo_35 + acLo_36 + acLo_37 + acLo_38 + acLo_39 + acLo_40) := by
    dsimp only [angLo, piLo, acLo_0, acLo_1, acLo_2, acLo_3, acLo_4, acLo_5, acLo_6, acLo_7, acLo_8, acLo_9, acLo_10, acLo_11, acLo_12, acLo_13, acLo_14, acLo_15, acLo_16, acLo_17, acLo_18, acLo_19, acLo_20, acLo_21, acLo_22, acLo_23, acLo_24, acLo_25, acLo_26, acLo_27, acLo_28, acLo_29, acLo_30, acLo_31, acLo_32, acLo_33, acLo_34, acLo_35, acLo_36, acLo_37, acLo_38, acLo_39, acLo_40]; decide +kernel
  have hhiZ : (piHi : ℤ) + 4 * (acHi_0 + acHi_1 + acHi_2 + acHi_3 + acHi_4 + acHi_5 + acHi_6 + acHi_7 + acHi_8 + acHi_9 + acHi_10 + acHi_11 + acHi_12 + acHi_13 + acHi_14 + acHi_15 + acHi_16 + acHi_17 + acHi_18 + acHi_19 + acHi_20 + acHi_21 + acHi_22 + acHi_23 + acHi_24 + acHi_25 + acHi_26 + acHi_27 + acHi_28 + acHi_29 + acHi_30 + acHi_31 + acHi_32 + acHi_33 + acHi_34 + acHi_35 + acHi_36 + acHi_37 + acHi_38 + acHi_39 + acHi_40) ≤ 4 * (angHi : ℤ) := by
    dsimp only [angHi, piHi, acHi_0, acHi_1, acHi_2, acHi_3, acHi_4, acHi_5, acHi_6, acHi_7, acHi_8, acHi_9, acHi_10, acHi_11, acHi_12, acHi_13, acHi_14, acHi_15, acHi_16, acHi_17, acHi_18, acHi_19, acHi_20, acHi_21, acHi_22, acHi_23, acHi_24, acHi_25, acHi_26, acHi_27, acHi_28, acHi_29, acHi_30, acHi_31, acHi_32, acHi_33, acHi_34, acHi_35, acHi_36, acHi_37, acHi_38, acHi_39, acHi_40]; decide +kernel
  have hloR : 4 * (angLo : ℝ) ≤ (piLo : ℝ) + 4 * ((acLo_0 : ℝ) + (acLo_1 : ℝ) + (acLo_2 : ℝ) + (acLo_3 : ℝ) + (acLo_4 : ℝ) + (acLo_5 : ℝ) + (acLo_6 : ℝ) + (acLo_7 : ℝ) + (acLo_8 : ℝ) + (acLo_9 : ℝ) + (acLo_10 : ℝ) + (acLo_11 : ℝ) + (acLo_12 : ℝ) + (acLo_13 : ℝ) + (acLo_14 : ℝ) + (acLo_15 : ℝ) + (acLo_16 : ℝ) + (acLo_17 : ℝ) + (acLo_18 : ℝ) + (acLo_19 : ℝ) + (acLo_20 : ℝ) + (acLo_21 : ℝ) + (acLo_22 : ℝ) + (acLo_23 : ℝ) + (acLo_24 : ℝ) + (acLo_25 : ℝ) + (acLo_26 : ℝ) + (acLo_27 : ℝ) + (acLo_28 : ℝ) + (acLo_29 : ℝ) + (acLo_30 : ℝ) + (acLo_31 : ℝ) + (acLo_32 : ℝ) + (acLo_33 : ℝ) + (acLo_34 : ℝ) + (acLo_35 : ℝ) + (acLo_36 : ℝ) + (acLo_37 : ℝ) + (acLo_38 : ℝ) + (acLo_39 : ℝ) + (acLo_40 : ℝ)) := by exact_mod_cast hloZ
  have hhiR : (piHi : ℝ) + 4 * ((acHi_0 : ℝ) + (acHi_1 : ℝ) + (acHi_2 : ℝ) + (acHi_3 : ℝ) + (acHi_4 : ℝ) + (acHi_5 : ℝ) + (acHi_6 : ℝ) + (acHi_7 : ℝ) + (acHi_8 : ℝ) + (acHi_9 : ℝ) + (acHi_10 : ℝ) + (acHi_11 : ℝ) + (acHi_12 : ℝ) + (acHi_13 : ℝ) + (acHi_14 : ℝ) + (acHi_15 : ℝ) + (acHi_16 : ℝ) + (acHi_17 : ℝ) + (acHi_18 : ℝ) + (acHi_19 : ℝ) + (acHi_20 : ℝ) + (acHi_21 : ℝ) + (acHi_22 : ℝ) + (acHi_23 : ℝ) + (acHi_24 : ℝ) + (acHi_25 : ℝ) + (acHi_26 : ℝ) + (acHi_27 : ℝ) + (acHi_28 : ℝ) + (acHi_29 : ℝ) + (acHi_30 : ℝ) + (acHi_31 : ℝ) + (acHi_32 : ℝ) + (acHi_33 : ℝ) + (acHi_34 : ℝ) + (acHi_35 : ℝ) + (acHi_36 : ℝ) + (acHi_37 : ℝ) + (acHi_38 : ℝ) + (acHi_39 : ℝ) + (acHi_40 : ℝ)) ≤ 4 * (angHi : ℝ) := by exact_mod_cast hhiZ
  rw [hIcc, hg1, hsplit]
  dsimp only [g]
  constructor <;> linarith only [hplo, hphi, hloR, hhiR, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, c8.1, c8.2, c9.1, c9.2, c10.1, c10.2, c11.1, c11.2, c12.1, c12.2, c13.1, c13.2, c14.1, c14.2, c15.1, c15.2, c16.1, c16.2, c17.1, c17.2, c18.1, c18.2, c19.1, c19.2, c20.1, c20.2, c21.1, c21.2, c22.1, c22.2, c23.1, c23.2, c24.1, c24.2, c25.1, c25.2, c26.1, c26.2, c27.1, c27.2, c28.1, c28.2, c29.1, c29.2, c30.1, c30.2, c31.1, c31.2, c32.1, c32.2, c33.1, c33.2, c34.1, c34.2, c35.1, c35.2, c36.1, c36.2, c37.1, c37.2, c38.1, c38.2, c39.1, c39.2, c40.1, c40.2]

theorem anchor : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H1 := ⟨pi_bounds, angleSum_M_bounds⟩

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H1.anchor
