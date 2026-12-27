import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Finite logarithmic straddles and a square test for the remaining even phases. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1

open Arxiv.«2607.05739»

def H1 : Prop :=
  let S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
  let P : ℕ := 0xc3784ea2d97e87700688f53ab4035d014b50ba58f4f7a8f174197ca7c9460c4659c334470f349313facbff84b843d3b5a65e3a0099621cefdd6de919b3437e5e13bbe1114e095c67126a88b2b776c1d785b38a70b1c4119e7baf6e41d0be2821c2c0818c986e2521de91c80f5eec8876e409634dfc7f94318a02edc1c6bee7d4871f414acef155dc111fb61544ca39a2e72be0f14180f028b7e43f1d63b02835b8d876573707b6dd0fff7bedb23e0a2e9b5bc2f59bcf7113a0287116f6e166dfd57b728691ce8e1e680f07d318d3d21a28fca68dddcf1c96f68a7448050e56d90069ec7323502dc1f7c90a570eb7daeb344191d78fb5eff15c3c5fefac2167738a361dbe0b3acd15e1c589c63901267f452375aab40912b1d3de5ec5bdb28bce5741413518
  let L : ℕ := 0x22aa4d23e34475cfd1ca799d30ec8ecb63897f596bbdc6884a63cb4bf6d954e52036b53a06e12e667e58e049300782296ace16ce63e08dd93b4cc70113feb7171014d9d80283ee5154252d53a535f216dab5ceec7b3841fb091c112da679eed362d86f80be736c8341c4c79d4934d694b56b597cf3841c0aa9b60c259157aab6cc74195b084862edd4afd532da1fd8da147f049c2de6c2c76990a0f9a0952f63f14b8d5ce4fa98dd4aa6886a93ac52e96dfc9941156c733e049ea9b696c4008c750462f254335caae7f45a4af821334bbecee913e2514ef55e9b890961e5a9aea0b7667c895bcb2c1b40251663ea7df06ad5f7db1dcc810d15d4ad99f3b4e4899ac9041c04a4bed8906f48ea257600687616e3ea9fea85d4876136be661401fde0fbf174a31
  ((P : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ ((P + 8900 : ℕ) : ℝ)) ∧
  ((L : ℝ) ≤ (S : ℝ) * angleSum 5500 ∧ (S : ℝ) * angleSum 5500 ≤ ((L + 672783 : ℕ) : ℝ))

/-- The anchor sum and the telescoping tail enclose the phase constant. -/
def H2 : Prop :=
  let S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
  let L : ℕ := 0x22aa4d23e34475cfd1ca799d30ec8ecb63897f596bbdc6884a63cb4bf6d954e52036b53a06e12e667e58e049300782296ace16ce63e08dd93b4cc70113feb7171014d9d80283ee5154252d53a535f216dab5ceec7b3841fb091c112da679eed362d86f80be736c8341c4c79d4934d694b56b597cf3841c0aa9b60c259157aab6cc74195b084862edd4afd532da1fd8da147f049c2de6c2c76990a0f9a0952f63f14b8d5ce4fa98dd4aa6886a93ac52e96dfc9941156c733e049ea9b696c4008c750462f254335caae7f45a4af821334bbecee913e2514ef55e9b890961e5a9aea0b7667c895bcb2c1b40251663ea7df06ad5f7db1dcc810d15d4ad99f3b4e4899ac9041c04a4bed8906f48ea257600687616e3ea9fea85d4876136be661401fde0fbf174a31
  let C : ℕ := 0x12c49ff98094ad6cca2409a6e7c18b89fa7872453a5c36e11571d36e70cc186ef1cb137c921594c7e168b4221275d24b604e286793a7a1f8768719d82ecc7881ab08e2eee671184bfa80a9db5ce2babcf3dca9cadbd17c42d24f7ddd6b9e467fccda5243d97fdd0da7fa9e9f0b8e4d46ec3eace453a6dcfe2ebdc0bdbcd2cce0f219d64df074e779aa2ce85dd9fa1f68beb8e4742153ca57383ba1821aea0bdb7df97478849bc095ed8861aad89068ccf35315a8d3b6fcc24d52aef6e73f4c26d388f1752c86a76bccbe047f2be63b32feebd6850b287a09e3668dbdcf12072b53e63ba5bbcc8249b252254cf0cb4135ad8a801549d5edd4636606a83e542471b67f073c45898d114b7ca914a592c0c684cc208857eadec22b0e498f17d89bf042579c2308
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ((L : ℝ) ≤ (S : ℝ) * angleSum 5500 ∧ (S : ℝ) * angleSum 5500 ≤ ((L + 672783 : ℕ) : ℝ)) →
  (C : ℝ) ≤ (S : ℝ) * c ∧ (S : ℝ) * c ≤ ((C + 696630 : ℕ) : ℝ)

/-- The two enclosures certify the finite logarithmic straddles. -/
def H3 : Prop :=
  let S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
  let P : ℕ := 0xc3784ea2d97e87700688f53ab4035d014b50ba58f4f7a8f174197ca7c9460c4659c334470f349313facbff84b843d3b5a65e3a0099621cefdd6de919b3437e5e13bbe1114e095c67126a88b2b776c1d785b38a70b1c4119e7baf6e41d0be2821c2c0818c986e2521de91c80f5eec8876e409634dfc7f94318a02edc1c6bee7d4871f414acef155dc111fb61544ca39a2e72be0f14180f028b7e43f1d63b02835b8d876573707b6dd0fff7bedb23e0a2e9b5bc2f59bcf7113a0287116f6e166dfd57b728691ce8e1e680f07d318d3d21a28fca68dddcf1c96f68a7448050e56d90069ec7323502dc1f7c90a570eb7daeb344191d78fb5eff15c3c5fefac2167738a361dbe0b3acd15e1c589c63901267f452375aab40912b1d3de5ec5bdb28bce5741413518
  let C : ℕ := 0x12c49ff98094ad6cca2409a6e7c18b89fa7872453a5c36e11571d36e70cc186ef1cb137c921594c7e168b4221275d24b604e286793a7a1f8768719d82ecc7881ab08e2eee671184bfa80a9db5ce2babcf3dca9cadbd17c42d24f7ddd6b9e467fccda5243d97fdd0da7fa9e9f0b8e4d46ec3eace453a6dcfe2ebdc0bdbcd2cce0f219d64df074e779aa2ce85dd9fa1f68beb8e4742153ca57383ba1821aea0bdb7df97478849bc095ed8861aad89068ccf35315a8d3b6fcc24d52aef6e73f4c26d388f1752c86a76bccbe047f2be63b32feebd6850b287a09e3668dbdcf12072b53e63ba5bbcc8249b252254cf0cb4135ad8a801549d5edd4636606a83e542471b67f073c45898d114b7ca914a592c0c684cc208857eadec22b0e498f17d89bf042579c2308
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ((P : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ ((P + 8900 : ℕ) : ℝ)) →
  ((C : ℝ) ≤ (S : ℝ) * c ∧ (S : ℝ) * c ≤ ((C + 696630 : ℕ) : ℝ)) →
  ∀ j n : ℕ, 234 ≤ j → j ≤ 1016 → j % 2 = 0 → 1 ≤ n →
    let gap := (j:ℝ)*(Real.pi/2) - c - Real.log ((n:ℝ)+1/2)
    0 < gap → gap < 1/(3*(n:ℝ)^2) → False

/-- The square of the exponential identifies the only possible odd candidate by a
natural square root. The two polynomial comparisons retain the original window. -/
def H4 : Prop :=
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ∀ k : ℕ, 509 ≤ k →
    let q := 4 * Real.exp (-2*c) * (Real.exp (2*Real.pi))^k
    let m := ⌊q⌋₊
    let r := Nat.sqrt (m-1)
    let n := (r-1)/2
    r^2+1 = m → r%4 = 3 → 2^96 ≤ n →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    let w := 24*(n:ℝ)^3+12*(n:ℝ)^2+5*(n:ℝ)
    let s := 12*(n:ℝ)^2
    q*s^2 < (w-48)^2 ∨ (w+48)^2 < q*s^2

open private log_window from OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1

private theorem squared_floor {n : ℕ} {t : ℝ} (hn : (64:ℝ) ≤ n)
    (h : |t-((n:ℝ)+1/2+5/(24*(n:ℝ)))| ≤ 2/(n:ℝ)^2) :
    ⌊4*t^2⌋₊ = (2*n+1)^2+1 := by
  let N : ℝ := n
  let e := t-(N+1/2)
  have hN : 64 ≤ N := hn
  have hN₀ : 0 < N := by linarith
  have hb : |e-5/(24*N)| ≤ 2/N^2 := by
    rw [show e-5/(24*N) = t-(N+1/2+5/(24*N)) by dsimp only [e]; ring]
    exact h
  have hc : N*(e-5/(24*N)) = N*e-5/24 := by field_simp
  have hd : N*(2/N^2) = 2/N := by field_simp
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hN₀.le
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hN₀.le
  rw [mul_neg, hd, hc] at lo
  rw [hd, hc] at hi
  have heps : 2/N ≤ 1/32 := (div_le_iff₀ hN₀).mpr (by linarith)
  have he₀ : 0 ≤ e := by
    by_contra! he
    linarith only [mul_neg_of_pos_of_neg hN₀ he, lo, heps]
  have he₁ : e ≤ 1/250 := by
    by_contra! he
    linarith only [mul_lt_mul_of_pos_left he hN₀, hi, heps, hN]
  have he₂ : e^2 ≤ (1/250:ℝ)^2 := pow_le_pow_left₀ he₀ he₁ 2
  have heq : 4*t^2 = (2*N+1)^2+8*(N*e)+4*e+4*e^2 := by
    dsimp only [e]
    ring
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ 4*t^2)).mpr
  push_cast
  change (2*N+1)^2+1 ≤ 4*t^2 ∧ 4*t^2 < (2*N+1)^2+1+1
  constructor
  · linarith only [heq, lo, heps, he₀, sq_nonneg e]
  · linarith only [heq, hi, heps, he₁, he₂]

private theorem polynomial_window {N t : ℝ} (hN : 64 ≤ N) (ht : 0 ≤ t)
    (h : |t-(N+1/2+5/(24*N))| ≤ 2/N^2) :
    let w := 24*N^3+12*N^2+5*N
    let s := 12*N^2
    (w-48)^2 ≤ 4*t^2*s^2 ∧ 4*t^2*s^2 ≤ (w+48)^2 := by
  dsimp only
  have hN₀ : 0 < N := by linarith
  have hS : 0 ≤ 24*N^2 := by positivity
  have hm : (24*N^2)*(5/(24*N)) = 5*N := by field_simp
  have hr : (24*N^2)*(2/N^2) = 48 := by field_simp; norm_num
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hS
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hS
  rw [mul_neg, hr, mul_sub, mul_add, hm] at lo
  rw [hr, mul_sub, mul_add, hm] at hi
  have hlow : 24*N^3+12*N^2+5*N-48 ≤ 24*N^2*t := by linarith only [lo]
  have hupp : 24*N^2*t ≤ 24*N^3+12*N^2+5*N+48 := by linarith only [hi]
  have hnon : 0 ≤ 24*N^3+12*N^2+5*N-48 := by
    linarith only [hN, show 0 ≤ 24*N^3+12*N^2 by positivity]
  have hsq : (24*N^2*t)^2 = 4*t^2*(12*N^2)^2 := by ring
  rw [← hsq]
  exact ⟨pow_le_pow_left₀ hnon hlow 2, pow_le_pow_left₀ (mul_nonneg hS ht) hupp 2⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1.H2 := by
  intro anchor phase finite tail
  unfold OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1.H2
  intro d c k n hk hn hodd sieve
  let z : ℝ := (k:ℝ)*Real.pi-c
  let t := Real.exp z
  let N : ℝ := n
  have h64 : 64 ≤ N := by
    change (64:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 64 ≤ n by omega)
  change z < Real.log (N+1/2+5/(24*N)-2/N^2) ∨
    Real.log (N+1/2+5/(24*N)+2/N^2) < z
  by_contra! h
  have hlow : 0 < N+1/2+5/(24*N)-2/N^2 := by
    have hNp : 0 < N := by linarith
    have hdiff : 0 < 5/(24*N)-2/N^2 := by field_simp; linarith only [h64]
    linarith only [hdiff, h64]
  have hupp : 0 < N+1/2+5/(24*N)+2/N^2 := by
    have : 0 < N := by linarith
    positivity
  have lo := Real.exp_le_exp.mpr h.1
  have hi := Real.exp_le_exp.mpr h.2
  rw [Real.exp_log hlow] at lo
  rw [Real.exp_log hupp] at hi
  have hw : |t-(N+1/2+5/(24*N))| ≤ 2/N^2 := by
    apply abs_le.mpr
    change _ ≤ t at lo
    change t ≤ _ at hi
    constructor <;> linarith only [lo, hi]
  by_cases hfinite : k ≤ 508
  · let j : ℕ := (2*k).toNat
    have hj : (j:ℤ) = 2*k := Int.toNat_of_nonneg (by omega)
    have hjR : (j:ℝ) = 2*(k:ℝ) := by exact_mod_cast hj
    have hz : (j:ℝ)*(Real.pi/2)-c = z := by rw [hjR]; dsimp [z]; ring
    obtain ⟨ha, hb⟩ := log_window h64 hw
    have no :
        0 < (j:ℝ)*(Real.pi/2)-c-Real.log (N+1/2) →
        (j:ℝ)*(Real.pi/2)-c-Real.log (N+1/2) < 1/(3*N^2) → False := by
      exact finite anchor.1 (phase anchor.2) j n (by omega) (by omega) (by omega) (by omega)
    rw [hz] at no
    exact no ha hb
  · let K := k.toNat
    have hK : (K:ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hKR : (K:ℝ) = (k:ℝ) := by exact_mod_cast hK
    have hq : 4 * Real.exp (-2*c) * (Real.exp (2*Real.pi))^K = 4*t^2 := by
      change 4 * Real.exp (-2*c) * (Real.exp (2*Real.pi))^K = 4*(Real.exp z)^2
      rw [← Real.exp_nat_mul (2*Real.pi) K, mul_assoc, ← Real.exp_add,
        ← Real.exp_nat_mul z 2, hKR]
      congr 2
      dsimp only [z]
      ring
    have hf := squared_floor h64 hw
    have hroot : Nat.sqrt (⌊4*t^2⌋₊-1) = 2*n+1 := by
      rw [hf, Nat.add_sub_cancel, Nat.sqrt_eq']
    have he : (2*n+1-1)/2 = n := by omega
    have hnmod : (2*n+1)%4 = 3 := by
      obtain ⟨a, ha⟩ := hodd
      omega
    have test := tail K (by omega)
    dsimp only at test
    rw [hq, hroot, he] at test
    have no := test hf.symm hnmod hn sieve
    obtain ⟨hl, hu⟩ := polynomial_window h64 (Real.exp_pos z).le hw
    exact no.elim (not_lt_of_ge hl) (not_lt_of_ge hu)

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
