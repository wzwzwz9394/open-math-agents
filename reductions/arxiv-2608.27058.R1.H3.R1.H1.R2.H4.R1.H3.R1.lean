import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1

private def powerSum (m n : ℕ) : ℤ :=
  ((List.range m).map fun i => (-1 : ℤ) ^ (i + 1) * ((i + 1 : ℕ) : ℤ) ^ n).sum

private theorem cast_powerSum (q m n : ℕ) :
    (powerSum m n : ZMod q) =
      ∑ i ∈ range m, (-1 : ZMod q) ^ (i + 1) * ((i + 1 : ℕ) : ZMod q) ^ n := by
  induction m with
  | zero => simp [powerSum]
  | succ m ih =>
    rw [powerSum, List.range_succ, List.map_append, List.sum_append, ← powerSum,
      Int.cast_add, ih, sum_range_succ]
    simp

private def base (p n : ℕ) : ℤ := powerSum (p / 2) n

private def delta (p n : ℕ) : ℤ := base p (n + (p - 1)) - base p n

private def intercept (p n : ℕ) : ZMod p := ((base p n / (p : ℤ) : ℤ) : ZMod p)

private def slope (p n : ℕ) : ZMod p := ((delta p n / (p : ℤ) : ℤ) : ZMod p)

private theorem linear_power {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 = 0)
    (j : ℕ) : (1 + z) ^ j = 1 + (j : R) * z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((j : R) + 1) * z + (j : R) * z ^ 2 := by ring
      _ = _ := by rw [hz, mul_zero, add_zero]

private theorem lift_power {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (hxp : x < p)
    (a j : ℕ) :
    (x : ZMod (p ^ 2)) ^ (a + j * (p - 1)) =
      (x : ZMod (p ^ 2)) ^ a + (j : ZMod (p ^ 2)) *
        ((x : ZMod (p ^ 2)) ^ (a + (p - 1)) - (x : ZMod (p ^ 2)) ^ a) := by
  have cp : Nat.Coprime x p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hx hxp)).symm
  have hmod : (1 : ℕ) ≡ x ^ (p - 1) [MOD p] :=
    (Nat.ModEq.pow_card_sub_one_eq_one hp cp).symm
  have hd : (p : ℤ) ∣ (x : ℤ) ^ (p - 1) - 1 := by
    simpa only [Int.natCast_pow, Int.natCast_one] using hmod.dvd
  let y : ZMod (p ^ 2) := x
  have hz : (y ^ (p - 1) - 1) ^ 2 = 0 := by
    obtain ⟨w, hw⟩ := hd
    have hcast := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) hw
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, Int.cast_mul] at hcast
    change y ^ (p - 1) - 1 = _ at hcast
    rw [hcast, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have lift := linear_power (y ^ (p - 1) - 1) hz j
  rw [show 1 + (y ^ (p - 1) - 1) = y ^ (p - 1) by ring] at lift
  change y ^ (a + j * (p - 1)) = _
  rw [pow_add, mul_comm j, pow_mul, lift, pow_add]
  change y ^ a * _ = y ^ a + _ * (y ^ a * y ^ (p - 1) - y ^ a)
  ring

private theorem lift_sum {p : ℕ} (hp : p.Prime) (a j : ℕ) :
    (base p (a + j * (p - 1)) : ZMod (p ^ 2)) =
      (base p a : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)) *
        (delta p a : ZMod (p ^ 2)) := by
  simp only [base, delta, Int.cast_sub, cast_powerSum, ← sum_sub_distrib, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  have ht := hp.two_le
  rw [lift_power hp (by omega : 0 < i + 1) (by omega : i + 1 < p)]
  ring

private theorem delta_divisible {p : ℕ} (hp : p.Prime) (n : ℕ) : (p : ℤ) ∣ delta p n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [delta, base, Int.cast_sub, cast_powerSum, sub_eq_zero]
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  have ht := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  have hnz : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [pow_add _ n (p - 1), ZMod.pow_card_sub_one_eq_one hnz, mul_one]

private theorem root_equation {p : ℕ} (hp : p.Prime) {a j : ℕ}
    (hbase : (base p a : ZMod p) = 0)
    (hzero : (base p (a + j * (p - 1)) : ZMod (p ^ 2)) = 0) :
    intercept p a + (j : ZMod p) * slope p a = 0 := by
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hbase
  have hu := delta_divisible hp a
  rw [lift_sum hp] at hzero
  have hcast : ((base p a + (j : ℤ) * delta p a : ℤ) : ZMod (p ^ 2)) = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  rw [Nat.cast_pow, pow_two] at hd
  have hprod : base p a + (j : ℤ) * delta p a =
      (p : ℤ) * (base p a / (p : ℤ) + (j : ℤ) * (delta p a / (p : ℤ))) := by
    rw [mul_add, mul_left_comm (p : ℤ) (j : ℤ), Int.mul_ediv_cancel' hx,
      Int.mul_ediv_cancel' hu]
  rw [hprod] at hd
  have hout := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) hd
  simpa only [intercept, slope, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hout


private theorem no_common_root {F : Type*} [CommRing F] {x y u v t : F}
    (hx : x + t * u = 0) (hy : y + t * v = 0) :
    x * v = y * u := by
  linear_combination v * hx - u * hy


private def powBinary (q b n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := powBinary q b (n / 2) k
    (r * r * (if n % 2 = 0 then 1 else b)) % q

private theorem cast_powBinary (q b n k : ℕ) (hn : n < 2 ^ k) :
    (powBinary q b n k : ZMod q) = (b : ZMod q) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst n
    simp [powBinary]
  | succ k ih =>
    have hhalf : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    simp only [powBinary, ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.cast_one, mul_one, ← pow_add,
        show n / 2 + n / 2 = n by omega]
    · rw [if_neg h, ← pow_add, ← pow_succ,
        show n / 2 + n / 2 + 1 = n by omega]

private def sumBlock (q n start count k : ℕ) : ℤ :=
  ((List.range count).map fun i =>
    (-1 : ℤ) ^ (start + i + 1) * (powBinary q (start + i + 1) n k : ℤ)).sum

private theorem cast_sumBlock (q n start count k : ℕ) (hn : n < 2 ^ k) :
    (sumBlock q n start count k : ZMod q) =
      ∑ i ∈ range count, (-1 : ZMod q) ^ (start + i + 1) *
        ((start + i + 1 : ℕ) : ZMod q) ^ n := by
  induction count with
  | zero => simp [sumBlock]
  | succ count ih =>
    rw [sumBlock, List.range_succ, List.map_append, List.sum_append, ← sumBlock,
      Int.cast_add, ih, sum_range_succ]
    simp [cast_powBinary _ _ _ _ hn]

private theorem cast_block_add (q n start count k : ℕ) (hn : n < 2 ^ k) :
    (powerSum (start + count) n : ZMod q) =
      (powerSum start n : ZMod q) + (sumBlock q n start count k : ZMod q) := by
  rw [cast_powerSum, cast_powerSum, cast_sumBlock q n start count k hn, sum_range_add]

private theorem quotient_congr {p : ℕ} (hp : p ≠ 0) {z r : ℤ}
    (hz : (z : ZMod (p ^ 2)) = (r : ZMod (p ^ 2))) :
    ((z / (p : ℤ) : ℤ) : ZMod p) = ((r / (p : ℤ) : ℤ) : ZMod p) := by
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z r (p ^ 2)).mp hz
  have hr : r = z + ((p : ℤ) * d) * (p : ℤ) := by
    rw [Nat.cast_pow] at hd
    linear_combination hd
  rw [hr, Int.add_mul_ediv_right _ _ (by exact_mod_cast hp)]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero]

private theorem intercept_value {p a : ℕ} (hp : p ≠ 0) {r : ℤ}
    (h : (base p a : ZMod (p ^ 2)) = (r : ZMod (p ^ 2))) :
    intercept p a = ((r / (p : ℤ) : ℤ) : ZMod p) :=
  quotient_congr hp h

private theorem slope_value {p a : ℕ} (hp : p ≠ 0) {r s : ℤ}
    (hnext : (base p (a + (p - 1)) : ZMod (p ^ 2)) = (r : ZMod (p ^ 2)))
    (hbase : (base p a : ZMod (p ^ 2)) = (s : ZMod (p ^ 2))) :
    slope p a = (((r - s) / (p : ℤ) : ℤ) : ZMod p) := by
  apply quotient_congr hp
  simp only [delta, Int.cast_sub, hbase, hnext]

set_option maxRecDepth 8192 in
private theorem block_433_214_0 :
    sumBlock 187489 214 0 64 8 = 221812 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_64 :
    sumBlock 187489 214 64 64 8 = 332432 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_128 :
    sumBlock 187489 214 128 64 8 = -92366 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_192 :
    sumBlock 187489 214 192 24 8 = -163108 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_214 :
    (base 433 214 : ZMod (433 ^ 2)) = ((111281 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 214 : ZMod 187489) = ((111281 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 214 192 24 8 (by decide +kernel), block_433_214_192]
  rw [cast_block_add 187489 214 128 64 8 (by decide +kernel), block_433_214_128]
  rw [cast_block_add 187489 214 64 64 8 (by decide +kernel), block_433_214_64]
  rw [cast_block_add 187489 214 0 64 8 (by decide +kernel), block_433_214_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_215_0 :
    sumBlock 187489 215 0 64 8 = -654516 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_215_64 :
    sumBlock 187489 215 64 64 8 = 446134 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_215_128 :
    sumBlock 187489 215 128 64 8 = 605073 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_215_192 :
    sumBlock 187489 215 192 24 8 = 10762 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_215 :
    (base 433 215 : ZMod (433 ^ 2)) = ((32475 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 215 : ZMod 187489) = ((32475 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 215 192 24 8 (by decide +kernel), block_433_215_192]
  rw [cast_block_add 187489 215 128 64 8 (by decide +kernel), block_433_215_128]
  rw [cast_block_add 187489 215 64 64 8 (by decide +kernel), block_433_215_64]
  rw [cast_block_add 187489 215 0 64 8 (by decide +kernel), block_433_215_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_0 :
    sumBlock 187489 646 0 64 10 = 400208 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_64 :
    sumBlock 187489 646 64 64 10 = 1620 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_128 :
    sumBlock 187489 646 128 64 10 = 53122 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_192 :
    sumBlock 187489 646 192 24 10 = 319254 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_646 :
    (base 433 646 : ZMod (433 ^ 2)) = ((24248 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 646 : ZMod 187489) = ((24248 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 646 192 24 10 (by decide +kernel), block_433_646_192]
  rw [cast_block_add 187489 646 128 64 10 (by decide +kernel), block_433_646_128]
  rw [cast_block_add 187489 646 64 64 10 (by decide +kernel), block_433_646_64]
  rw [cast_block_add 187489 646 0 64 10 (by decide +kernel), block_433_646_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_647_0 :
    sumBlock 187489 647 0 64 10 = -409005 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_647_64 :
    sumBlock 187489 647 64 64 10 = -178685 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_647_128 :
    sumBlock 187489 647 128 64 10 = 389872 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_647_192 :
    sumBlock 187489 647 192 24 10 = 107754 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_647 :
    (base 433 647 : ZMod (433 ^ 2)) = ((97425 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 647 : ZMod 187489) = ((97425 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 647 192 24 10 (by decide +kernel), block_433_647_192]
  rw [cast_block_add 187489 647 128 64 10 (by decide +kernel), block_433_647_128]
  rw [cast_block_add 187489 647 64 64 10 (by decide +kernel), block_433_647_64]
  rw [cast_block_add 187489 647 0 64 10 (by decide +kernel), block_433_647_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

private theorem determinant_433_214 :
    intercept 433 214 * slope 433 215 ≠ intercept 433 215 * slope 433 214 := by
  have hp : 433 ≠ 0 := by decide +kernel
  rw [intercept_value hp base_433_214, intercept_value hp base_433_215,
    slope_value hp base_433_646 base_433_214,
    slope_value hp base_433_647 base_433_215]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_0 :
    sumBlock 26081449 4870 0 64 13 = 56942243 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_64 :
    sumBlock 26081449 4870 64 64 13 = -15663866 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_128 :
    sumBlock 26081449 4870 128 64 13 = 18928712 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_192 :
    sumBlock 26081449 4870 192 64 13 = 82473701 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_256 :
    sumBlock 26081449 4870 256 64 13 = 78538464 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_320 :
    sumBlock 26081449 4870 320 64 13 = -42119927 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_384 :
    sumBlock 26081449 4870 384 64 13 = -63483381 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_448 :
    sumBlock 26081449 4870 448 64 13 = 32956562 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_512 :
    sumBlock 26081449 4870 512 64 13 = 32532645 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_576 :
    sumBlock 26081449 4870 576 64 13 = 120193 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_640 :
    sumBlock 26081449 4870 640 64 13 = -115722155 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_704 :
    sumBlock 26081449 4870 704 64 13 = -14166488 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_768 :
    sumBlock 26081449 4870 768 64 13 = -74306073 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_832 :
    sumBlock 26081449 4870 832 64 13 = -63437834 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_896 :
    sumBlock 26081449 4870 896 64 13 = -85906260 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_960 :
    sumBlock 26081449 4870 960 64 13 = -68124505 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1024 :
    sumBlock 26081449 4870 1024 64 13 = -82572993 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1088 :
    sumBlock 26081449 4870 1088 64 13 = -8875223 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1152 :
    sumBlock 26081449 4870 1152 64 13 = -2686005 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1216 :
    sumBlock 26081449 4870 1216 64 13 = 25367950 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1280 :
    sumBlock 26081449 4870 1280 64 13 = 33462557 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1344 :
    sumBlock 26081449 4870 1344 64 13 = -11345597 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1408 :
    sumBlock 26081449 4870 1408 64 13 = -6004984 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1472 :
    sumBlock 26081449 4870 1472 64 13 = 156982707 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1536 :
    sumBlock 26081449 4870 1536 64 13 = -91571635 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1600 :
    sumBlock 26081449 4870 1600 64 13 = -100362222 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1664 :
    sumBlock 26081449 4870 1664 64 13 = 36341642 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1728 :
    sumBlock 26081449 4870 1728 64 13 = -82448520 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1792 :
    sumBlock 26081449 4870 1792 64 13 = 32169586 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1856 :
    sumBlock 26081449 4870 1856 64 13 = -36075209 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1920 :
    sumBlock 26081449 4870 1920 64 13 = 10518699 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_1984 :
    sumBlock 26081449 4870 1984 64 13 = -4187185 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2048 :
    sumBlock 26081449 4870 2048 64 13 = 32248489 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2112 :
    sumBlock 26081449 4870 2112 64 13 = -21704863 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2176 :
    sumBlock 26081449 4870 2176 64 13 = -65695803 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2240 :
    sumBlock 26081449 4870 2240 64 13 = -653186 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2304 :
    sumBlock 26081449 4870 2304 64 13 = 45970675 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2368 :
    sumBlock 26081449 4870 2368 64 13 = 53603242 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2432 :
    sumBlock 26081449 4870 2432 64 13 = 34149035 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4870_2496 :
    sumBlock 26081449 4870 2496 57 13 = 46607584 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_5107_4870 :
    (base 5107 4870 : ZMod (5107 ^ 2)) = ((13615262 : ℤ) : ZMod (5107 ^ 2)) := by
  change (powerSum 2553 4870 : ZMod 26081449) = ((13615262 : ℤ) : ZMod 26081449)
  rw [cast_block_add 26081449 4870 2496 57 13 (by decide +kernel), block_5107_4870_2496]
  rw [cast_block_add 26081449 4870 2432 64 13 (by decide +kernel), block_5107_4870_2432]
  rw [cast_block_add 26081449 4870 2368 64 13 (by decide +kernel), block_5107_4870_2368]
  rw [cast_block_add 26081449 4870 2304 64 13 (by decide +kernel), block_5107_4870_2304]
  rw [cast_block_add 26081449 4870 2240 64 13 (by decide +kernel), block_5107_4870_2240]
  rw [cast_block_add 26081449 4870 2176 64 13 (by decide +kernel), block_5107_4870_2176]
  rw [cast_block_add 26081449 4870 2112 64 13 (by decide +kernel), block_5107_4870_2112]
  rw [cast_block_add 26081449 4870 2048 64 13 (by decide +kernel), block_5107_4870_2048]
  rw [cast_block_add 26081449 4870 1984 64 13 (by decide +kernel), block_5107_4870_1984]
  rw [cast_block_add 26081449 4870 1920 64 13 (by decide +kernel), block_5107_4870_1920]
  rw [cast_block_add 26081449 4870 1856 64 13 (by decide +kernel), block_5107_4870_1856]
  rw [cast_block_add 26081449 4870 1792 64 13 (by decide +kernel), block_5107_4870_1792]
  rw [cast_block_add 26081449 4870 1728 64 13 (by decide +kernel), block_5107_4870_1728]
  rw [cast_block_add 26081449 4870 1664 64 13 (by decide +kernel), block_5107_4870_1664]
  rw [cast_block_add 26081449 4870 1600 64 13 (by decide +kernel), block_5107_4870_1600]
  rw [cast_block_add 26081449 4870 1536 64 13 (by decide +kernel), block_5107_4870_1536]
  rw [cast_block_add 26081449 4870 1472 64 13 (by decide +kernel), block_5107_4870_1472]
  rw [cast_block_add 26081449 4870 1408 64 13 (by decide +kernel), block_5107_4870_1408]
  rw [cast_block_add 26081449 4870 1344 64 13 (by decide +kernel), block_5107_4870_1344]
  rw [cast_block_add 26081449 4870 1280 64 13 (by decide +kernel), block_5107_4870_1280]
  rw [cast_block_add 26081449 4870 1216 64 13 (by decide +kernel), block_5107_4870_1216]
  rw [cast_block_add 26081449 4870 1152 64 13 (by decide +kernel), block_5107_4870_1152]
  rw [cast_block_add 26081449 4870 1088 64 13 (by decide +kernel), block_5107_4870_1088]
  rw [cast_block_add 26081449 4870 1024 64 13 (by decide +kernel), block_5107_4870_1024]
  rw [cast_block_add 26081449 4870 960 64 13 (by decide +kernel), block_5107_4870_960]
  rw [cast_block_add 26081449 4870 896 64 13 (by decide +kernel), block_5107_4870_896]
  rw [cast_block_add 26081449 4870 832 64 13 (by decide +kernel), block_5107_4870_832]
  rw [cast_block_add 26081449 4870 768 64 13 (by decide +kernel), block_5107_4870_768]
  rw [cast_block_add 26081449 4870 704 64 13 (by decide +kernel), block_5107_4870_704]
  rw [cast_block_add 26081449 4870 640 64 13 (by decide +kernel), block_5107_4870_640]
  rw [cast_block_add 26081449 4870 576 64 13 (by decide +kernel), block_5107_4870_576]
  rw [cast_block_add 26081449 4870 512 64 13 (by decide +kernel), block_5107_4870_512]
  rw [cast_block_add 26081449 4870 448 64 13 (by decide +kernel), block_5107_4870_448]
  rw [cast_block_add 26081449 4870 384 64 13 (by decide +kernel), block_5107_4870_384]
  rw [cast_block_add 26081449 4870 320 64 13 (by decide +kernel), block_5107_4870_320]
  rw [cast_block_add 26081449 4870 256 64 13 (by decide +kernel), block_5107_4870_256]
  rw [cast_block_add 26081449 4870 192 64 13 (by decide +kernel), block_5107_4870_192]
  rw [cast_block_add 26081449 4870 128 64 13 (by decide +kernel), block_5107_4870_128]
  rw [cast_block_add 26081449 4870 64 64 13 (by decide +kernel), block_5107_4870_64]
  rw [cast_block_add 26081449 4870 0 64 13 (by decide +kernel), block_5107_4870_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_0 :
    sumBlock 26081449 4871 0 64 13 = 70337274 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_64 :
    sumBlock 26081449 4871 64 64 13 = 22790259 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_128 :
    sumBlock 26081449 4871 128 64 13 = 62807728 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_192 :
    sumBlock 26081449 4871 192 64 13 = -64135004 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_256 :
    sumBlock 26081449 4871 256 64 13 = -18166285 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_320 :
    sumBlock 26081449 4871 320 64 13 = -9436009 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_384 :
    sumBlock 26081449 4871 384 64 13 = -5105605 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_448 :
    sumBlock 26081449 4871 448 64 13 = 36069381 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_512 :
    sumBlock 26081449 4871 512 64 13 = 39050032 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_576 :
    sumBlock 26081449 4871 576 64 13 = 109833013 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_640 :
    sumBlock 26081449 4871 640 64 13 = -63379153 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_704 :
    sumBlock 26081449 4871 704 64 13 = -52919469 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_768 :
    sumBlock 26081449 4871 768 64 13 = 25198767 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_832 :
    sumBlock 26081449 4871 832 64 13 = 34083914 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_896 :
    sumBlock 26081449 4871 896 64 13 = 110750086 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_960 :
    sumBlock 26081449 4871 960 64 13 = 74204673 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1024 :
    sumBlock 26081449 4871 1024 64 13 = -36891030 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1088 :
    sumBlock 26081449 4871 1088 64 13 = 12095514 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1152 :
    sumBlock 26081449 4871 1152 64 13 = 39234416 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1216 :
    sumBlock 26081449 4871 1216 64 13 = 35720425 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1280 :
    sumBlock 26081449 4871 1280 64 13 = -8339494 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1344 :
    sumBlock 26081449 4871 1344 64 13 = -2681526 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1408 :
    sumBlock 26081449 4871 1408 64 13 = -103278084 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1472 :
    sumBlock 26081449 4871 1472 64 13 = -107222617 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1536 :
    sumBlock 26081449 4871 1536 64 13 = -57308695 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1600 :
    sumBlock 26081449 4871 1600 64 13 = 19134410 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1664 :
    sumBlock 26081449 4871 1664 64 13 = -91119287 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1728 :
    sumBlock 26081449 4871 1728 64 13 = 90791009 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1792 :
    sumBlock 26081449 4871 1792 64 13 = 19041400 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1856 :
    sumBlock 26081449 4871 1856 64 13 = -141609957 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1920 :
    sumBlock 26081449 4871 1920 64 13 = -42573562 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_1984 :
    sumBlock 26081449 4871 1984 64 13 = -16972607 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2048 :
    sumBlock 26081449 4871 2048 64 13 = -53966150 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2112 :
    sumBlock 26081449 4871 2112 64 13 = 55077465 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2176 :
    sumBlock 26081449 4871 2176 64 13 = 99007578 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2240 :
    sumBlock 26081449 4871 2240 64 13 = 111405642 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2304 :
    sumBlock 26081449 4871 2304 64 13 = -100682590 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2368 :
    sumBlock 26081449 4871 2368 64 13 = 71777260 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2432 :
    sumBlock 26081449 4871 2432 64 13 = -49901601 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_4871_2496 :
    sumBlock 26081449 4871 2496 57 13 = -82053986 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_5107_4871 :
    (base 5107 4871 : ZMod (5107 ^ 2)) = ((4586086 : ℤ) : ZMod (5107 ^ 2)) := by
  change (powerSum 2553 4871 : ZMod 26081449) = ((4586086 : ℤ) : ZMod 26081449)
  rw [cast_block_add 26081449 4871 2496 57 13 (by decide +kernel), block_5107_4871_2496]
  rw [cast_block_add 26081449 4871 2432 64 13 (by decide +kernel), block_5107_4871_2432]
  rw [cast_block_add 26081449 4871 2368 64 13 (by decide +kernel), block_5107_4871_2368]
  rw [cast_block_add 26081449 4871 2304 64 13 (by decide +kernel), block_5107_4871_2304]
  rw [cast_block_add 26081449 4871 2240 64 13 (by decide +kernel), block_5107_4871_2240]
  rw [cast_block_add 26081449 4871 2176 64 13 (by decide +kernel), block_5107_4871_2176]
  rw [cast_block_add 26081449 4871 2112 64 13 (by decide +kernel), block_5107_4871_2112]
  rw [cast_block_add 26081449 4871 2048 64 13 (by decide +kernel), block_5107_4871_2048]
  rw [cast_block_add 26081449 4871 1984 64 13 (by decide +kernel), block_5107_4871_1984]
  rw [cast_block_add 26081449 4871 1920 64 13 (by decide +kernel), block_5107_4871_1920]
  rw [cast_block_add 26081449 4871 1856 64 13 (by decide +kernel), block_5107_4871_1856]
  rw [cast_block_add 26081449 4871 1792 64 13 (by decide +kernel), block_5107_4871_1792]
  rw [cast_block_add 26081449 4871 1728 64 13 (by decide +kernel), block_5107_4871_1728]
  rw [cast_block_add 26081449 4871 1664 64 13 (by decide +kernel), block_5107_4871_1664]
  rw [cast_block_add 26081449 4871 1600 64 13 (by decide +kernel), block_5107_4871_1600]
  rw [cast_block_add 26081449 4871 1536 64 13 (by decide +kernel), block_5107_4871_1536]
  rw [cast_block_add 26081449 4871 1472 64 13 (by decide +kernel), block_5107_4871_1472]
  rw [cast_block_add 26081449 4871 1408 64 13 (by decide +kernel), block_5107_4871_1408]
  rw [cast_block_add 26081449 4871 1344 64 13 (by decide +kernel), block_5107_4871_1344]
  rw [cast_block_add 26081449 4871 1280 64 13 (by decide +kernel), block_5107_4871_1280]
  rw [cast_block_add 26081449 4871 1216 64 13 (by decide +kernel), block_5107_4871_1216]
  rw [cast_block_add 26081449 4871 1152 64 13 (by decide +kernel), block_5107_4871_1152]
  rw [cast_block_add 26081449 4871 1088 64 13 (by decide +kernel), block_5107_4871_1088]
  rw [cast_block_add 26081449 4871 1024 64 13 (by decide +kernel), block_5107_4871_1024]
  rw [cast_block_add 26081449 4871 960 64 13 (by decide +kernel), block_5107_4871_960]
  rw [cast_block_add 26081449 4871 896 64 13 (by decide +kernel), block_5107_4871_896]
  rw [cast_block_add 26081449 4871 832 64 13 (by decide +kernel), block_5107_4871_832]
  rw [cast_block_add 26081449 4871 768 64 13 (by decide +kernel), block_5107_4871_768]
  rw [cast_block_add 26081449 4871 704 64 13 (by decide +kernel), block_5107_4871_704]
  rw [cast_block_add 26081449 4871 640 64 13 (by decide +kernel), block_5107_4871_640]
  rw [cast_block_add 26081449 4871 576 64 13 (by decide +kernel), block_5107_4871_576]
  rw [cast_block_add 26081449 4871 512 64 13 (by decide +kernel), block_5107_4871_512]
  rw [cast_block_add 26081449 4871 448 64 13 (by decide +kernel), block_5107_4871_448]
  rw [cast_block_add 26081449 4871 384 64 13 (by decide +kernel), block_5107_4871_384]
  rw [cast_block_add 26081449 4871 320 64 13 (by decide +kernel), block_5107_4871_320]
  rw [cast_block_add 26081449 4871 256 64 13 (by decide +kernel), block_5107_4871_256]
  rw [cast_block_add 26081449 4871 192 64 13 (by decide +kernel), block_5107_4871_192]
  rw [cast_block_add 26081449 4871 128 64 13 (by decide +kernel), block_5107_4871_128]
  rw [cast_block_add 26081449 4871 64 64 13 (by decide +kernel), block_5107_4871_64]
  rw [cast_block_add 26081449 4871 0 64 13 (by decide +kernel), block_5107_4871_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_0 :
    sumBlock 26081449 9976 0 64 14 = 27020330 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_64 :
    sumBlock 26081449 9976 64 64 14 = -66407018 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_128 :
    sumBlock 26081449 9976 128 64 14 = 51113026 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_192 :
    sumBlock 26081449 9976 192 64 14 = 2625756 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_256 :
    sumBlock 26081449 9976 256 64 14 = 88492007 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_320 :
    sumBlock 26081449 9976 320 64 14 = -33361422 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_384 :
    sumBlock 26081449 9976 384 64 14 = -4247288 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_448 :
    sumBlock 26081449 9976 448 64 14 = 20015424 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_512 :
    sumBlock 26081449 9976 512 64 14 = 9443898 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_576 :
    sumBlock 26081449 9976 576 64 14 = -21947154 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_640 :
    sumBlock 26081449 9976 640 64 14 = -65964654 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_704 :
    sumBlock 26081449 9976 704 64 14 = -39287821 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_768 :
    sumBlock 26081449 9976 768 64 14 = 60595332 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_832 :
    sumBlock 26081449 9976 832 64 14 = -19854696 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_896 :
    sumBlock 26081449 9976 896 64 14 = -26348426 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_960 :
    sumBlock 26081449 9976 960 64 14 = -73068081 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1024 :
    sumBlock 26081449 9976 1024 64 14 = 45285859 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1088 :
    sumBlock 26081449 9976 1088 64 14 = -129609810 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1152 :
    sumBlock 26081449 9976 1152 64 14 = -22521593 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1216 :
    sumBlock 26081449 9976 1216 64 14 = 24423155 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1280 :
    sumBlock 26081449 9976 1280 64 14 = 1462095 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1344 :
    sumBlock 26081449 9976 1344 64 14 = 31772804 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1408 :
    sumBlock 26081449 9976 1408 64 14 = -19860275 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1472 :
    sumBlock 26081449 9976 1472 64 14 = -87039967 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1536 :
    sumBlock 26081449 9976 1536 64 14 = 2432914 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1600 :
    sumBlock 26081449 9976 1600 64 14 = -59327477 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1664 :
    sumBlock 26081449 9976 1664 64 14 = -18926312 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1728 :
    sumBlock 26081449 9976 1728 64 14 = -22160385 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1792 :
    sumBlock 26081449 9976 1792 64 14 = 62403026 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1856 :
    sumBlock 26081449 9976 1856 64 14 = -49241055 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1920 :
    sumBlock 26081449 9976 1920 64 14 = 11448173 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_1984 :
    sumBlock 26081449 9976 1984 64 14 = 47087095 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2048 :
    sumBlock 26081449 9976 2048 64 14 = -61005331 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2112 :
    sumBlock 26081449 9976 2112 64 14 = -73157888 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2176 :
    sumBlock 26081449 9976 2176 64 14 = -67023623 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2240 :
    sumBlock 26081449 9976 2240 64 14 = 60258003 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2304 :
    sumBlock 26081449 9976 2304 64 14 = 158605560 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2368 :
    sumBlock 26081449 9976 2368 64 14 = -61942633 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2432 :
    sumBlock 26081449 9976 2432 64 14 = 142100801 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9976_2496 :
    sumBlock 26081449 9976 2496 57 14 = -21228697 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_5107_9976 :
    (base 5107 9976 : ZMod (5107 ^ 2)) = ((11705244 : ℤ) : ZMod (5107 ^ 2)) := by
  change (powerSum 2553 9976 : ZMod 26081449) = ((11705244 : ℤ) : ZMod 26081449)
  rw [cast_block_add 26081449 9976 2496 57 14 (by decide +kernel), block_5107_9976_2496]
  rw [cast_block_add 26081449 9976 2432 64 14 (by decide +kernel), block_5107_9976_2432]
  rw [cast_block_add 26081449 9976 2368 64 14 (by decide +kernel), block_5107_9976_2368]
  rw [cast_block_add 26081449 9976 2304 64 14 (by decide +kernel), block_5107_9976_2304]
  rw [cast_block_add 26081449 9976 2240 64 14 (by decide +kernel), block_5107_9976_2240]
  rw [cast_block_add 26081449 9976 2176 64 14 (by decide +kernel), block_5107_9976_2176]
  rw [cast_block_add 26081449 9976 2112 64 14 (by decide +kernel), block_5107_9976_2112]
  rw [cast_block_add 26081449 9976 2048 64 14 (by decide +kernel), block_5107_9976_2048]
  rw [cast_block_add 26081449 9976 1984 64 14 (by decide +kernel), block_5107_9976_1984]
  rw [cast_block_add 26081449 9976 1920 64 14 (by decide +kernel), block_5107_9976_1920]
  rw [cast_block_add 26081449 9976 1856 64 14 (by decide +kernel), block_5107_9976_1856]
  rw [cast_block_add 26081449 9976 1792 64 14 (by decide +kernel), block_5107_9976_1792]
  rw [cast_block_add 26081449 9976 1728 64 14 (by decide +kernel), block_5107_9976_1728]
  rw [cast_block_add 26081449 9976 1664 64 14 (by decide +kernel), block_5107_9976_1664]
  rw [cast_block_add 26081449 9976 1600 64 14 (by decide +kernel), block_5107_9976_1600]
  rw [cast_block_add 26081449 9976 1536 64 14 (by decide +kernel), block_5107_9976_1536]
  rw [cast_block_add 26081449 9976 1472 64 14 (by decide +kernel), block_5107_9976_1472]
  rw [cast_block_add 26081449 9976 1408 64 14 (by decide +kernel), block_5107_9976_1408]
  rw [cast_block_add 26081449 9976 1344 64 14 (by decide +kernel), block_5107_9976_1344]
  rw [cast_block_add 26081449 9976 1280 64 14 (by decide +kernel), block_5107_9976_1280]
  rw [cast_block_add 26081449 9976 1216 64 14 (by decide +kernel), block_5107_9976_1216]
  rw [cast_block_add 26081449 9976 1152 64 14 (by decide +kernel), block_5107_9976_1152]
  rw [cast_block_add 26081449 9976 1088 64 14 (by decide +kernel), block_5107_9976_1088]
  rw [cast_block_add 26081449 9976 1024 64 14 (by decide +kernel), block_5107_9976_1024]
  rw [cast_block_add 26081449 9976 960 64 14 (by decide +kernel), block_5107_9976_960]
  rw [cast_block_add 26081449 9976 896 64 14 (by decide +kernel), block_5107_9976_896]
  rw [cast_block_add 26081449 9976 832 64 14 (by decide +kernel), block_5107_9976_832]
  rw [cast_block_add 26081449 9976 768 64 14 (by decide +kernel), block_5107_9976_768]
  rw [cast_block_add 26081449 9976 704 64 14 (by decide +kernel), block_5107_9976_704]
  rw [cast_block_add 26081449 9976 640 64 14 (by decide +kernel), block_5107_9976_640]
  rw [cast_block_add 26081449 9976 576 64 14 (by decide +kernel), block_5107_9976_576]
  rw [cast_block_add 26081449 9976 512 64 14 (by decide +kernel), block_5107_9976_512]
  rw [cast_block_add 26081449 9976 448 64 14 (by decide +kernel), block_5107_9976_448]
  rw [cast_block_add 26081449 9976 384 64 14 (by decide +kernel), block_5107_9976_384]
  rw [cast_block_add 26081449 9976 320 64 14 (by decide +kernel), block_5107_9976_320]
  rw [cast_block_add 26081449 9976 256 64 14 (by decide +kernel), block_5107_9976_256]
  rw [cast_block_add 26081449 9976 192 64 14 (by decide +kernel), block_5107_9976_192]
  rw [cast_block_add 26081449 9976 128 64 14 (by decide +kernel), block_5107_9976_128]
  rw [cast_block_add 26081449 9976 64 64 14 (by decide +kernel), block_5107_9976_64]
  rw [cast_block_add 26081449 9976 0 64 14 (by decide +kernel), block_5107_9976_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_0 :
    sumBlock 26081449 9977 0 64 14 = -48257480 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_64 :
    sumBlock 26081449 9977 64 64 14 = 91224059 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_128 :
    sumBlock 26081449 9977 128 64 14 = -24200231 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_192 :
    sumBlock 26081449 9977 192 64 14 = -11839324 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_256 :
    sumBlock 26081449 9977 256 64 14 = 26596570 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_320 :
    sumBlock 26081449 9977 320 64 14 = -6356488 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_384 :
    sumBlock 26081449 9977 384 64 14 = -99906846 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_448 :
    sumBlock 26081449 9977 448 64 14 = 95428042 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_512 :
    sumBlock 26081449 9977 512 64 14 = -17954302 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_576 :
    sumBlock 26081449 9977 576 64 14 = 12330169 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_640 :
    sumBlock 26081449 9977 640 64 14 = -68312515 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_704 :
    sumBlock 26081449 9977 704 64 14 = 47080698 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_768 :
    sumBlock 26081449 9977 768 64 14 = 15955097 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_832 :
    sumBlock 26081449 9977 832 64 14 = -65053170 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_896 :
    sumBlock 26081449 9977 896 64 14 = -16230362 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_960 :
    sumBlock 26081449 9977 960 64 14 = -61321 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1024 :
    sumBlock 26081449 9977 1024 64 14 = 96381242 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1088 :
    sumBlock 26081449 9977 1088 64 14 = -40332948 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1152 :
    sumBlock 26081449 9977 1152 64 14 = 22662201 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1216 :
    sumBlock 26081449 9977 1216 64 14 = 40490363 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1280 :
    sumBlock 26081449 9977 1280 64 14 = -11853110 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1344 :
    sumBlock 26081449 9977 1344 64 14 = 43710462 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1408 :
    sumBlock 26081449 9977 1408 64 14 = -39782753 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1472 :
    sumBlock 26081449 9977 1472 64 14 = -21174774 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1536 :
    sumBlock 26081449 9977 1536 64 14 = 62195105 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1600 :
    sumBlock 26081449 9977 1600 64 14 = -130035953 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1664 :
    sumBlock 26081449 9977 1664 64 14 = 25228387 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1728 :
    sumBlock 26081449 9977 1728 64 14 = -15204776 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1792 :
    sumBlock 26081449 9977 1792 64 14 = -141154976 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1856 :
    sumBlock 26081449 9977 1856 64 14 = -38964364 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1920 :
    sumBlock 26081449 9977 1920 64 14 = -35653577 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_1984 :
    sumBlock 26081449 9977 1984 64 14 = 94931977 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2048 :
    sumBlock 26081449 9977 2048 64 14 = -73510639 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2112 :
    sumBlock 26081449 9977 2112 64 14 = -32609725 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2176 :
    sumBlock 26081449 9977 2176 64 14 = 22841780 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2240 :
    sumBlock 26081449 9977 2240 64 14 = -24721443 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2304 :
    sumBlock 26081449 9977 2304 64 14 = 10016742 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2368 :
    sumBlock 26081449 9977 2368 64 14 = 63217928 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2432 :
    sumBlock 26081449 9977 2432 64 14 = -118621393 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_5107_9977_2496 :
    sumBlock 26081449 9977 2496 57 14 = 30550257 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_5107_9977 :
    (base 5107 9977 : ZMod (5107 ^ 2)) = ((5944548 : ℤ) : ZMod (5107 ^ 2)) := by
  change (powerSum 2553 9977 : ZMod 26081449) = ((5944548 : ℤ) : ZMod 26081449)
  rw [cast_block_add 26081449 9977 2496 57 14 (by decide +kernel), block_5107_9977_2496]
  rw [cast_block_add 26081449 9977 2432 64 14 (by decide +kernel), block_5107_9977_2432]
  rw [cast_block_add 26081449 9977 2368 64 14 (by decide +kernel), block_5107_9977_2368]
  rw [cast_block_add 26081449 9977 2304 64 14 (by decide +kernel), block_5107_9977_2304]
  rw [cast_block_add 26081449 9977 2240 64 14 (by decide +kernel), block_5107_9977_2240]
  rw [cast_block_add 26081449 9977 2176 64 14 (by decide +kernel), block_5107_9977_2176]
  rw [cast_block_add 26081449 9977 2112 64 14 (by decide +kernel), block_5107_9977_2112]
  rw [cast_block_add 26081449 9977 2048 64 14 (by decide +kernel), block_5107_9977_2048]
  rw [cast_block_add 26081449 9977 1984 64 14 (by decide +kernel), block_5107_9977_1984]
  rw [cast_block_add 26081449 9977 1920 64 14 (by decide +kernel), block_5107_9977_1920]
  rw [cast_block_add 26081449 9977 1856 64 14 (by decide +kernel), block_5107_9977_1856]
  rw [cast_block_add 26081449 9977 1792 64 14 (by decide +kernel), block_5107_9977_1792]
  rw [cast_block_add 26081449 9977 1728 64 14 (by decide +kernel), block_5107_9977_1728]
  rw [cast_block_add 26081449 9977 1664 64 14 (by decide +kernel), block_5107_9977_1664]
  rw [cast_block_add 26081449 9977 1600 64 14 (by decide +kernel), block_5107_9977_1600]
  rw [cast_block_add 26081449 9977 1536 64 14 (by decide +kernel), block_5107_9977_1536]
  rw [cast_block_add 26081449 9977 1472 64 14 (by decide +kernel), block_5107_9977_1472]
  rw [cast_block_add 26081449 9977 1408 64 14 (by decide +kernel), block_5107_9977_1408]
  rw [cast_block_add 26081449 9977 1344 64 14 (by decide +kernel), block_5107_9977_1344]
  rw [cast_block_add 26081449 9977 1280 64 14 (by decide +kernel), block_5107_9977_1280]
  rw [cast_block_add 26081449 9977 1216 64 14 (by decide +kernel), block_5107_9977_1216]
  rw [cast_block_add 26081449 9977 1152 64 14 (by decide +kernel), block_5107_9977_1152]
  rw [cast_block_add 26081449 9977 1088 64 14 (by decide +kernel), block_5107_9977_1088]
  rw [cast_block_add 26081449 9977 1024 64 14 (by decide +kernel), block_5107_9977_1024]
  rw [cast_block_add 26081449 9977 960 64 14 (by decide +kernel), block_5107_9977_960]
  rw [cast_block_add 26081449 9977 896 64 14 (by decide +kernel), block_5107_9977_896]
  rw [cast_block_add 26081449 9977 832 64 14 (by decide +kernel), block_5107_9977_832]
  rw [cast_block_add 26081449 9977 768 64 14 (by decide +kernel), block_5107_9977_768]
  rw [cast_block_add 26081449 9977 704 64 14 (by decide +kernel), block_5107_9977_704]
  rw [cast_block_add 26081449 9977 640 64 14 (by decide +kernel), block_5107_9977_640]
  rw [cast_block_add 26081449 9977 576 64 14 (by decide +kernel), block_5107_9977_576]
  rw [cast_block_add 26081449 9977 512 64 14 (by decide +kernel), block_5107_9977_512]
  rw [cast_block_add 26081449 9977 448 64 14 (by decide +kernel), block_5107_9977_448]
  rw [cast_block_add 26081449 9977 384 64 14 (by decide +kernel), block_5107_9977_384]
  rw [cast_block_add 26081449 9977 320 64 14 (by decide +kernel), block_5107_9977_320]
  rw [cast_block_add 26081449 9977 256 64 14 (by decide +kernel), block_5107_9977_256]
  rw [cast_block_add 26081449 9977 192 64 14 (by decide +kernel), block_5107_9977_192]
  rw [cast_block_add 26081449 9977 128 64 14 (by decide +kernel), block_5107_9977_128]
  rw [cast_block_add 26081449 9977 64 64 14 (by decide +kernel), block_5107_9977_64]
  rw [cast_block_add 26081449 9977 0 64 14 (by decide +kernel), block_5107_9977_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

private theorem determinant_5107_4870 :
    intercept 5107 4870 * slope 5107 4871 ≠ intercept 5107 4871 * slope 5107 4870 := by
  have hp : 5107 ≠ 0 := by decide +kernel
  rw [intercept_value hp base_5107_4870, intercept_value hp base_5107_4871,
    slope_value hp base_5107_9976 base_5107_4870,
    slope_value hp base_5107_9977 base_5107_4871]
  decide +kernel

private def checkedPairs : List (ℕ × ℕ) := [(433, 214), (5107, 4870)]

private theorem checked_determinant {p a : ℕ} (h : (p, a) ∈ checkedPairs) :
    intercept p a * slope p (a + 1) ≠ intercept p (a + 1) * slope p a := by
  simp only [checkedPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact determinant_433_214
  · exact determinant_5107_4870

/-- In the finite prime range the two base residues cannot both vanish. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → p < 199 → ∀ a : ℕ, 42 ≤ a → a < p - 1 → Even a →
    ¬ ((base p a : ZMod p) = 0 ∧ (base p (a + 1) : ZMod p) = 0)

/-- Outside the checked pairs, the determinant is nonzero if either slope is nonzero. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 199 ≤ p → ∀ a : ℕ, 102 ≤ a → a < p - 1 → Even a →
    (p, a) ∉ checkedPairs →
    (base p a : ZMod p) = 0 → (base p (a + 1) : ZMod p) = 0 →
    (slope p a ≠ 0 ∨ slope p (a + 1) ≠ 0) →
    intercept p a * slope p (a + 1) ≠ intercept p (a + 1) * slope p a

/-- If both slopes vanish, at least one affine equation has a nonzero constant. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 199 ≤ p → ∀ a : ℕ, 102 ≤ a → a < p - 1 → Even a →
    (base p a : ZMod p) = 0 → (base p (a + 1) : ZMod p) = 0 →
    slope p a = 0 → slope p (a + 1) = 0 →
    intercept p a ≠ 0 ∨ intercept p (a + 1) ≠ 0

/-- The base pair cannot vanish in the finite exponent range. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → ∀ a : ℕ, 42 ≤ a → a ≤ 100 → Even a →
    ¬ ((base p a : ZMod p) = 0 ∧ (base p (a + 1) : ZMod p) = 0)

theorem separation : H1 → H2 → H3 → H4 →
    ∀ p : ℕ, p.Prime → 101 ≤ p → ∀ a : ℕ, 42 ≤ a → a < p - 1 → Even a →
    (base p a : ZMod p) = 0 → (base p (a + 1) : ZMod p) = 0 →
    ∀ j : Fin p, let n := a + j.val * (p - 1)
    ¬ ((base p n : ZMod (p ^ 2)) = 0 ∧ (base p (n + 1) : ZMod (p ^ 2)) = 0) := by
  intro finite regular flat exponents p hp hp101 a ha hab he hx hy j
  dsimp only
  rintro ⟨hfirst, hsecond⟩
  rcases lt_or_ge p 199 with hs | hl
  · exact finite p hp hp101 hs a ha hab he ⟨hx, hy⟩
  by_cases hshort : a ≤ 100
  · exact exponents p hp hp101 a ha hshort he ⟨hx, hy⟩
  have hlong : 102 ≤ a := by
    obtain ⟨k, hk⟩ := he
    omega
  have hfirst := root_equation hp hx hfirst
  rw [show a + j.val * (p - 1) + 1 = a + 1 + j.val * (p - 1) by omega] at hsecond
  have hsecond := root_equation hp hy hsecond
  have hdet := no_common_root hfirst hsecond
  by_cases hknown : (p, a) ∈ checkedPairs
  · exact checked_determinant hknown hdet
  · by_cases hu : slope p a = 0
    · by_cases hv : slope p (a + 1) = 0
      · have hn := flat p hp hl a hlong hab he hx hy hu hv
        rw [hu, mul_zero, add_zero] at hfirst
        rw [hv, mul_zero, add_zero] at hsecond
        exact hn.elim (fun h => h hfirst) (fun h => h hsecond)
      · exact regular p hp hl a hlong hab he hknown hx hy (Or.inr hv) hdet
    · exact regular p hp hl a hlong hab he hknown hx hy (Or.inl hu) hdet

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1.H3 := by
  intro finite regular flat exponents p hp hp101 a ha hab he hx hy j
  have hx' : (base p a : ZMod p) = 0 := by
    rw [base, cast_powerSum]
    with_unfolding_all exact hx
  have hy' : (base p (a + 1) : ZMod p) = 0 := by
    rw [base, cast_powerSum]
    with_unfolding_all exact hy
  have separated := separation finite regular flat exponents p hp hp101 a ha hab he hx' hy' j
  simp only [base, cast_powerSum] at separated
  with_unfolding_all exact separated

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1
