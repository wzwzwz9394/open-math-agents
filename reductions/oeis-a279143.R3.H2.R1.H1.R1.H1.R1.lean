import OMAReductions.R_oeis_a279143_R3_H2_R1_H1_R1

-- Reduction oeis-a279143.R3.H2.R1.H1.R1.H1.R1 of step oeis-a279143.R3.H2.R1.H1.R1.H1
-- Credit: @LiamQuatrevaux
--
-- Reduces H1 to two spatial slices of the row-10 apex condition (vavo note
-- #2800903).  A finite 6-phase / 48-column table on the induction region is
-- checked in the kernel, together with a finite seed preview up to t=31 and
-- the period-16 edge certificate of R3.

namespace OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H1_R1
open OMA.R_oeis_a279143_R3
open OMA.S_oeis_a279143

-- generated preview masks (32x32, bit 32*x+y)
private def pvMask : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000200000000
  | 2 => 0x10000000000000005
  | 3 => 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000e0000000c0000000a00000000
  | 4 => 0x100000000000000010000000000000015
  | 5 => 0x3f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003f0000003e0000003c0000003e0000003c0000002a00000000
  | 6 => 0x1000000000000000500000002000000110000000800000055
  | 7 => 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000fe000000fc000000fa000000f0000000e8000000c4000000a200000000
  | 8 => 0x1000000000000000100000000000000050000000300000011000000080000015d
  | 9 => 0x3ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003fe000003fc000003fe000003fc000003fa000003f1000003ea000003c5000002aa00000014
  | 10 => 0x100000000000000050000000200000001000000000000000400000000000001100000008000000541
  | 11 => 0xfff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000ffe00000ffc00000ffa00000ff000000ff800000ffc00000ffa00000ff100000eeb00000c4700000a2e0000001c
  | 12 => 0x10000000000000001000000000000001500000003000000050000000000000105000000000000015100000080000015d5
  | 13 => 0x3fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003fff00003ffe00003ffc00003ffe00003ffc00003fea00003fc100003fea00003ff100003efa00003c7000003eaa00003c0400002aaa00000140
  | 14 => 0x10000000000000005000000020000001100000008000000540000000000000104000000080000050500000220000011510000080000005415
  | 15 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000fffe0000fffc0000fffa0000fff00000ffe80000ffc40000ffa20000ff010000feab0000fc710000fae20000f0500000e88a0000c4040000a2aa000001c0
  | 16 => 0x100000000000000010000000000000005000000030000001100000008000000550000002200000115000000880000054500000220000011510000088000015d55
  | 17 => 0x3ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003ffff0003fffe0003fffc0003fffe0003fffc0003fffa0003fff10003ffea0003ffc50003ffa20003ff000003fe880003fc400003fa220003f0100003e88a0003c4040002aa2a00001400
  | 18 => 0x10000000000000005000000020000000100000000000000040000000000000010000000080000005500000023000001150000008800000545000002200001115100008080000541d5
  | 19 => 0xfffff000fffff000fffff000fffff000fffff000fffff000fffff000fffff000fffff000fffff000fffff000fffff000ffffe000ffffc000ffffa000ffff0000ffff8000ffffc000ffffa000ffff1000fffeb000fffc7000fffa2000fff01000ffe8a000ffc41000ffa22000ff010000ee88a000c4404000a2eaa00001d40
  | 20 => 0x1000000000000000100000000000000150000000300000005000000000000000500000000000000150000000a00000054000000200000011400000088000105450000022000015551000082000015d415
  | 21 => 0x3fffff003fffff003fffff003fffff003fffff003fffff003fffff003fffff003fffff003fffff003ffffe003ffffc003ffffe003ffffc003fffea003fffc1003fffea003ffff1003ffffa003ffff0003fffea003fffc0003fffa0003fff01003ffe8b003ffc41003efa22003c7010003ea88a003c0004002aa8aa000141c0
  | 22 => 0x10000000000000005000000020000001100000008000000540000000000000004000000080000000500000000000000150000000e000000550000002200010115000000880005054500022220001157510008028000541555
  | 23 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00fffffe00fffffc00fffffa00fffff000ffffe800ffffc400ffffa200ffff0100ffffab00fffff100ffffe200fffff000ffffea00ffffc400ffffaa00ffff0400fefe8800fc7c4000fafa2200f0501000e88a8a00c4050400a2aa2a0001c000
  | 24 => 0x10000000000000001000000000000000500000003000000110000000800000155000000220000005500000028000000150000000000000011000000000001005100000023000141150000a08800055545000220200011505100088080015d55d5
  | 25 => 0x3ffffff03ffffff03ffffff03ffffff03ffffff03ffffff03fffffe03fffffc03fffffe03fffffc03fffffa03fffff103ffffea03ffffc503fffea203fffc0003fffe8803ffff0003ffff8203ffffc003ffffea03ffffc403feffae03fc7f0503febe8a03fc1c4103fa0a2203f0001003e88a8a03c4070402aa2aaa00140140
  | 26 => 0x1000000000000000500000002000000010000000000000004000000000000011000000088000005550000002300000075000000380000001500000020000100150000000a0005005400020020000141140000e888000575450002222001115551008082000541d415
  | 27 => 0xfffffff0fffffff0fffffff0fffffff0ffffffe0ffffffc0ffffffa0ffffff00ffffff80ffffffc0ffffffa0ffffff10ffffeeb0ffffc470ffffa220ffff0010ffffaaa0fffff410fffff8a0fffffd00ffeff8a0ffc7fc00ffaffa00ff07f010ff8be8b0ffc54410ffa82220ff010100ee8a88a0c4400040a2ea8aa001d41c0
  | 28 => 0x1000000000000000100000000000000150000000300000005000000000000010500000000000001550000008a0000155400000200000004140000002000010045000000a0000140550000800e001500550002082200051515000028880105454500020220015557510082028015d41555
  | 29 => 0x3fffffff3fffffff3ffffffe3ffffffc3ffffffe3ffffffc3fffffea3fffffc13fffffea3ffffff13ffffefa3ffffc703ffffeaa3ffffc003fffea203fffc0013fffe8ab3ffff1c13ffefb8a3ffc7f103ffebe0a3ffc1f043fea3faa3fc077043fe8e2883ff040403efa82223c7010103ea8aa8a3c0005042aa8aa2a0141c000
  | 30 => 0x10000000000000005000000020000001100000008000000540000000000000104000000080000050500000220000011550000088e0000555500000282000104550000002000050445000202e000115051000888800055005100028a2301055d150008288805054545022200201157505108028080541555d5
  | 31 => 0xfffffffefffffffcfffffffafffffff0ffffffe8ffffffc4ffffffa2ffffff01fffffeabfffffc71fffffae2fffff050ffffe88affffc404ffffa22affff0004fffea828fffc7100fffafb8afff07150ffe8a8aaffc40544ffa2222eff007505fea8288afc701441fae28a22f0501010e88aaa8ac4050704a2aa2aaa01c00140
  | _ => 0

-- generated model masks (56 cols, bit col)
private def tabMask : ℕ → ℕ → ℕ
  | 0, 0 => 0x1555d41555d4d5
  | 0, 1 => 0x2808202808280
  | 0, 2 => 0x57505557505551
  | 0, 3 => 0x2200222002220
  | 0, 4 => 0x45454545454545
  | 0, 5 => 0x20882088208888
  | 0, 6 => 0x45154515451415
  | 0, 7 => 0xa2382228a2023
  | 0, 8 => 0x40555055405451
  | 0, 9 => 0x28880a88288880
  | 0, 10 => 0x10514451105151
  | 1, 0 => 0xc00141c0014140
  | 1, 1 => 0xaa2aa8aa2aa8aa
  | 1, 2 => 0x5070005070004
  | 1, 3 => 0xaa8aa88aaa888a
  | 1, 4 => 0x10101010101010
  | 1, 5 => 0x8a228a228a2222
  | 1, 6 => 0x10411040104141
  | 1, 7 => 0xa08aa888208b8a
  | 1, 8 => 0x15010500150105
  | 1, 9 => 0x8222a02282222e
  | 1, 10 => 0x45041104450404
  | 2, 0 => 0x55d41555d41515
  | 2, 1 => 0x80820280820200
  | 2, 2 => 0x50555750555751
  | 2, 3 => 0x220220022220
  | 2, 4 => 0x45454545454545
  | 2, 5 => 0x20882088208888
  | 2, 6 => 0x45144515451514
  | 2, 7 => 0x8a2002238a2220
  | 2, 8 => 0x40545055405554
  | 2, 9 => 0x28880a8828888a
  | 2, 10 => 0x10514451105155
  | 3, 0 => 0x141c00141c0c0
  | 3, 1 => 0x2aa8aa2aa8aaaa
  | 3, 2 => 0x7000507000504
  | 3, 3 => 0xaa88aa8aa88a8a
  | 3, 4 => 0x10101010101010
  | 3, 5 => 0x8a228a228a2222
  | 3, 6 => 0x10411041104041
  | 3, 7 => 0x208ba88aa0888b
  | 3, 8 => 0x15010501150001
  | 3, 9 => 0x8222a022822220
  | 3, 10 => 0x45041104450400
  | 4, 0 => 0xd41555d4155555
  | 4, 1 => 0x82028082028080
  | 4, 2 => 0x55575055575051
  | 4, 3 => 0x2220022022020
  | 4, 4 => 0x45454545454545
  | 4, 5 => 0x20882088208888
  | 4, 6 => 0x45154514451515
  | 4, 7 => 0x8a2282200a2322
  | 4, 8 => 0x40555054405555
  | 4, 9 => 0x28880a8828888e
  | 4, 10 => 0x10514451105155
  | 5, 0 => 0x41c00141c00100
  | 5, 1 => 0xa8aa2aa8aa2a2a
  | 5, 2 => 0x50700050704
  | 5, 3 => 0xa88aaa88aa8a8a
  | 5, 4 => 0x10101010101010
  | 5, 5 => 0x8a228a228a2222
  | 5, 6 => 0x10401041104140
  | 5, 7 => 0xa088288ba08a88
  | 5, 8 => 0x15000501150104
  | 5, 9 => 0x8222a02282222a
  | 5, 10 => 0x45041104450404
  | _, _ => 0


private def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
    (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

private lemma cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

private lemma seed_abs (t : ℕ) (x y : ℤ) : cell 137 t |x| |y| = cell 137 t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hx,hy,mirrorX,mirrorY]

private def preview (t : ℕ) (x y : ℤ) : Bool :=
  if t=0 then decide (x=0 ∧ y=0)
  else if (t:ℤ) < |x|+|y| then decide (t%2=1)
  else (pvMask t).testBit (32*x.natAbs+y.natAbs)

private lemma preview_abs (t : ℕ) (x y : ℤ) : preview t |x| |y| = preview t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [preview,abs_of_nonneg,abs_of_nonpos,hx,hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma preview_checked :
    ∀ (t : Fin 31) (i : Fin 32) (j : Fin 32),
      i.val + j.val ≤ t.val + 1 →
      step (preview t.val) (i:ℤ) (j:ℤ) = preview (t.val+1) (i:ℤ) (j:ℤ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma cell_preview31 (t : ℕ) (ht : t ≤ 31) : cell 137 t = preview t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    rw [← seed_abs (t+1) x y,← preview_abs (t+1) x y]
    by_cases h : ((t+1:ℕ):ℤ) < |x|+|y|
    · rw [outside (t+1) _ _ (by simpa only [abs_abs] using h)]
      simp only [preview,Nat.succ_ne_zero,if_false,abs_abs,h,if_true]
    · have hsum : x.natAbs + y.natAbs ≤ t+1 := by
        have hx := Int.natCast_natAbs x
        have hy := Int.natCast_natAbs y
        omega
      have hx : x.natAbs < 32 := by omega
      have hy : y.natAbs < 32 := by omega
      rw [cell_step,ih (by omega)]
      simpa only [Int.natCast_natAbs] using
        preview_checked ⟨t,by omega⟩ ⟨x.natAbs,hx⟩ ⟨y.natAbs,hy⟩ hsum

private def regB (a b : ℕ) : Bool :=
  if b > a then false
  else if b > 10 then false
  else if a < 8 then true
  else if b ≤ 2 then true
  else if b = 3 then decide (a % 8 ≠ 5)
  else if b = 4 then decide (a % 8 = 7 ∨ a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3)
  else if b = 5 then decide (a % 8 ≤ 2)
  else
    let d := if a % 16 < 5 then 5 - a % 16 else a % 16 - 5
    decide (8 - b ≤ d ∧ d ≤ 10 - b)

private def canonA (x y : ℤ) : ℕ := max x.natAbs y.natAbs
private def canonB (x y : ℤ) : ℕ := min x.natAbs y.natAbs

private def RegZ (x y : ℤ) : Prop := regB (canonA x y) (canonB x y) = true

private def tabVal (q y : ℕ) (x : ℤ) : Bool :=
  (tabMask q y).testBit (if x.natAbs < 8 then x.natAbs else 8 + x.natAbs % 48)

private def modelQ (q : ℕ) (x y : ℤ) : Bool :=
  let X := x.natAbs
  let Y := y.natAbs
  if Y ≤ X then tabVal q Y X else tabVal q X Y

private def model (t : ℕ) (x y : ℤ) : Bool := modelQ (t % 6) x y

private def knownVal (q : ℕ) (x y : ℤ) : Option Bool :=
  if regB (canonA x y) (canonB x y) then some (modelQ q x y) else none

private inductive LCert where
  | oddFalse (dx dy : ℤ)
  | oddTrue
  | evenBirth
  | evenXor
  deriving DecidableEq

private def lcert (a b q : ℕ) : Option LCert :=
  let X : ℤ := a
  let Y : ℤ := b
  let qp := (q + 5) % 6
  let T := tabVal q b X
  let v0 := knownVal qp (X - 1) Y
  let v1 := knownVal qp (X + 1) Y
  let v2 := knownVal qp X (Y + 1)
  let v3 := knownVal qp X (Y - 1)
  if (a + b) % 2 = 1 then
    if T then
      if v0 = some false ∧ v1 = some false ∧ v2 = some false ∧ v3 = some false
      then some LCert.oddTrue else none
    else
      if v0 = some true then some (LCert.oddFalse (-1) 0)
      else if v1 = some true then some (LCert.oddFalse 1 0)
      else if v2 = some true then some (LCert.oddFalse 0 1)
      else if v3 = some true then some (LCert.oddFalse 0 (-1))
      else none
  else
    let own := knownVal qp X Y
    if own = some false then
      if T then some LCert.evenBirth else none
    else if own = some true ∧ v0.isSome = true ∧ v1.isSome = true ∧
        v2.isSome = true ∧ v3.isSome = true ∧
        ((v0.getD false ^^ v1.getD false ^^ v2.getD false ^^ v3.getD false) = T) then
      some LCert.evenXor
    else none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma lcert_small_checked :
    ∀ (a : Fin 15) (b : Fin 11) (q : Fin 6),
      regB a.val b.val = true →
      (if b.val = 10 ∧ a.val % 16 = 5 ∧ q.val % 2 = 1 then true
       else (lcert a.val b.val q.val).isSome = true) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma lcert_large_checked :
    ∀ (r : Fin 48) (b : Fin 11) (q : Fin 6),
      regB (r.val + 480) b.val = true →
      (if b.val = 10 ∧ (r.val + 480) % 16 = 5 ∧ q.val % 2 = 1 then true
       else (lcert (r.val + 480) b.val q.val).isSome = true) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma apex_table_zero :
    ∀ (q : Fin 6) (r : Fin 48), q.val % 2 = 1 → (r.val + 480) % 16 = 5 →
      (tabMask q.val 10).testBit (8 + r.val) = false := by
  decide +kernel


private lemma regB_le {a b : ℕ} (h : regB a b = true) : b ≤ a := by
  by_contra hlt
  have : b > a := by omega
  simp [regB, this] at h

private lemma regB_le10 {a b : ℕ} (h : regB a b = true) : b ≤ 10 := by
  by_contra hlt
  have hba := regB_le h
  have : b > 10 := by omega
  have hba' : ¬ b > a := by omega
  simp [regB, hba', this] at h

private lemma natAbs_le_of_abs (z : ℤ) (n : ℕ) (h : |z| ≤ (n:ℤ)) : z.natAbs ≤ n := by
  have hz := Int.natCast_natAbs z
  omega

private lemma natAbs_abs_eq (x : ℤ) : (|x|).natAbs = x.natAbs := by
  rcases le_total 0 x with hx | hx
  · simp [abs_of_nonneg hx]
  · simp [abs_of_nonpos hx]

private lemma natAbs_cast_add48 (x : ℕ) : (((x:ℕ):ℤ)+48).natAbs = x+48 := by
  rw [show ((x:ℤ)+48) = ((x+48:ℕ):ℤ) by push_cast; ring, Int.natAbs_natCast]

private lemma regB_add48 (a b : ℕ) (ha : 8 ≤ a) (hb : b ≤ a) :
    regB (a+48) b = regB a b := by
  have h1 : ¬ (b > a+48) := by omega
  have h2 : ¬ (b > a) := by omega
  have h3 : ¬ (a+48 < 8) := by omega
  have h4 : ¬ (a < 8) := by omega
  have h8 : (a+48) % 8 = a % 8 := by omega
  have h16 : (a+48) % 16 = a % 16 := by omega
  simp [regB, h1, h2, h3, h4, h8, h16]

private lemma tabVal_add48 (q y : ℕ) (x : ℕ) (hx : 8 ≤ x) :
    tabVal q y ((x+48 : ℕ) : ℤ) = tabVal q y (x : ℤ) := by
  have h1 : ((((x+48 : ℕ) : ℤ))).natAbs = x+48 := by
    rw [show (((x+48:ℕ):ℤ)) = (x:ℤ)+48 by push_cast; ring]
    exact natAbs_cast_add48 x
  have h2 : (x : ℤ).natAbs = x := by simp
  have h3 : ¬ (x+48 < 8) := by omega
  have h4 : ¬ (x < 8) := by omega
  have hmod : (x+48) % 48 = x % 48 := by omega
  unfold tabVal
  rw [h1,h2]
  simp [h3,h4,hmod]

private lemma tabVal_shift48 (q y : ℕ) (z : ℤ) (hz : 8 ≤ z) :
    tabVal q y (z+48) = tabVal q y z := by
  have hz0 : 0 ≤ z := by omega
  have hzN : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hzN8 : 8 ≤ z.toNat := by omega
  rw [← hzN]
  have hadd : ((z.toNat : ℕ) : ℤ) + 48 = ((z.toNat + 48 : ℕ) : ℤ) := by push_cast; ring
  rw [hadd]
  exact tabVal_add48 q y z.toNat hzN8

private lemma modelQ_swap (q : ℕ) (x y : ℤ) : modelQ q x y = modelQ q y x := by
  unfold modelQ
  dsimp only
  by_cases h : y.natAbs ≤ x.natAbs
  · by_cases h2 : x.natAbs ≤ y.natAbs
    · have he : x.natAbs = y.natAbs := le_antisymm h2 h
      simp [h,h2,he]
    · simp [h,h2]
  · have h2 : x.natAbs ≤ y.natAbs := Nat.le_of_lt (Nat.lt_of_not_le h)
    simp [h,h2]

private lemma canonA_eq_max (x y : ℤ) : (canonA x y : ℤ) = max |x| |y| := by
  unfold canonA
  rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]

private lemma canonB_eq_min (x y : ℤ) : (canonB x y : ℤ) = min |x| |y| := by
  unfold canonB
  rw [Nat.cast_min, Int.natCast_natAbs, Int.natCast_natAbs]

private lemma natAbs_max_abs (x y : ℤ) : (max |x| |y|).natAbs = max x.natAbs y.natAbs := by
  have hc := canonA_eq_max x y
  unfold canonA at hc
  rw [← hc, Int.natAbs_natCast]

private lemma natAbs_min_abs (x y : ℤ) : (min |x| |y|).natAbs = min x.natAbs y.natAbs := by
  have hc := canonB_eq_min x y
  unfold canonB at hc
  rw [← hc, Int.natAbs_natCast]

private lemma cell_canon (t : ℕ) (x y : ℤ) :
    cell 137 t x y = cell 137 t (canonA x y : ℤ) (canonB x y : ℤ) := by
  rw [canonA_eq_max, canonB_eq_min, ← seed_abs t x y]
  rcases le_total |y| |x| with h | h
  · have hmax : max |x| |y| = |x| := by omega
    have hmin : min |x| |y| = |y| := by omega
    rw [hmax,hmin]
  · have hmax : max |x| |y| = |y| := by omega
    have hmin : min |x| |y| = |x| := by omega
    rw [hmax,hmin,swap t |x| |y|]

private lemma model_abs (t : ℕ) (x y : ℤ) : model t |x| |y| = model t x y := by
  simp [model, modelQ, natAbs_abs_eq]

private lemma model_canon (t : ℕ) (x y : ℤ) :
    model t x y = model t (canonA x y : ℤ) (canonB x y : ℤ) := by
  rw [canonA_eq_max, canonB_eq_min, ← model_abs t x y]
  unfold model
  simp only [modelQ, natAbs_abs_eq, natAbs_max_abs, natAbs_min_abs]
  rcases le_total y.natAbs x.natAbs with h | h
  · have hmax : max x.natAbs y.natAbs = x.natAbs := by omega
    have hmin : min x.natAbs y.natAbs = y.natAbs := by omega
    rw [hmax,hmin]
  · have hmax : max x.natAbs y.natAbs = y.natAbs := by omega
    have hmin : min x.natAbs y.natAbs = x.natAbs := by omega
    rw [hmax,hmin]
    exact modelQ_swap (t % 6) x.natAbs y.natAbs

private lemma knownVal_some {q : ℕ} {x y : ℤ} {v : Bool}
    (h : knownVal q x y = some v) : RegZ x y ∧ modelQ q x y = v := by
  unfold knownVal at h
  by_cases hr : regB (canonA x y) (canonB x y) = true
  · rw [if_pos hr] at h
    exact ⟨hr, Option.some.inj h⟩
  · rw [if_neg hr] at h
    exact absurd h (by simp)

private lemma knownVal_shift_x (q : ℕ) (x : ℕ) (py : ℤ)
    (hx : 8 ≤ x) (hpy : py.natAbs ≤ x) :
    knownVal q ((x+48 : ℕ) : ℤ) py = knownVal q (x : ℤ) py := by
  have hc48 : (((x+48 : ℕ) : ℤ)).natAbs = x+48 := by
    rw [show (((x+48:ℕ):ℤ)) = (x:ℤ)+48 by push_cast; ring]
    exact natAbs_cast_add48 x
  have hA48 : canonA ((x+48 : ℕ) : ℤ) py = x+48 := by
    unfold canonA
    rw [hc48]
    omega
  have hB48 : canonB ((x+48 : ℕ) : ℤ) py = py.natAbs := by
    unfold canonB
    rw [hc48]
    omega
  have hA : canonA (x : ℤ) py = x := by
    unfold canonA
    have hc : (x : ℤ).natAbs = x := by simp
    rw [hc]
    omega
  have hB : canonB (x : ℤ) py = py.natAbs := by
    unfold canonB
    have hc : (x : ℤ).natAbs = x := by simp
    rw [hc]
    omega
  have hreg : regB (x+48) py.natAbs = regB x py.natAbs := regB_add48 x py.natAbs hx hpy
  have hmod48 : modelQ q ((x+48 : ℕ) : ℤ) py = tabVal q py.natAbs ((x+48 : ℕ) : ℤ) := by
    unfold modelQ
    rw [hc48]
    exact if_pos (by omega : py.natAbs ≤ x+48)
  have hmod : modelQ q (x : ℤ) py = tabVal q py.natAbs (x : ℤ) := by
    unfold modelQ
    have hc : (x : ℤ).natAbs = x := by simp
    rw [hc]
    exact if_pos hpy
  unfold knownVal
  rw [hA48,hB48,hA,hB,hreg,hmod48,hmod,tabVal_add48 q py.natAbs x hx]

private lemma int_abs_le_eleven (b : ℕ) (hb : b ≤ 10) :
    |(b : ℤ)| ≤ 11 ∧ |(b : ℤ) + 1| ≤ 11 ∧ |(b : ℤ) - 1| ≤ 11 := by
  have hb0 : 0 ≤ (b : ℤ) := by exact_mod_cast Nat.zero_le b
  have hb10 : (b : ℤ) ≤ 10 := by exact_mod_cast hb
  constructor
  · rw [abs_of_nonneg hb0]; omega
  constructor
  · rw [abs_of_nonneg (by omega : 0 ≤ (b : ℤ) + 1)]; omega
  · rw [abs_le]; constructor <;> omega

private lemma lcert_add48 (a b q : ℕ) (ha : 15 ≤ a) (hb10 : b ≤ 10) :
    lcert (a+48) b q = lcert a b q := by
  let qp := (q+5) % 6
  have hba : b ≤ a := by omega
  have hpar : ((a+48) + b) % 2 = (a+b) % 2 := by omega
  have htab : tabVal q b (((a+48 : ℕ) : ℤ)) = tabVal q b (a : ℤ) :=
    tabVal_add48 q b a (by omega)
  have h0 : knownVal qp (((a+48 : ℕ) : ℤ) - 1) (b : ℤ) =
      knownVal qp ((a : ℤ) - 1) (b : ℤ) := by
    have hx : 8 ≤ a-1 := by omega
    have hpy : (b : ℤ).natAbs ≤ a-1 := by simp; omega
    have e1 : (((a+48 : ℕ) : ℤ) - 1) = (((a-1)+48 : ℕ) : ℤ) := by omega
    have e2 : ((a : ℤ) - 1) = ((a-1 : ℕ) : ℤ) := by omega
    rw [e1,e2]
    exact knownVal_shift_x qp (a-1) (b : ℤ) hx hpy
  have h1 : knownVal qp (((a+48 : ℕ) : ℤ) + 1) (b : ℤ) =
      knownVal qp ((a : ℤ) + 1) (b : ℤ) := by
    have hx : 8 ≤ a+1 := by omega
    have hpy : (b : ℤ).natAbs ≤ a+1 := by simp; omega
    have e1 : (((a+48 : ℕ) : ℤ) + 1) = (((a+1)+48 : ℕ) : ℤ) := by omega
    have e2 : ((a : ℤ) + 1) = ((a+1 : ℕ) : ℤ) := by omega
    rw [e1,e2]
    exact knownVal_shift_x qp (a+1) (b : ℤ) hx hpy
  have h2 : knownVal qp ((a+48 : ℕ) : ℤ) ((b : ℤ) + 1) =
      knownVal qp (a : ℤ) ((b : ℤ) + 1) := by
    have hx : 8 ≤ a := by omega
    have hpx : |(b : ℤ) + 1| ≤ (a : ℤ) := by
      have hb : (b : ℤ) ≤ a := by exact_mod_cast hba
      have hb1 := int_abs_le_eleven b hb10
      omega
    have hpy : ((b : ℤ) + 1).natAbs ≤ a := natAbs_le_of_abs _ _ hpx
    exact knownVal_shift_x qp a ((b : ℤ) + 1) hx hpy
  have h3 : knownVal qp ((a+48 : ℕ) : ℤ) ((b : ℤ) - 1) =
      knownVal qp (a : ℤ) ((b : ℤ) - 1) := by
    have hx : 8 ≤ a := by omega
    have hpx : |(b : ℤ) - 1| ≤ (a : ℤ) := by
      have hb : (b : ℤ) ≤ a := by exact_mod_cast hba
      have hb1 := int_abs_le_eleven b hb10
      omega
    have hpy : ((b : ℤ) - 1).natAbs ≤ a := natAbs_le_of_abs _ _ hpx
    exact knownVal_shift_x qp a ((b : ℤ) - 1) hx hpy
  have h4 : knownVal qp ((a+48 : ℕ) : ℤ) (b : ℤ) =
      knownVal qp (a : ℤ) (b : ℤ) := by
    have hx : 8 ≤ a := by omega
    have hpy : (b : ℤ).natAbs ≤ a := by simp; omega
    exact knownVal_shift_x qp a (b : ℤ) hx hpy
  unfold lcert
  dsimp only
  rw [htab, hpar]
  rw [h0, h1, h2, h3, h4]

private lemma dark_odd_neighbors
    (f : ℤ → ℤ → Bool)
    (h : ∀ x y, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true)
    (x y : ℤ) (hp : (x+y)%2=0) (hc : f x y=false) :
    f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
  have ea := h (x+1) y (by omega)
  have we := h (x-1) y (by omega)
  have no := h x (y+1) (by omega)
  have so := h x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
  grind

private lemma step_odd (t : ℕ) (x y : ℤ) (hp : (x+y)%2=1) :
    cell 137 (t+1) x y =
      !(cell 137 t (x-1) y || cell 137 t (x+1) y ||
        cell 137 t x (y+1) || cell 137 t x (y-1)) := by
  rw [cell_step]
  have hdom := local_rules.1 t x y hp
  cases hc : cell 137 t x y with
  | true =>
      obtain ⟨e,w,n,s⟩ := hdom hc
      simp only [step,hc,e,w,n,s]
      decide
  | false =>
      simp only [step,hc]
      cases cell 137 t (x-1) y <;> cases cell 137 t (x+1) y <;>
        cases cell 137 t x (y+1) <;> cases cell 137 t x (y-1) <;> decide

private lemma step_even (t : ℕ) (x y : ℤ) (hp : (x+y)%2=0) :
    cell 137 (t+1) x y =
      ((!cell 137 t x y) ||
        (cell 137 t (x-1) y ^^ cell 137 t (x+1) y ^^
         cell 137 t x (y+1) ^^ cell 137 t x (y-1))) := by
  rw [cell_step]
  cases hc : cell 137 t x y with
  | false =>
      obtain ⟨e,w,n,s⟩ := dark_odd_neighbors (cell 137 t) (local_rules.1 t) x y hp hc
      simp only [step,hc,e,w,n,s]
      decide
  | true =>
      simp only [step,hc]
      cases cell 137 t (x-1) y <;> cases cell 137 t (x+1) y <;>
        cases cell 137 t x (y+1) <;> cases cell 137 t x (y-1) <;> decide

private lemma canonA_offset_le (a b : ℕ) (hba : b ≤ a) (dx dy : ℤ)
    (hdx : |dx| ≤ 1) (hdy : |dy| ≤ 1) :
    canonA ((a:ℤ)+dx) ((b:ℤ)+dy) ≤ a+1 := by
  have hdx1 : -1 ≤ dx ∧ dx ≤ 1 := abs_le.mp hdx
  have hdy1 : -1 ≤ dy ∧ dy ≤ 1 := abs_le.mp hdy
  unfold canonA
  apply Nat.max_le.mpr
  constructor
  · have ha0 : 0 ≤ (a:ℤ) := by exact_mod_cast Nat.zero_le a
    have h : |(a:ℤ)+dx| ≤ (a:ℤ)+1 := by
      rw [abs_le]
      constructor <;> omega
    exact natAbs_le_of_abs _ _ h
  · have ha : (b:ℤ) ≤ (a:ℤ) := by exact_mod_cast hba
    have ha0 : 0 ≤ (a:ℤ) := by exact_mod_cast Nat.zero_le a
    have h : |(b:ℤ)+dy| ≤ (a:ℤ)+1 := by
      rw [abs_le]
      constructor <;> omega
    exact natAbs_le_of_abs _ _ h

private lemma lcert_oddFalse_inv {a b q : ℕ} {dx dy : ℤ}
    (h : lcert a b q = some (LCert.oddFalse dx dy)) :
    (a+b)%2=1 ∧ tabVal q b (a:ℤ)=false ∧
    knownVal ((q+5)%6) ((a:ℤ)+dx) ((b:ℤ)+dy)=some true ∧
    ((dx = -1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 0) ∨
     (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1)) := by
  unfold lcert at h
  dsimp only at h
  by_cases hpar : (a + b) % 2 = 1
  · by_cases hT : tabVal q b (a : ℤ) = false
    · simp [hpar, hT] at h
      by_cases hv0 : knownVal ((q + 5) % 6) ((a : ℤ) - 1) (b : ℤ) = some true
      · simp only [hv0] at h
        simp only [reduceIte] at h
        cases h
        refine ⟨hpar, hT, hv0, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [hv0] at h
        simp only [reduceIte] at h
        by_cases hv1 : knownVal ((q + 5) % 6) ((a : ℤ) + 1) (b : ℤ) = some true
        · simp only [hv1] at h
          simp only [reduceIte] at h
          cases h
          refine ⟨hpar, hT, hv1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · simp only [hv1] at h
          simp only [reduceIte] at h
          by_cases hv2 : knownVal ((q + 5) % 6) (a : ℤ) ((b : ℤ) + 1) = some true
          · simp only [hv2] at h
            simp only [reduceIte] at h
            cases h
            refine ⟨hpar, hT, hv2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · simp only [hv2] at h
            simp only [reduceIte] at h
            by_cases hv3 : knownVal ((q + 5) % 6) (a : ℤ) ((b : ℤ) - 1) = some true
            · simp only [hv3] at h
              simp only [reduceIte] at h
              cases h
              refine ⟨hpar, hT, hv3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
            · simp only [hv3] at h
              simp only [reduceIte] at h
              contradiction
    · have hTt : tabVal q b (a : ℤ) = true := by
        cases (tabVal q b (a : ℤ)) <;> simp_all
      simp [hpar, hTt] at h
  · simp [hpar] at h
    split_ifs at h
    all_goals cases h

private lemma lcert_oddTrue_inv {a b q : ℕ}
    (h : lcert a b q = some LCert.oddTrue) :
    (a+b)%2=1 ∧ tabVal q b (a:ℤ)=true ∧
    knownVal ((q+5)%6) ((a:ℤ)-1) (b:ℤ)=some false ∧
    knownVal ((q+5)%6) ((a:ℤ)+1) (b:ℤ)=some false ∧
    knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)+1)=some false ∧
    knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)-1)=some false := by
  unfold lcert at h
  dsimp only at h
  split_ifs at h
  all_goals (try (injection h with hdx hdy; subst hdx; subst hdy))
  all_goals (try simp_all)

private lemma lcert_evenBirth_inv {a b q : ℕ}
    (h : lcert a b q = some LCert.evenBirth) :
    (a+b)%2=0 ∧ tabVal q b (a:ℤ)=true ∧
    knownVal ((q+5)%6) (a:ℤ) (b:ℤ)=some false := by
  unfold lcert at h
  dsimp only at h
  split_ifs at h
  all_goals (try (injection h with hdx hdy; subst hdx; subst hdy))
  all_goals (try simp_all)

private lemma lcert_evenXor_inv {a b q : ℕ}
    (h : lcert a b q = some LCert.evenXor) :
    (a+b)%2=0 ∧ knownVal ((q+5)%6) (a:ℤ) (b:ℤ)=some true ∧
    (knownVal ((q+5)%6) ((a:ℤ)-1) (b:ℤ)).isSome = true ∧
    (knownVal ((q+5)%6) ((a:ℤ)+1) (b:ℤ)).isSome = true ∧
    (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)+1)).isSome = true ∧
    (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)-1)).isSome = true ∧
    ((knownVal ((q+5)%6) ((a:ℤ)-1) (b:ℤ)).getD false ^^
     (knownVal ((q+5)%6) ((a:ℤ)+1) (b:ℤ)).getD false ^^
     (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)+1)).getD false ^^
     (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)-1)).getD false) = tabVal q b (a:ℤ) := by
  unfold lcert at h
  dsimp only at h
  split_ifs at h
  all_goals (try (injection h with hdx hdy; subst hdx; subst hdy))
  all_goals (try simp_all)
private lemma lcert_some_of_isSome {a b q : ℕ} (h : (lcert a b q).isSome = true) :
    ∃ c, lcert a b q = some c := by
  cases hc : lcert a b q with
  | none => simp [hc] at h
  | some c => exact ⟨c, rfl⟩

private lemma option_some_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) :
    ∃ x, o = some x := by
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl⟩


private lemma lcert_sound
    (t0 : ℕ) (a b q : ℕ)
    (hq : q = (t0+1) % 6) (hba : b ≤ a)
    (hgood : (lcert a b q).isSome = true)
    (hknown : ∀ (px py : ℤ), RegZ px py → canonA px py ≤ a+1 →
      cell 137 t0 px py = modelQ (t0 % 6) px py)
    : cell 137 (t0+1) (a:ℤ) (b:ℤ) = tabVal q b (a:ℤ) := by
  have hqmod : ((q+5)%6) = t0 % 6 := by omega
  obtain ⟨c,hc⟩ := lcert_some_of_isSome hgood
  have cell_known : ∀ (dx dy : ℤ) (v : Bool),
      |dx| ≤ 1 → |dy| ≤ 1 →
      knownVal ((q+5)%6) ((a:ℤ)+dx) ((b:ℤ)+dy) = some v →
      cell 137 t0 ((a:ℤ)+dx) ((b:ℤ)+dy) = v := by
    intro dx dy v hdx hdy hv
    have hs := knownVal_some hv
    have hbnd := canonA_offset_le a b hba dx dy hdx hdy
    have hcell := hknown _ _ hs.1 hbnd
    rw [hcell, ← hqmod]
    exact hs.2
  cases c with
  | oddFalse dx dy =>
      obtain ⟨hp,hT,hv,hoff⟩ := lcert_oddFalse_inv hc
      rw [step_odd t0 (a:ℤ) (b:ℤ) (by omega), hT]
      rcases hoff with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have hw := cell_known (-1) 0 true (by simp) (by simp) hv
        have hw' : cell 137 t0 ((a:ℤ)-1) (b:ℤ) = true := by simpa [Int.sub_eq_add_neg] using hw
        simp [hw']
      · have hw := cell_known 1 0 true (by simp) (by simp) hv
        have hw' : cell 137 t0 ((a:ℤ)+1) (b:ℤ) = true := by simpa [Int.sub_eq_add_neg] using hw
        simp [hw']
      · have hw := cell_known 0 1 true (by simp) (by simp) hv
        have hw' : cell 137 t0 (a:ℤ) ((b:ℤ)+1) = true := by simpa [Int.sub_eq_add_neg] using hw
        simp [hw']
      · have hw := cell_known 0 (-1) true (by simp) (by simp) hv
        have hw' : cell 137 t0 (a:ℤ) ((b:ℤ)-1) = true := by simpa [Int.sub_eq_add_neg] using hw
        simp [hw']
  | oddTrue =>
      obtain ⟨hp,hT,h0,h1,h2,h3⟩ := lcert_oddTrue_inv hc
      rw [step_odd t0 (a:ℤ) (b:ℤ) (by omega), hT]
      have hw0 : cell 137 t0 ((a:ℤ)-1) (b:ℤ) = false := by
        have h := cell_known (-1) 0 false (by simp) (by simp)
          (by simpa [sub_eq_add_neg] using h0)
        simpa [Int.sub_eq_add_neg] using h
      have hw1 : cell 137 t0 ((a:ℤ)+1) (b:ℤ) = false := by
        have h := cell_known 1 0 false (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using h1)
        simpa [Int.sub_eq_add_neg] using h
      have hw2 : cell 137 t0 (a:ℤ) ((b:ℤ)+1) = false := by
        have h := cell_known 0 1 false (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using h2)
        simpa [Int.sub_eq_add_neg] using h
      have hw3 : cell 137 t0 (a:ℤ) ((b:ℤ)-1) = false := by
        have h := cell_known 0 (-1) false (by simp) (by simp)
          (by simpa [sub_eq_add_neg] using h3)
        simpa [Int.sub_eq_add_neg] using h
      simp [hw0,hw1,hw2,hw3]
  | evenBirth =>
      obtain ⟨hp,hT,hown⟩ := lcert_evenBirth_inv hc
      have hpar : ((a:ℤ)+(b:ℤ))%2=0 := by omega
      have hstep := step_even t0 (a:ℤ) (b:ℤ) hpar
      rw [hstep, hT]
      have hwown : cell 137 t0 (a:ℤ) (b:ℤ) = false := by
        have h := cell_known 0 0 false (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using hown)
        simpa [Int.sub_eq_add_neg] using h
      simp [hwown]
  | evenXor =>
      obtain ⟨hp,hown,hv0,hv1,hv2,hv3,hxor⟩ := lcert_evenXor_inv hc
      have ⟨w0,hw0⟩ := option_some_of_isSome hv0
      have ⟨w1,hw1⟩ := option_some_of_isSome hv1
      have ⟨w2,hw2⟩ := option_some_of_isSome hv2
      have ⟨w3,hw3⟩ := option_some_of_isSome hv3
      have hpar : ((a:ℤ)+(b:ℤ))%2=0 := by omega
      have hstep := step_even t0 (a:ℤ) (b:ℤ) hpar
      rw [hstep]
      have hwown : cell 137 t0 (a:ℤ) (b:ℤ) = true := by
        have h := cell_known 0 0 true (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using hown)
        simpa [Int.sub_eq_add_neg] using h
      have hp0 : cell 137 t0 ((a:ℤ)-1) (b:ℤ) = w0 := by
        have h := cell_known (-1) 0 w0 (by simp) (by simp)
          (by simpa [Int.sub_eq_add_neg] using hw0)
        simpa [Int.sub_eq_add_neg] using h
      have hp1 : cell 137 t0 ((a:ℤ)+1) (b:ℤ) = w1 := by
        have h := cell_known 1 0 w1 (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using hw1)
        simpa [Int.sub_eq_add_neg] using h
      have hp2 : cell 137 t0 (a:ℤ) ((b:ℤ)+1) = w2 := by
        have h := cell_known 0 1 w2 (by simp) (by simp) (by simpa [Int.sub_eq_add_neg] using hw2)
        simpa [Int.sub_eq_add_neg] using h
      have hp3 : cell 137 t0 (a:ℤ) ((b:ℤ)-1) = w3 := by
        have h := cell_known 0 (-1) w3 (by simp) (by simp)
          (by simpa [Int.sub_eq_add_neg] using hw3)
        simpa [Int.sub_eq_add_neg] using h
      rw [hwown,hp0,hp1,hp2,hp3]
      simp only [Bool.not_true, Bool.false_or]
      have hxor' : (w0 ^^ w1 ^^ w2 ^^ w3) = tabVal q b (a:ℤ) := by
        have h0 : (knownVal ((q+5)%6) ((a:ℤ)-1) (b:ℤ)).getD false = w0 := by
          rw [hw0]; rfl
        have h1 : (knownVal ((q+5)%6) ((a:ℤ)+1) (b:ℤ)).getD false = w1 := by
          rw [hw1]; rfl
        have h2 : (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)+1)).getD false = w2 := by
          rw [hw2]; rfl
        have h3 : (knownVal ((q+5)%6) (a:ℤ) ((b:ℤ)-1)).getD false = w3 := by
          rw [hw3]; rfl
        rw [h0,h1,h2,h3] at hxor
        exact hxor
      exact hxor'
private def Apex1 : Prop := ∀ (t : ℕ) (x : ℤ), 21 ≤ x → x % 16 = 5 → t % 2 = 1 →
  x + 16 ≤ (t : ℤ) → (x % 48 = 5 ∨ x % 48 = 21) → cell 137 t x 10 = false

private def Apex2 : Prop := ∀ (t : ℕ) (x : ℤ), 21 ≤ x → x % 16 = 5 → t % 2 = 1 →
  x + 16 ≤ (t : ℤ) → x % 48 = 37 → cell 137 t x 10 = false

private lemma regB_add48_iter (m a b : ℕ) (ha : 8 ≤ a) (hb : b ≤ a) :
    regB (a + 48*m) b = regB a b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : a + 48*(m+1) = (a + 48*m) + 48 := by ring
    rw [heq]
    have h := regB_add48 (a + 48*m) b (by omega) (by omega)
    exact h.trans ih

private lemma regB_period48 (a b : ℕ) (ha : 8 ≤ a) (hba : b ≤ a) (hb10 : b ≤ 10) :
    regB ((a % 48) + 480) b = regB a b := by
  have h1 : ¬ (b > (a % 48) + 480) := by omega
  have h2 : ¬ (b > a) := by omega
  have h3 : ¬ ((a % 48) + 480 < 8) := by omega
  have h4 : ¬ (a < 8) := by omega
  have h8 : ((a % 48) + 480) % 8 = a % 8 := by omega
  have h16 : ((a % 48) + 480) % 16 = a % 16 := by omega
  unfold regB
  simp [h1,h2,h3,h4,h8,h16]

private lemma lcert_add48_iter (m a b q : ℕ) (ha : 15 ≤ a) (hb10 : b ≤ 10) :
    lcert (a + 48*m) b q = lcert a b q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : a + 48*(m+1) = (a + 48*m) + 48 := by ring
    rw [heq]
    have h := lcert_add48 (a + 48*m) b q (by omega) hb10
    exact h.trans ih

private lemma lcert_period_aux (b q : ℕ) (hb10 : b ≤ 10) (a : ℕ) :
    ∀ (_ : 15 ≤ a), lcert a b q = lcert ((a % 48) + 480) b q := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases hsmall : a < 480
    · let m := 10 - a / 48
      have hdiv := Nat.div_add_mod a 48
      have haeq : a + 48*m = (a % 48) + 480 := by
        dsimp [m]; omega
      have h := lcert_add48_iter m a b q ha hb10
      rw [haeq] at h
      exact h.symm
    · by_cases hbig : 528 ≤ a
      · have hprev : lcert a b q = lcert (a-48) b q := by
          have h := lcert_add48 (a-48) b q (by omega) hb10
          have heq : (a-48)+48 = a := by omega
          rw [heq] at h
          exact h
        rw [hprev]
        have hmod : (a-48) % 48 = a % 48 := by omega
        have hi := ih (a-48) (by omega) (by omega)
        rw [hmod] at hi
        exact hi
      · have haeq : (a % 48) + 480 = a := by omega
        rw [haeq]

private lemma tabVal_add48_iter (m q y n : ℕ) (hn : 8 ≤ n) :
    tabVal q y (((n + 48*m : ℕ) : ℤ)) = tabVal q y (n : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : n + 48*(m+1) = (n + 48*m) + 48 := by ring
    have hcast : ((n + 48*(m+1) : ℕ) : ℤ) = (((n + 48*m) + 48 : ℕ) : ℤ) := by rw [heq]
    rw [hcast, tabVal_add48 q y (n + 48*m) (by omega), ih]

private lemma tabVal_period_aux (q y : ℕ) (n : ℕ) :
    ∀ (_ : 8 ≤ n), tabVal q y (n : ℤ) = tabVal q y (((n % 48) + 480 : ℕ) : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < 480
    · let m := 10 - n / 48
      have hdiv := Nat.div_add_mod n 48
      have heq : n + 48*m = (n % 48) + 480 := by
        dsimp [m]; omega
      have h := tabVal_add48_iter m q y n hn
      rw [heq] at h
      exact h.symm
    · by_cases hbig : 528 ≤ n
      · have hprev : tabVal q y (n : ℤ) = tabVal q y ((n-48 : ℕ) : ℤ) := by
          have h := tabVal_add48 q y (n-48) (by omega)
          have heq : ((n-48)+48 : ℕ) = n := by omega
          rw [heq] at h
          exact h
        rw [hprev]
        have hmod : (n-48) % 48 = n % 48 := by omega
        have hi := ih (n-48) (by omega) (by omega)
        rw [hmod] at hi
        exact hi
      · have heq : (n % 48) + 480 = n := by omega
        rw [heq]

private lemma model_add48 (t a b : ℕ) (ha : 8 ≤ a) (hba : b ≤ a) :
    model (t+48) ((a+48 : ℕ) : ℤ) (b : ℤ) = model t (a : ℤ) (b : ℤ) := by
  have hq : (t+48)%6 = t%6 := by omega
  have hA48 : (((a+48 : ℕ) : ℤ)).natAbs = a+48 := by
    rw [show (((a+48:ℕ):ℤ)) = (a:ℤ)+48 by push_cast; ring]
    exact natAbs_cast_add48 a
  have hA : (a : ℤ).natAbs = a := by simp
  have hB : (b : ℤ).natAbs = b := by simp
  unfold model modelQ
  dsimp only
  rw [hq,hA48,hA,hB]
  rw [if_pos (by omega : b ≤ a+48), if_pos hba]
  exact tabVal_add48 (t%6) b a ha

private lemma model_add48_iter (m t a b : ℕ) (ha : 8 ≤ a) (hba : b ≤ a) :
    model (t + 48*m) ((a + 48*m : ℕ) : ℤ) (b : ℤ) = model t (a : ℤ) (b : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht : t + 48*(m+1) = (t + 48*m) + 48 := by ring
    have haeq : a + 48*(m+1) = (a + 48*m) + 48 := by ring
    rw [ht,haeq]
    have h1 := model_add48 (t+48*m) (a+48*m) b (by omega) (by omega)
    exact h1.trans ih

private lemma cell_period_iter (s k : ℕ) (hs : 16 ≤ s) (u : ℤ) (hu : u ≤ 15) (y : ℤ) :
    cell 137 (s + 16*k) (((s + 16*k : ℕ):ℤ) - u) y =
      cell 137 s ((s:ℤ) - u) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnext : s + 16*(k+1) = (s + 16*k) + 16 := by ring
    rw [hnext]
    have hper := edge_certificate.2.2 (s + 16*k) u y (by omega) hu
    rw [hper, ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma edge_small_checked :
    ∀ (t : Fin 18) (u : Fin 2) (b : Fin 11),
      let tt := t.val + 14;
      let uu := u.val + 14;
      let aa := tt - uu;
      uu ≤ tt → b.val ≤ 10 → regB aa b.val = true →
      preview tt (aa : ℤ) (b.val : ℤ) = model tt (aa : ℤ) (b.val : ℤ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma edge_period_checked :
    ∀ (s : Fin 16) (k : Fin 3) (u : Fin 2) (b : Fin 11),
      let ss := s.val + 16;
      let kk := k.val + 1;
      let tt := ss + 16*kk;
      let uu := u.val + 14;
      let aa := tt - uu;
      b.val ≤ 10 → regB aa b.val = true →
      preview ss ((aa - 16*kk : ℕ) : ℤ) (b.val : ℤ) =
        model tt (aa : ℤ) (b.val : ℤ) := by
  decide +kernel

private lemma edge_model_depth (t a b : ℕ) (hreg : regB a b = true)
    (hd14 : a + 14 ≤ t) (hd15 : t ≤ a + 15) :
    cell 137 t (a : ℤ) (b : ℤ) = model t (a : ℤ) (b : ℤ) := by
  have hb10 := regB_le10 hreg
  have hb11 : b < 11 := by omega
  let uN := t - a
  have huN : uN = 14 ∨ uN = 15 := by
    have h1 : (a : ℤ) + 14 ≤ (t : ℤ) := by exact_mod_cast hd14
    have h2 : (t : ℤ) ≤ (a : ℤ) + 15 := by exact_mod_cast hd15
    dsimp [uN]; omega
  have huN15 : uN ≤ 15 := by rcases huN with h | h <;> omega
  by_cases ht31 : t ≤ 31
  · have ha18 : a < 18 := by omega
    have ht14 : 14 ≤ t := by omega
    have ht32 : t < 32 := by omega
    have htt : (t - 14) + 14 = t := by omega
    have haa : (t - 14) + 14 - ((uN - 14) + 14) = a := by dsimp [uN]; omega
    have hcoef : t - ((uN - 14) + 14) = a := by dsimp [uN]; omega
    have hc := edge_small_checked ⟨t - 14, by omega⟩ ⟨uN - 14, by omega⟩ ⟨b, hb11⟩
      (by dsimp; omega) hb10 (by simpa [haa] using hreg)
    have hc' : preview t (a : ℤ) (b : ℤ) = model t (a : ℤ) (b : ℤ) := by
      simpa [htt,hcoef] using hc
    have hpre := cell_preview31 t ht31
    rw [hpre]
    exact hc'
  · have ht32 : 32 ≤ t := by omega
    let s := 16 + (t - 16) % 16
    have hs_div := Nat.div_add_mod (t - 16) 16
    have hs16 : 16 ≤ s := by dsimp [s]; omega
    have hs31 : s ≤ 31 := by dsimp [s]; omega
    let k := (t - s) / 16
    have htk : t = s + 16 * k := by
      dsimp [s, k]
      omega
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at htk
      omega
    let kp := ((k - 1) % 3) + 1
    let m := (k - 1) / 3
    have hdivk := Nat.div_add_mod (k - 1) 3
    have hkp1 : 1 ≤ kp := by dsimp [kp]; omega
    have hkp3 : kp ≤ 3 := by
      have hmod := Nat.mod_lt (k - 1) (by decide : 0 < 3)
      dsimp [kp]; omega
    have hk_eq : k = kp + 3 * m := by
      dsimp [kp, m]
      omega
    let ap := s + 16 * kp - uN
    have hap8 : 8 ≤ ap := by dsimp [ap]; omega
    have hbap : b ≤ ap := by omega
    have ht_decomp : t = s + 16 * kp + 48 * m := by
      rw [htk, hk_eq]
      ring
    have ha_eq : a = ap + 48 * m := by
      dsimp [ap]
      omega
    have hreg_it := regB_add48_iter m ap b hap8 hbap
    have hregp : regB ap b = true := by
      rw [← hreg_it, ← ha_eq]
      exact hreg
    have heq := edge_period_checked ⟨s - 16, by omega⟩ ⟨kp - 1, by omega⟩
      ⟨uN - 14, by omega⟩ ⟨b, hb11⟩ (by omega : b ≤ 10) (by
        have haa : (s - 16) + 16 + 16 * ((kp - 1) + 1) - (((uN - 14) + 14)) = ap := by
          dsimp [ap]; omega
        simpa [haa] using hregp)
    have heq' : preview s ((ap - 16*kp : ℕ) : ℤ) (b : ℤ) =
        model (s + 16*kp) (ap : ℤ) (b : ℤ) := by
      have h1 : (s - 16) + 16 = s := by omega
      have h2 : (kp - 1) + 1 = kp := by omega
      have h3 : (uN - 14) + 14 = uN := by omega
      have haa : (s - 16) + 16 + 16 * ((kp - 1) + 1) - ((uN - 14) + 14) = ap := by
        rw [h1,h2,h3]
      simpa [h1,h2,h3,haa] using heq
    have hcell : cell 137 t (a : ℤ) (b : ℤ) = cell 137 s ((s : ℤ) - (uN : ℤ)) (b : ℤ) := by
      have hper := cell_period_iter s k hs16 (uN : ℤ) (by exact_mod_cast huN15) (b : ℤ)
      have ht' : s + 16*k = t := by omega
      have hcoord : ((t : ℤ) - (uN : ℤ)) = (a : ℤ) := by dsimp [uN]; omega
      rw [ht', hcoord] at hper
      exact hper
    have hs_coord : ((s : ℤ) - (uN : ℤ)) = ((ap - 16*kp : ℕ) : ℤ) := by
      dsimp [ap]; omega
    have hpre_eq : preview s ((s : ℤ) - (uN : ℤ)) (b : ℤ) =
        preview s ((ap - 16*kp : ℕ) : ℤ) (b : ℤ) := by rw [hs_coord]
    have hmodel_shift : model t (a : ℤ) (b : ℤ) =
        model (s + 16*kp) (ap : ℤ) (b : ℤ) := by
      have h := model_add48_iter m (s + 16*kp) ap b hap8 hbap
      have h1 : (s + 16*kp) + 48*m = t := by omega
      have h2 : ap + 48*m = a := by omega
      simpa [h1,h2] using h
    rw [hcell, cell_preview31 s hs31, hpre_eq, hmodel_shift]
    exact heq'

private lemma regB_zero (a : ℕ) : regB a 0 = true := by
  unfold regB
  have h1 : ¬ (0 > a) := by omega
  have h2 : ¬ (0 > 10) := by omega
  simp [h1,h2]

private lemma regB_one (x : ℕ) (hx : 1 ≤ x) : regB x 1 = true := by
  unfold regB
  have h1 : ¬ (1 > x) := by omega
  have h2 : ¬ (1 > 10) := by omega
  simp [h1,h2]

private lemma lcert_good_all (a b q : ℕ) (hq6 : q < 6) (hreg : regB a b = true) :
    (b = 10 ∧ a % 16 = 5 ∧ q % 2 = 1) ∨ (lcert a b q).isSome = true := by
  have hb10 := regB_le10 hreg
  have hba := regB_le hreg
  by_cases ha15 : a < 15
  · have hb11 : b < 11 := by omega
    have hc := lcert_small_checked ⟨a, ha15⟩ ⟨b, hb11⟩ ⟨q, hq6⟩ hreg
    by_cases hap : b = 10 ∧ a % 16 = 5 ∧ q % 2 = 1
    · exact Or.inl hap
    · exact Or.inr (by simpa [hap] using hc)
  · have ha15' : 15 ≤ a := by omega
    let r := a % 48
    have hrlt : r < 48 := Nat.mod_lt _ (by decide)
    have hb11 : b < 11 := by omega
    have hreg0 : regB (r + 480) b = true := by
      have h := regB_period48 a b (by omega) hba hb10
      rw [show (a % 48) + 480 = r + 480 by rfl, h]
      exact hreg
    have hc := lcert_large_checked ⟨r, hrlt⟩ ⟨b, hb11⟩ ⟨q, hq6⟩ hreg0
    have hmod16 : (r + 480) % 16 = a % 16 := by dsimp [r]; omega
    by_cases hap0 : b = 10 ∧ (r + 480) % 16 = 5 ∧ q % 2 = 1
    · refine Or.inl ⟨hap0.1, ?_, hap0.2.2⟩
      rw [← hmod16]
      exact hap0.2.1
    · refine Or.inr ?_
      have hgood0 : (lcert (r + 480) b q).isSome = true := by
        simpa [hap0] using hc
      have hper := lcert_period_aux b q hb10 a ha15'
      rw [hper]
      simpa [r] using hgood0

private lemma model_all (hA1 : Apex1) (hA2 : Apex2) :
    ∀ (t : ℕ) (a b : ℕ), regB a b = true → a + 14 ≤ t →
      cell 137 t (a : ℤ) (b : ℤ) = model t (a : ℤ) (b : ℤ) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a b hreg hd
    by_cases hd15 : t ≤ a + 15
    · exact edge_model_depth t a b hreg hd hd15
    · have hd16 : a + 16 ≤ t := by omega
      have hb10 := regB_le10 hreg
      have hba := regB_le hreg
      let q := t % 6
      have hq6 : q < 6 := Nat.mod_lt _ (by decide)
      have hq' : q = (t - 1 + 1) % 6 := by dsimp [q]; omega
      have hgood_or := lcert_good_all a b q hq6 hreg
      rcases hgood_or with hap | hgood
      · rcases hap with ⟨hb_eq, hmod16, hqodd⟩
        subst b
        have ha21 : 21 ≤ a := by omega
        have ht_odd : t % 2 = 1 := by
          dsimp [q] at hqodd
          omega
        have hx16 : (a : ℤ) + 16 ≤ (t : ℤ) := by exact_mod_cast hd16
        have hmod16Z : (a : ℤ) % 16 = 5 := by omega
        have hrZ : (a : ℤ) % 48 = 5 ∨ (a : ℤ) % 48 = 21 ∨ (a : ℤ) % 48 = 37 := by omega
        have hcell : cell 137 t (a : ℤ) 10 = false := by
          rcases hrZ with h5 | h21 | h37
          · exact hA1 t (a : ℤ) (by omega) hmod16Z ht_odd hx16 (Or.inl h5)
          · exact hA1 t (a : ℤ) (by omega) hmod16Z ht_odd hx16 (Or.inr h21)
          · exact hA2 t (a : ℤ) (by omega) hmod16Z ht_odd hx16 h37
        have hmodel : model t (a : ℤ) 10 = false := by
          let r := a % 48
          have hrlt : r < 48 := Nat.mod_lt _ (by decide)
          have hapex0 : (r + 480) % 16 = 5 := by dsimp [r]; omega
          have htab0 : (tabMask q 10).testBit (8 + r) = false := by
            have hc := apex_table_zero ⟨q, hq6⟩ ⟨r, hrlt⟩ hqodd hapex0
            simpa using hc
          have htab_a : tabVal q 10 (a : ℤ) = false := by
            unfold tabVal
            have hna : (a : ℤ).natAbs = a := by simp
            rw [hna]
            have hnot : ¬ a < 8 := by omega
            rw [if_neg hnot]
            have hmodr : a % 48 = r := rfl
            rw [hmodr]
            exact htab0
          have hmodel_eq : model t (a : ℤ) 10 = tabVal q 10 (a : ℤ) := by
            unfold model modelQ
            simp [q, hba]
          rw [hmodel_eq, htab_a]
        change cell 137 t (a : ℤ) (10 : ℤ) = model t (a : ℤ) (10 : ℤ)
        rw [hcell, hmodel]
      · have hknown : ∀ (px py : ℤ), RegZ px py → canonA px py ≤ a + 1 →
            cell 137 (t - 1) px py = modelQ ((t - 1) % 6) px py := by
          intro px py hregz hbnd
          have hdepth : canonA px py + 14 ≤ t - 1 := by omega
          have hcell := ih (t - 1) (by omega) (canonA px py) (canonB px py) hregz hdepth
          calc cell 137 (t - 1) px py
              = cell 137 (t - 1) (canonA px py : ℤ) (canonB px py : ℤ) :=
                cell_canon (t - 1) px py
            _ = model (t - 1) (canonA px py : ℤ) (canonB px py : ℤ) := hcell
            _ = model (t - 1) px py := (model_canon (t - 1) px py).symm
            _ = modelQ ((t - 1) % 6) px py := rfl
        have hcell := lcert_sound (t - 1) a b q hq' hba hgood hknown
        have hcell' : cell 137 t (a : ℤ) (b : ℤ) = tabVal q b (a : ℤ) := by
          have ht : t - 1 + 1 = t := by omega
          simpa [ht] using hcell
        rw [hcell']
        have hmodel_eq : model t (a : ℤ) (b : ℤ) = tabVal q b (a : ℤ) := by
          unfold model modelQ
          simp [q, hba]
        exact hmodel_eq.symm

private lemma row1_table_small_checked :
    ∀ (x : Fin 8) (q : Fin 6),
      x.val % 2 = 1 → x.val % 8 ≠ 7 →
      tabVal q.val 1 (x.val : ℤ) =
        tabVal ((q.val + 5) % 6) 0 (((x.val - 1 : ℕ) : ℤ)) := by
  decide +kernel

private lemma row1_table_large_checked :
    ∀ (r : Fin 48) (q : Fin 6),
      r.val % 2 = 1 → r.val % 8 ≠ 7 →
      tabVal q.val 1 (((r.val + 480 : ℕ) : ℤ)) =
        tabVal ((q.val + 5) % 6) 0 ((((r.val - 1) + 480 : ℕ) : ℤ)) := by
  decide +kernel

private lemma table_row1_step (x q : ℕ) (hq6 : q < 6)
    (hx2 : x % 2 = 1) (hx8 : x % 8 ≠ 7) :
    tabVal q 1 (x : ℤ) = tabVal ((q + 5) % 6) 0 (((x - 1 : ℕ) : ℤ)) := by
  by_cases hxlt : x < 8
  · have hc := row1_table_small_checked ⟨x, hxlt⟩ ⟨q, hq6⟩ hx2 hx8
    simpa using hc
  · have hxge : 8 ≤ x := by omega
    have hxm1_8 : 8 ≤ x - 1 := by omega
    let r := x % 48
    have hrlt : r < 48 := Nat.mod_lt _ (by decide)
    have hr2 : r % 2 = 1 := by dsimp [r]; omega
    have hr8 : r % 8 ≠ 7 := by dsimp [r]; omega
    have hrpos : 1 ≤ r := by omega
    have hc := row1_table_large_checked ⟨r, hrlt⟩ ⟨q, hq6⟩ hr2 hr8
    have hL := tabVal_period_aux q 1 x hxge
    have hR := tabVal_period_aux ((q + 5) % 6) 0 (x - 1) hxm1_8
    have hmodm : (x - 1) % 48 = r - 1 := by dsimp [r]; omega
    calc tabVal q 1 (x : ℤ)
        = tabVal q 1 (((x % 48) + 480 : ℕ) : ℤ) := hL
      _ = tabVal q 1 (((r + 480 : ℕ) : ℤ)) := by dsimp [r]
      _ = tabVal ((q + 5) % 6) 0 ((((r - 1) + 480 : ℕ) : ℤ)) := hc
      _ = tabVal ((q + 5) % 6) 0 ((((x - 1) % 48 + 480 : ℕ) : ℤ)) := by rw [hmodm]
      _ = tabVal ((q + 5) % 6) 0 (((x - 1 : ℕ) : ℤ)) := hR.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private lemma shallow_small_checked :
    ∀ (t : Fin 32) (u : Fin 4),
      let tt := t.val;
      let dd := u.val + 10;
      let xx := tt - dd;
      1 ≤ xx → xx % 2 = 1 → xx % 8 ≠ 7 →
      preview tt (xx : ℤ) 1 = preview (tt - 1) (((xx - 1 : ℕ) : ℤ)) 0 := by
  decide +kernel

private lemma shallow32_checked :
    ∀ (u : Fin 4),
      let dd := u.val + 10;
      let xx := 32 - dd;
      1 ≤ xx → xx % 2 = 1 → xx % 8 ≠ 7 →
      preview 16 (((xx - 16 : ℕ) : ℤ)) 1 = preview 31 (((xx - 1 : ℕ) : ℤ)) 0 := by
  decide +kernel

private lemma shallow_step (T X : ℕ) (hx1 : 1 ≤ X) (hx2 : X % 2 = 1)
    (hx8 : X % 8 ≠ 7) (hd10 : X + 10 ≤ T) (hd13 : T ≤ X + 13) :
    cell 137 T (X : ℤ) 1 = cell 137 (T - 1) (((X - 1 : ℕ) : ℤ)) 0 := by
  revert X
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro X hx1 hx2 hx8 hd10 hd13
    by_cases hT31 : T ≤ 31
    · have hd10' : 10 ≤ T - X := by omega
      have hd13' : T - X ≤ 13 := by omega
      have hXX : T - ((T - X - 10) + 10) = X := by omega
      have hc := shallow_small_checked ⟨T, by omega⟩ ⟨T - X - 10, by omega⟩
        (by simpa [hXX] using hx1) (by simpa [hXX] using hx2) (by simpa [hXX] using hx8)
      have hc' : preview T (X : ℤ) 1 = preview (T - 1) (((X - 1 : ℕ) : ℤ)) 0 := by
        simpa [hXX] using hc
      rw [cell_preview31 T hT31, cell_preview31 (T - 1) (by omega)]
      exact hc'
    · by_cases hT32 : T = 32
      · subst T
        let d := 32 - X
        have hd10'' : 10 ≤ d := by dsimp [d]; omega
        have hd13'' : d ≤ 13 := by dsimp [d]; omega
        have hX16 : 16 ≤ X := by omega
        have hL : cell 137 32 (X : ℤ) 1 = cell 137 16 (((X - 16 : ℕ) : ℤ)) 1 := by
          have ht' : 16 + 16*1 = 32 := by norm_num
          have hper := cell_period_iter 16 1 (by decide) (d : ℤ) (by omega) (1 : ℤ)
          rw [ht'] at hper
          have hdX : ((32 : ℕ) : ℤ) - (d : ℤ) = (X : ℤ) := by dsimp [d]; omega
          have hd16 : ((16 : ℕ) : ℤ) - (d : ℤ) = ((X - 16 : ℕ) : ℤ) := by
            dsimp [d]; omega
          rw [hdX, hd16] at hper
          exact hper
        have hXX : 32 - ((d - 10) + 10) = X := by dsimp [d]; omega
        have hc := shallow32_checked ⟨d - 10, by omega⟩
          (by simpa [hXX] using hx1) (by simpa [hXX] using hx2) (by simpa [hXX] using hx8)
        have hcd : preview 16 (((X - 16 : ℕ) : ℤ)) 1 =
            preview 31 (((X - 1 : ℕ) : ℤ)) 0 := by
          simpa [hXX] using hc
        rw [hL]
        rw [cell_preview31 16 (by decide), cell_preview31 31 (by decide)]
        exact hcd
      · have hT33 : 33 ≤ T := by omega
        have hd10'' : 10 ≤ T - X := by omega
        have hd13'' : T - X ≤ 13 := by omega
        have hX16 : 16 ≤ X := by omega
        have hLper := cell_period_iter (T - 16) 1 (by omega) ((T - X : ℕ) : ℤ) (by omega) (1 : ℤ)
        have hLcoord : ((T : ℕ) : ℤ) - ((T - X : ℕ) : ℤ) = (X : ℤ) := by omega
        have hLcoord2 : (((T - 16 : ℕ) : ℤ) - ((T - X : ℕ) : ℤ)) = ((X - 16 : ℕ) : ℤ) := by omega
        have hL : cell 137 T (X : ℤ) 1 = cell 137 (T - 16) (((X - 16 : ℕ) : ℤ)) 1 := by
          have ht_eq : T - 16 + 16*1 = T := by omega
          have h := hLper
          rw [ht_eq, hLcoord, hLcoord2] at h
          exact h
        have hRper := cell_period_iter (T - 17) 1 (by omega) ((T - X : ℕ) : ℤ) (by omega) (0 : ℤ)
        have hRcoord : ((T - 1 : ℕ) : ℤ) - ((T - X : ℕ) : ℤ) = ((X - 1 : ℕ) : ℤ) := by omega
        have hRcoord2 : (((T - 17 : ℕ) : ℤ) - ((T - X : ℕ) : ℤ)) = ((X - 17 : ℕ) : ℤ) := by omega
        have hR : cell 137 (T - 1) (((X - 1 : ℕ) : ℤ)) 0 =
            cell 137 (T - 17) (((X - 17 : ℕ) : ℤ)) 0 := by
          have ht_eq : T - 17 + 16*1 = T - 1 := by omega
          have h := hRper
          rw [ht_eq, hRcoord, hRcoord2] at h
          exact h
        have hih := ih (T - 16) (by omega) (X - 16) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hTsub : T - 16 - 1 = T - 17 := by omega
        have hXsub : X - 16 - 1 = X - 17 := by omega
        rw [hL, hR]
        simpa [hTsub, hXsub] using hih

private lemma main_H1 (hA1 : Apex1) (hA2 : Apex2) :
    OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H1 := by
  intro t x hx1 hd hxodd hx8
  let X := x.toNat
  have hxN : (X : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hxN1 : 1 ≤ X := by omega
  have hxoddN : X % 2 = 1 := by
    have h : ((X : ℕ) : ℤ) % 2 = 1 := by rw [hxN]; exact hxodd
    omega
  have hx8N : X % 8 ≠ 7 := by
    have h : ((X : ℕ) : ℤ) % 8 ≠ 7 := by rw [hxN]; exact hx8
    omega
  have hdN : X + 10 ≤ t := by
    have h : (X : ℤ) + 10 ≤ (t : ℤ) := by rw [hxN]; exact hd
    omega
  have hsub : x - 1 = ((X - 1 : ℕ) : ℤ) := by omega
  rw [hsub, ← hxN]
  by_cases hdsh : t ≤ X + 13
  · exact shallow_step t X hxN1 hxoddN hx8N hdN hdsh
  · have hd14 : X + 14 ≤ t := by omega
    have hreg1 : regB X 1 = true := regB_one X hxN1
    have hreg0 : regB (X - 1) 0 = true := regB_zero (X - 1)
    have hm1 := model_all hA1 hA2 t X 1 hreg1 hd14
    have hm0 := model_all hA1 hA2 (t - 1) (X - 1) 0 hreg0 (by omega)
    change cell 137 t ((X : ℕ) : ℤ) ((1 : ℕ) : ℤ) =
      cell 137 (t - 1) ((X - 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)
    rw [hm1, hm0]
    change model t (X : ℤ) (1 : ℤ) =
      model (t - 1) (((X - 1 : ℕ) : ℤ)) (0 : ℤ)
    have hq6 : t % 6 < 6 := Nat.mod_lt _ (by decide)
    have htab := table_row1_step X (t % 6) hq6 hxoddN hx8N
    have hmodq : ((t % 6) + 5) % 6 = (t - 1) % 6 := by omega
    have hmL : model t (X : ℤ) 1 = tabVal (t % 6) 1 (X : ℤ) := by
      unfold model modelQ
      simp [show 1 ≤ X by omega]
    have hmR : model (t - 1) (((X - 1 : ℕ) : ℤ)) 0 =
        tabVal ((t - 1) % 6) 0 (((X - 1 : ℕ) : ℤ)) := by
      unfold model modelQ
      simp
    rw [hmL, hmR, ← hmodq]
    exact htab

def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 21 ≤ x → x % 16 = 5 → t % 2 = 1 →
  x + 16 ≤ (t : ℤ) → (x % 48 = 5 ∨ x % 48 = 21) → cell 137 t x 10 = false

def H2 : Prop := ∀ (t : ℕ) (x : ℤ), 21 ≤ x → x % 16 = 5 → t % 2 = 1 →
  x + 16 ≤ (t : ℤ) → x % 48 = 37 → cell 137 t x 10 = false

theorem main : H1 → H2 → OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2
  exact main_H1 h1 h2

end OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H1_R1
