import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1
import Mathlib

/-!
Boundary counting for the non-tight first projection of 47 consecutive squares.

We work in the torus formulation of @ArcaneSgtPepper (projection and
wrapping credited there to @brownjasonlee) and use @justinehler's
normalization and triangle-free counting argument. See also the earlier
computational investigation of this branch by @S-Cassini-5895 in PR 379771.

First project the chosen segments to endpoint heights. A descending
forest on the other axis and an integer wave bound imply
7 * (sum of first-axis heights) + 5 * (first-axis width) ≤ 3663
for any putative counterexample. We then branch on the largest missing
length. One or two new endpoints are charged their full height. A
layer count bounds the degrees of the new endpoints toward the old ones.

The remaining first-axis profiles constrain the starts of the longer
squares. For each such class the second search charges the highest
edge on each line and any certified excess of the other edges over it.
All finite checks used below are recomputed by the kernel.
-/

-- S27CoreSrc
namespace StickSearch
noncomputable section

def cut (a : Nat) := Nat.land a (Nat.sub a 1)
def iso (a : Nat) := Nat.xor (cut a) a
def wLUT : Nat := 0x41e933cd920118237c915a218004810668532c10796a5558972428d0000000000043040c0872dc8f1308979b24789a250c96758281f90c75820000006da9d0000046f14026835e89909086789a628e8e000000f60816f8a796a3734a9774a170a9e4be9562b9a774a7000001b28b70aaa7349f66a9b000006daab6a51c6a52c66aad00000
def posLUT : Nat := 0x4a4b0d4c1e0e444d641f230f7f45754e32650a2007241510868027462e763a4f7a331866000b422173081325381640113e8789815c288b47612f8377703b5e50537b2a346c198d675600490c1d4363227e743109061485262d39791700417212373f3d885b8a60826f5d52296b8c55481c627d3005842c780071363c5a5f6e516a541b7c042b8f35596d691a038e58680257010000
def weightLUT : Nat := 0x120046009a010c019a0242030203d804c205be06ca07e4090a0a3a0b720cb00df20f36107a11bc12fa14321562168817a218ae19aa1a941b6a1c2a1cd21d601dd21e261e5a1e6c1e5a1e261dd21d601cd21c2a1b6a1a9419aa18ae17a216881562143212fa11bc107a0f360df20cb00b720a3a090a07e406ca05be04c203d803020242019a010c009a00460012000000120046009a010c019a0242030203d804c205be06ca07e4090a0a3a0b720cb00df20f36107a11bc12fa14321562168817a218ae19aa1a941b6a1c2a1cd21d601dd21e261e5a1e6c1e5a1e261dd21d601cd21c2a1b6a1a9419aa18ae17a216881562143212fa11bc107a0f360df20cb00b720a3a090a07e406ca05be04c203d803020242019a010c009a004600120000
def data (u : Nat) := Nat.land (Nat.shiftRight wLUT
  (Nat.mul 20 (Nat.mod (iso u) 53))) 1048575
def top (u : Nat) := Nat.land (data u) 63
def fstBit (p : Nat) := Nat.land (Nat.shiftRight posLUT
  (Nat.mul 8 (Nat.mod (iso p) 149))) 255
def weight (x : Nat) := Nat.land (Nat.shiftRight weightLUT (Nat.mul 16 x)) 65535

def bill (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ more u e t => Bool.rec
      (let a := data u
       let s := Nat.add e (Nat.shiftRight a 6)
       Bool.rec
         (Nat.add (Nat.land a 63) (more (cut u) s (Nat.add t 1)))
         (more (cut u) s t)
         (Nat.ble s (Nat.mul 1947 (Nat.mul t t))))
      0 (Nat.beq u 0)) fuel

def allBits : Nat := 0xffffffffffffffffffffffffffffffffffff
def slide (p d : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.lor p (Nat.shiftLeft p 144)) d) allBits
def halo (p d : Nat) := Nat.lor (slide p d) (slide p (Nat.sub 144 d))
def holes (p y k : Nat) : Nat :=
  let a := Nat.lor p y
  Nat.xor allBits (Nat.lor a (slide a k))
def crossCost (x fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ more p => Bool.rec
      (Nat.add (weight (Nat.mod (Nat.add x (Nat.sub 144 (fstBit p))) 144))
        (more (cut p))) 0 (Nat.beq p 0)) fuel

def visit (f : Nat → Bool) (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.beq x 0)
    (fun _ more x => Bool.rec
      (Bool.rec false (more (cut x)) (f (fstBit x)))
      true (Nat.beq x 0)) fuel

abbrev Walk := Nat → Nat → Nat → Nat → Nat → Nat → Bool

def put (f : Walk) (x : Nat) : Walk := fun p r u e n b =>
  let q := Nat.lor (slide p (Nat.mod (Nat.add x 99) 144))
    (slide r (Nat.mod (Nat.sub 243 x) 144))
  f (Nat.lor p (Nat.shiftLeft 1 x))
    (Nat.lor r (Nat.shiftLeft 1 (Nat.mod (Nat.sub 144 x) 144)))
    (Nat.xor u (Nat.land u q))
    (Nat.add e (crossCost x n p)) (Nat.add n 1) b

end
end StickSearch

-- S27Energy
namespace StickSearch
noncomputable section
open Finset
-- A triangular wave on 72 residues has squared norm 7788.
-- At displacement d its inner product with its translate is
-- 7788 - 2 * weight d. Each coordinate is an integer.
def waveAmp (t : ZMod 72) : ℤ :=
  if t.val < 36 then 18 - (t.val : ℤ) else (t.val : ℤ) - 54

def waveCorr (d : ℕ) : ℤ :=
  ∑ t : ZMod 72, waveAmp (t + (d : ZMod 72)) * waveAmp t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock0 : ∀ i : Fin 12,
    waveCorr (i.val + 0) = 7788 - 2 * (weight (i.val + 0) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock12 : ∀ i : Fin 12,
    waveCorr (i.val + 12) = 7788 - 2 * (weight (i.val + 12) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock24 : ∀ i : Fin 12,
    waveCorr (i.val + 24) = 7788 - 2 * (weight (i.val + 24) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock36 : ∀ i : Fin 12,
    waveCorr (i.val + 36) = 7788 - 2 * (weight (i.val + 36) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock48 : ∀ i : Fin 12,
    waveCorr (i.val + 48) = 7788 - 2 * (weight (i.val + 48) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock60 : ∀ i : Fin 12,
    waveCorr (i.val + 60) = 7788 - 2 * (weight (i.val + 60) : ℤ) := by decide +kernel

private theorem corrFirst (d : ℕ) (hd : d < 72) :
    waveCorr d = 7788 - 2 * (weight d : ℤ) := by
  by_cases h₁ : d < 12
  · exact corrBlock0 ⟨d, h₁⟩
  by_cases h₂ : d < 24
  · simpa only [Nat.sub_add_cancel (by omega : 12 ≤ d)] using
      corrBlock12 ⟨d-12, by omega⟩
  by_cases h₃ : d < 36
  · simpa only [Nat.sub_add_cancel (by omega : 24 ≤ d)] using
      corrBlock24 ⟨d-24, by omega⟩
  by_cases h₄ : d < 48
  · simpa only [Nat.sub_add_cancel (by omega : 36 ≤ d)] using
      corrBlock36 ⟨d-36, by omega⟩
  by_cases h₅ : d < 60
  · simpa only [Nat.sub_add_cancel (by omega : 48 ≤ d)] using
      corrBlock48 ⟨d-48, by omega⟩
  · simpa only [Nat.sub_add_cancel (by omega : 60 ≤ d)] using
      corrBlock60 ⟨d-60, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem corrAll (d : ℕ) (hd : d < 144) :
    waveCorr d = 7788 - 2 * (weight d : ℤ) := by
  have periodic : ∀ j : Fin 144, weight (j.val % 72) = weight j.val := by decide +kernel
  have hw : weight (d % 72) = weight d := periodic ⟨d, hd⟩
  have hc : ((d % 72 : ℕ) : ZMod 72) = (d : ZMod 72) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod d 72)
  have hh := corrFirst (d % 72) (by omega)
  unfold waveCorr at hh ⊢
  rw [hc, hw] at hh
  exact hh

def wavePhase : ZMod 144 →+* ZMod 72 := ZMod.castHom (by decide : 72 ∣ 144) (ZMod 72)

def waveVec (x : ZMod 144) (t : ZMod 72) : ℤ := waveAmp (t + wavePhase x)

private theorem waveDot (x y : ZMod 144) :
    (∑ t : ZMod 72, waveVec x t * waveVec y t) =
      7788 - 2 * (weight (x-y).val : ℤ) := by
  have hp : ((x-y).val : ZMod 72) = wavePhase x - wavePhase y := by
    rw [← map_natCast wavePhase (x-y).val, ZMod.natCast_zmod_val, map_sub]
  calc
    _ = waveCorr (x-y).val := by
      unfold waveCorr
      refine Fintype.sum_equiv (Equiv.addRight (wavePhase y)) _ _ ?_
      intro t
      change waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) =
        waveAmp (t + wavePhase y + ((x-y).val : ZMod 72)) * waveAmp (t + wavePhase y)
      rw [hp, show t + wavePhase y + (wavePhase x - wavePhase y) =
        t + wavePhase x by ring]
    _ = _ := corrAll _ (ZMod.val_lt _)

theorem weightFlip (x y : ZMod 144) : weight (x-y).val = weight (y-x).val := by
  have h : (∑ t : ZMod 72, waveVec x t * waveVec y t) =
      ∑ t : ZMod 72, waveVec y t * waveVec x t :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [waveDot x y, waveDot y x] at h
  omega

def pairCost (P : Finset (ZMod 144)) : ℕ :=
  ∑ x ∈ P, ∑ y ∈ P, weight (x-y).val

theorem pairInsert (P : Finset (ZMod 144)) (x : ZMod 144) (hx : x ∉ P) :
    pairCost (insert x P) = pairCost P + 2 * ∑ y ∈ P, weight (x-y).val := by
  have hzero : weight 0 = 0 := by decide +kernel
  have hrev : (∑ y ∈ P, weight (y-x).val) = ∑ y ∈ P, weight (x-y).val :=
    sum_congr rfl fun y _ => weightFlip y x
  unfold pairCost
  simp only [sum_insert hx, sub_self, ZMod.val_zero, hzero, zero_add, sum_add_distrib]
  rw [hrev]
  omega

private theorem waveSquare (A : Finset (ZMod 144)) (t : ZMod 72) :
    (∑ x ∈ A, ∑ y ∈ A, waveVec x t * waveVec y t) =
      (∑ x ∈ A, waveVec x t)^2 := by
  rw [sq, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

theorem pairUpper (A : Finset (ZMod 144)) :
    pairCost A ≤ 2 * (1947 * (A.card * A.card)) := by
  have hs : (0 : ℤ) ≤ ∑ x ∈ A, ∑ y ∈ A, ∑ t : ZMod 72, waveVec x t * waveVec y t := by
    calc
      (0 : ℤ) ≤ ∑ t : ZMod 72, (∑ x ∈ A, waveVec x t)^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ t : ZMod 72, ∑ x ∈ A, ∑ y ∈ A, waveVec x t * waveVec y t :=
        sum_congr rfl fun t _ => (waveSquare A t).symm
      _ = _ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
  simp only [waveDot, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hu : (∑ x ∈ A, ∑ y ∈ A, (weight (x-y).val : ℤ)) ≤
      2 * (1947 * ((A.card : ℤ) * A.card)) := by
    linarith only [hs]
  unfold pairCost
  exact_mod_cast hu

-- The missing labels are at most 45, so their two orientations cannot
-- coincide modulo 144. They also avoid the pairs already paid for in P.
set_option maxHeartbeats 1800000 in
theorem energyBound (P A : Finset (ZMod 144)) (D : Finset ℕ)
    (hP : P ⊆ A) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ 45)
    (hc : ∀ d ∈ D, ∃ x : ZMod 144, x ∈ A ∧ x + d ∈ A ∧ ¬(x ∈ P ∧ x + d ∈ P)) :
    pairCost P + 2 * ∑ d ∈ D, weight d ≤ 2 * (1947 * (A.card * A.card)) := by
  have witnesses : ∀ d : ℕ, ∃ x : ZMod 144,
      d ∈ D → x ∈ A ∧ x + d ∈ A ∧ ¬(x ∈ P ∧ x + d ∈ P) := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨x, hx⟩ := hc d hd
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose f hf using witnesses
  let p := fun d : ℕ => (f d + (d : ZMod 144), f d)
  let S := D.image p
  let K := fun z : ZMod 144 × ZMod 144 => weight (z.1 - z.2).val
  have restore (d : ℕ) (hd : d ∈ D) : ((p d).1 - (p d).2).val = d := by
    have h := (hD d hd).2
    dsimp only [p]
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
  have ip : Set.InjOn p ↑D := by
    intro d hd e he eq
    have h := congrArg (fun z : ZMod 144 × ZMod 144 => (z.1 - z.2).val) eq
    change ((p d).1 - (p d).2).val = ((p e).1 - (p e).2).val at h
    rw [restore d hd, restore e he] at h
    exact h
  have out (z : ZMod 144 × ZMod 144) (hz : z ∈ S) :
      z ∈ A ×ˢ A ∧ z ∉ P ×ˢ P := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy, hn⟩ := hf d hd
    refine ⟨mem_product.mpr ⟨hy, hx⟩, ?_⟩
    intro h
    exact hn ⟨(mem_product.mp h).2, (mem_product.mp h).1⟩
  have outBoth (z : ZMod 144 × ZMod 144) (hz : z ∈ S ∪ S.image Prod.swap) :
      z ∈ A ×ˢ A ∧ z ∉ P ×ˢ P := by
    rcases mem_union.mp hz with h | h
    · exact out z h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hp⟩ := out w hw
      obtain ⟨hu, hv⟩ := mem_product.mp ha
      refine ⟨mem_product.mpr ⟨hv, hu⟩, ?_⟩
      intro h
      exact hp (mem_product.mpr ⟨(mem_product.mp h).2, (mem_product.mp h).1⟩)
  have dis : Disjoint S (S.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, eq⟩ := mem_image.mp hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have h₁ : f e = f d + (d : ZMod 144) := congrArg Prod.fst eq
    have h₂ : f e + (e : ZMod 144) = f d := congrArg Prod.snd eq
    have hzmod : ((d+e : ℕ) : ZMod 144) = 0 := by
      push_cast
      linear_combination h₂ - h₁
    have hval := congrArg ZMod.val hzmod
    have hd' := hD d hd
    have he' := hD e he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have disP : Disjoint (P ×ˢ P) (S ∪ S.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz hs
    exact (outBoth z hs).2 hz
  have sub : (P ×ˢ P) ∪ (S ∪ S.image Prod.swap) ⊆ A ×ˢ A := by
    intro z hz
    rcases mem_union.mp hz with hp | hs
    · obtain ⟨hu, hv⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨hP hu, hP hv⟩
    · exact (outBoth z hs).1
  have paid (L : Finset (ZMod 144)) : (∑ z ∈ L ×ˢ L, K z) = pairCost L := by
    rw [sum_product]
    rfl
  have rev : (∑ z ∈ S.image Prod.swap, K z) = ∑ z ∈ S, K z := by
    have inj : Set.InjOn (Prod.swap : ZMod 144 × ZMod 144 → ZMod 144 × ZMod 144) (S : Set (ZMod 144 × ZMod 144)) := by
      intro x _ y _ he
      simpa only [Prod.swap_swap] using congrArg Prod.swap he
    rw [sum_image inj]
    exact sum_congr rfl fun z _ => weightFlip z.2 z.1
  have tagged : (∑ z ∈ S, K z) = ∑ d ∈ D, weight d := by
    dsimp only [S]
    rw [sum_image ip]
    exact sum_congr rfl fun d hd => congrArg weight (restore d hd)
  have bound : (∑ z ∈ (P ×ˢ P) ∪ (S ∪ S.image Prod.swap), K z) ≤ ∑ z ∈ A ×ˢ A, K z :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [sum_union disP, sum_union dis, rev, tagged, paid P, paid A, ← two_mul] at bound
  exact bound.trans (pairUpper A)

end
end StickSearch

-- S27Bits
namespace StickSearch
noncomputable section
open Finset

open Finset

def Fits (n a : ℕ) := ∀ i, a.testBit i = true → i < n

theorem first_spec (a : ℕ) (ha : a ≠ 0) :
    ∃ i : ℕ, a.testBit i = true ∧
      (∀ j, a.testBit j = true → i ≤ j) ∧
      (∀ j, (cut a).testBit j = true ↔ a.testBit j = true ∧ j ≠ i) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a % 2 = 1
    · refine ⟨0, by simp [h], fun _ _ => Nat.zero_le _, ?_⟩
      intro j
      cases j with
      | zero =>
        have hm : (a - 1) % 2 = 0 := by omega
        simp [cut, hm]
      | succ j =>
        have hm : (a - 1) / 2 = a / 2 := by omega
        simp only [cut, Nat.land_eq, Nat.sub_eq, Nat.testBit_and]
        simp [Nat.testBit_succ, hm]
    · have h0 : a % 2 = 0 := by omega
      obtain ⟨i, hi, hmin, hc⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨i+1, by simpa [Nat.testBit_succ] using hi, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp [h0] at hj
        | succ j =>
          rw [Nat.testBit_succ] at hj
          exact Nat.succ_le_succ (hmin j hj)
      · intro j
        cases j with
        | zero => simp [cut, h0]
        | succ j =>
          have hm : (a - 1) / 2 = a/2 - 1 := by omega
          simp only [cut, Nat.land_eq, Nat.sub_eq, Nat.testBit_and]
          simpa [cut, Nat.testBit_succ, hm] using hc j

theorem low_spec {a : ℕ} (ha : a ≠ 0) :
    ∃ i : ℕ, a.testBit i = true ∧
      (∀ j, a.testBit j = true → i ≤ j) ∧
      (∀ j, (cut a).testBit j = true ↔ a.testBit j = true ∧ j ≠ i) ∧
      iso a = 2^i := by
  obtain ⟨i, hi, hm, hc⟩ := first_spec a ha
  refine ⟨i, hi, hm, hc, Nat.eq_of_testBit_eq fun j => ?_⟩
  by_cases he : j = i
  · subst j
    have hh : (cut a).testBit i = false := Bool.eq_false_iff.mpr (by simp [hc])
    simp [iso, hi, hh]
  · have hh : (cut a).testBit j = a.testBit j := by
      exact Bool.eq_iff_iff.mpr (by simp [hc, he])
    simp [iso, hh, Ne.symm he]

-- The multiplicative residues distinguish all the relevant powers of two.
set_option maxRecDepth 8192 in
theorem readPos : ∀ i : Fin 144,
    Nat.land (Nat.shiftRight posLUT (Nat.mul 8 (Nat.mod (2^i.val) 149))) 255 = i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem readDist : ∀ i : Fin 45,
    let a := Nat.land (Nat.shiftRight wLUT (Nat.mul 20 (Nat.mod (2^i.val) 53))) 1048575
    Nat.land a 63 = 45 - i.val ∧ Nat.shiftRight a 6 = weight (45-i.val) := by
  decide +kernel

theorem pos_spec {p : ℕ} (hp : Fits 144 p) (hne : p ≠ 0) :
    p.testBit (fstBit p) = true ∧
      ∀ j, (cut p).testBit j = true ↔ p.testBit j = true ∧ j ≠ fstBit p := by
  obtain ⟨i, hi, _, hc, he⟩ := low_spec hne
  have hh : fstBit p = i := by
    unfold fstBit
    rw [he]
    exact readPos ⟨i, hp i hi⟩
  rw [hh]
  exact ⟨hi, hc⟩

theorem dist_spec {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    1 ≤ top u ∧ top u ≤ 45 ∧ u.testBit (45-top u) = true ∧
      (∀ j, u.testBit j = true → 45 - top u ≤ j) ∧
      (∀ j, (cut u).testBit j = true ↔ u.testBit j = true ∧ j ≠ 45 - top u) ∧
      Nat.shiftRight (data u) 6 = weight (top u) := by
  obtain ⟨i, hi, hm, hc, he⟩ := low_spec hne
  have hlt := hu i hi
  have hh : top u = 45-i ∧ Nat.shiftRight (data u) 6 = weight (45-i) := by
    unfold top data
    rw [he]
    exact readDist ⟨i, hlt⟩
  rw [hh.1, show 45 - (45-i) = i by omega]
  exact ⟨by omega, by omega, hi, hm, hc, hh.2⟩

theorem Fits.cut {n a : ℕ} (ha : Fits n a) : Fits n (StickSearch.cut a) := by
  intro i hi
  simp only [StickSearch.cut, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact ha i hi.1

theorem bitAll (i : ℕ) : allBits.testBit i = true ↔ i < 144 := by
  change (2^144 - 1 : ℕ).testBit i = true ↔ _
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem Fits.mask {m a : ℕ} (hm : Fits 144 m) : Fits 144 (Nat.land m a) := by
  intro i hi
  simp only [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hm i hi.1

theorem visit_ok {f : ℕ → Bool} {l x : ℕ}
    (hp : Fits 144 x) (h : visit f l x = true) :
    ∀ i, x.testBit i = true → f i = true := by
  induction l generalizing x with
  | zero =>
    change Nat.beq x 0 = true at h
    rw [Nat.beq_eq] at h
    simp [h]
  | succ l ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hn : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (by simp [hx])
    change Bool.rec (Bool.rec false (visit f l (cut x)) (f (fstBit x))) true
      (Nat.beq x 0) = true at h
    rw [hn] at h
    change Bool.rec false (visit f l (cut x)) (f (fstBit x)) = true at h
    cases hf : f (fstBit x) with
    | false => rw [hf] at h; contradiction
    | true =>
      rw [hf] at h
      intro i hi
      by_cases he : i = fstBit x
      · rwa [he]
      exact ih hp.cut h i (((pos_spec hp hx).2 i).mpr ⟨hi, he⟩)

end
end StickSearch

-- S27Layer
namespace StickSearch
noncomputable section
open Finset

-- A set bit at position i stands for the as-yet unwitnessed distance 45-i.
def label (u d : ℕ) : Prop := 1 ≤ d ∧ d ≤ 45 ∧ u.testBit (45-d) = true
def pending (u d : ℕ) := (Icc 1 45).filter (fun j => d ≤ j ∧ u.testBit (45-j) = true)

theorem memPending (u t j : ℕ) : j ∈ pending u t ↔ label u j ∧ t ≤ j := by
  simp only [pending, mem_filter, mem_Icc, label]
  tauto

theorem labelTop {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    label u (top u) ∧ (∀ j, label u j → j ≤ top u) ∧
    (∀ j, label (cut u) j ↔ label u j ∧ j ≠ top u) := by
  obtain ⟨h1, h2, hk, hmin, hcut, _⟩ := dist_spec hu hne
  refine ⟨⟨h1, h2, hk⟩, ?_, ?_⟩
  · rintro j ⟨_, hj, hb⟩
    have := hmin _ hb
    omega
  · intro j
    constructor
    · rintro ⟨hl,hr,hb⟩
      obtain ⟨hb',hn⟩ := (hcut _).mp hb
      exact ⟨⟨hl, hr, hb'⟩, by omega⟩
    · rintro ⟨⟨hl,hr,hb⟩,hn⟩
      exact ⟨hl, hr, (hcut _).mpr ⟨hb, by omega⟩⟩

theorem sumTop {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    (∑ j ∈ pending u (top u), weight j) = weight (top u) := by
  obtain ⟨ht, hm, _⟩ := labelTop hu hne
  have hh : pending u (top u) = {top u} := by
    ext j
    rw [memPending, mem_singleton]
    exact ⟨fun h => le_antisymm (hm j h.1) h.2, fun h => by subst j; exact ⟨ht, le_rfl⟩⟩
  rw [hh, sum_singleton]

theorem sumCut {u d : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) (hd : label (cut u) d) :
    (∑ j ∈ pending u d, weight j) = weight (top u) + ∑ j ∈ pending (cut u) d, weight j := by
  obtain ⟨ht, hm, hc⟩ := labelTop hu hne
  have hle := hm d ((hc d).mp hd).1
  have e : pending u d = insert (top u) (pending (cut u) d) := by
    ext j
    rw [memPending, mem_insert, memPending, hc]
    by_cases hj : j = top u
    · simp [hj, ht, hle]
    · simp [hj]
  rw [e, sum_insert (by simp [memPending, hc])]

def limE (t : ℕ) := 1947 * (t*t)
theorem limMono {a b : ℕ} (h : a ≤ b) : limE a ≤ limE b :=
  Nat.mul_le_mul_left 1947 (Nat.mul_le_mul h h)

abbrev Site := ZMod 144
def Allowed (H : Site → ℕ) (Z : Finset Site) (u e t : ℕ) : Prop :=
  ∀ d, label u d → e + (∑ j ∈ pending u d, weight j) ≤
    limE (t + (Z.filter fun x => d ≤ H x).card)

-- Erasing one position decreases every layer cardinality by at most one.
theorem stepBudget {H : Site → ℕ} {Z : Finset Site} {u e t t' : ℕ}
    (hu : Fits 45 u) (hne : u ≠ 0) (h : Allowed H Z u e t) (Y : Finset Site)
    (hy : ∀ d : ℕ, t + (Z.filter fun x => d ≤ H x).card ≤
      t' + (Y.filter fun x => d ≤ H x).card) :
    Allowed H Y (cut u) (e + weight (top u)) t' := by
  intro d hd
  have hh := h d (((labelTop hu hne).2.2 d).mp hd).1
  rw [sumCut hu hne hd, ← Nat.add_assoc] at hh
  exact hh.trans (limMono (hy d))

theorem billNext (l u e t : ℕ) (hne : u ≠ 0) (hu : Fits 45 u) :
    bill (l+1) u e t =
      if e + weight (top u) ≤ limE t then bill l (cut u) (e + weight (top u)) t
      else top u + bill l (cut u) (e + weight (top u)) (t+1) := by
  have hb : Nat.beq u 0 = false := Bool.eq_false_iff.mpr (by simp [hne])
  have hw := (dist_spec hu hne).2.2.2.2.2
  change Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (Nat.add (top u) (bill l (cut u)
    (Nat.add e (Nat.shiftRight (data u) 6)) (t+1)))
    (bill l (cut u) (Nat.add e (Nat.shiftRight (data u) 6)) t)
    (Nat.ble (Nat.add e (Nat.shiftRight (data u) 6)) (limE t))) 0 (Nat.beq u 0) = _
  rw [hb, hw, Nat.add_eq, Nat.add_eq]
  by_cases h : e + weight (top u) ≤ limE t
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
  · have he : Nat.ble (e+weight (top u)) (limE t) = false :=
      Bool.eq_false_iff.mpr (by simpa using h)
    rw [if_neg h, he]

-- Each time the available energy would be exceeded without another
-- vertex, reserve any such vertex at the current level and charge it once.
theorem bill_ok (l : ℕ) {H : Site → ℕ} {Z : Finset Site} {u e t : ℕ}
    (hu : Fits 45 u) (h : Allowed H Z u e t) :
    bill l u e t ≤ ∑ z ∈ Z, H z := by
  induction l generalizing u e Z t with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    by_cases hne : u = 0
    · subst u
      exact Nat.zero_le _
    rw [billNext l u e t hne hu]
    split
    · exact ih hu.cut (stepBudget hu hne h Z (fun _ => le_rfl))
    · rename_i hlt
      have he := h _ (labelTop hu hne).1
      rw [sumTop hu hne] at he
      have hn : (Z.filter fun z => top u ≤ H z).Nonempty := by
        rw [← card_pos]
        by_contra hh
        rw [Nat.eq_zero_of_not_pos hh, Nat.add_zero] at he
        exact hlt he
      obtain ⟨x, hx⟩ := hn
      obtain ⟨hxZ, hhigh⟩ := mem_filter.mp hx
      have hh : Allowed H (Z.erase x) (cut u) (e + weight (top u)) (t+1) := by
        refine stepBudget hu hne h _ ?_
        intro d
        have sub : (Z.filter fun y => d ≤ H y) ⊆
            insert x ((Z.erase x).filter fun y => d ≤ H y) := by
          intro y hy
          obtain ⟨hyZ, hhy⟩ := mem_filter.mp hy
          by_cases hyx : y = x
          · exact mem_insert.mpr (.inl hyx)
          exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hyZ⟩, hhy⟩))
        have hh' := (card_le_card sub).trans (card_insert_le _ _)
        omega
      have hp := ih hu.cut hh
      exact (add_le_add hhigh hp).trans (add_sum_erase _ H hxZ).le

def NoPair (P : Finset Site) (u : ℕ) : Prop :=
  ∀ d, label u d → ∀ x : Site, ¬(x ∈ P ∧ x + d ∈ P)
def Covered (H : Site → ℕ) (u : ℕ) : Prop :=
  ∀ d, label u d → ∃ x : Site, d ≤ H x ∧ d ≤ H (x + d)

theorem outsideBill {H : Site → ℕ} {P : Finset Site} {u e : ℕ}
    (hu : Fits 45 u) (he : 2 * e = pairCost P)
    (hm : NoPair P u) (hc : Covered H u)
    {S : Finset Site} (hs : P ⊆ S) :
    bill 45 u e S.card ≤ ∑ x ∈ Sᶜ, H x := by
  refine bill_ok 45 hu ?_
  intro d hd
  let T := Sᶜ.filter (fun x => d ≤ H x)
  let A := S ∪ T
  have ha : P ⊆ A := hs.trans subset_union_left
  have ha' : ∀ x : Site, d ≤ H x → x ∈ A := by
    intro x hx
    by_cases hx' : x ∈ S
    · exact mem_union.mpr (.inl hx')
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_compl.mpr hx', hx⟩))
  have hw : pairCost P + 2 * ∑ j ∈ pending u d, weight j ≤ 2 * limE A.card := by
    refine energyBound P A (pending u d) ha ?_ ?_
    · intro j hj
      obtain ⟨⟨h1, h2, _⟩, _⟩ := (memPending _ _ _).mp hj
      exact ⟨h1,h2⟩
    · intro j hj
      obtain ⟨hj', hdj⟩ := (memPending _ _ _).mp hj
      obtain ⟨x, hx, hy⟩ := hc j hj'
      exact ⟨x, ha' _ (hdj.trans hx), ha' _ (hdj.trans hy), hm j hj' x⟩
  have cle : A.card ≤ S.card + T.card := card_union_le _ _
  have hf := limMono cle
  change e + _ ≤ limE (S.card + T.card)
  omega

end
end StickSearch

-- S27Geom
namespace StickSearch
noncomputable section
open Finset

def cells (p : ℕ) := univ.filter (fun x : Site => p.testBit x.val = true)
def reflected (P : Finset Site) (r : ℕ) : Prop :=
  ∀ x : Site, r.testBit x.val = true ↔ -x ∈ P

theorem inCells (p : ℕ) (x : Site) : x ∈ cells p ↔ p.testBit x.val = true := by
  simp [cells]

theorem val144 (x : Site) : x.val < 144 := ZMod.val_lt _

theorem vdiff (x y : Site) : (x-y).val = (x.val + (144 - y.val)) % 144 := by
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (val144 y).le,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
  ring_nf

theorem vneg (x : Site) : (-x).val = (144 - x.val) % 144 := by
  simpa only [zero_sub, ZMod.val_zero, zero_add] using vdiff 0 x

theorem fitsAdd {p : ℕ} (hp : Fits 144 p) (x : Site) :
    Fits 144 (Nat.lor p (Nat.shiftLeft 1 x.val)) := by
  intro j hj
  change (p ||| (1 <<< x.val)).testBit j = true at hj
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at hj
  rcases hj with h | h
  · exact hp j h
  · exact h ▸ val144 x

theorem cellAdd (p : ℕ) (x : Site) : cells (Nat.lor p (Nat.shiftLeft 1 x.val)) =
    insert x (cells p) := by
  ext y
  rw [inCells, mem_insert, inCells]
  change (p ||| (1 <<< x.val)).testBit y.val = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, (ZMod.val_injective 144).eq_iff, eq_comm (a := x), or_comm]

theorem reflAdd {p r : ℕ} (hr : reflected (cells p) r) (x : Site) :
    reflected (insert x (cells p)) (Nat.lor r (Nat.shiftLeft 1 (-x).val)) := by
  intro y
  rw [← inCells, cellAdd, mem_insert, mem_insert, inCells, hr, neg_eq_iff_eq_neg]

theorem slideBit {p i d : ℕ} (hp : Fits 144 p) (hi : i < 144) (hd : d ≤ 144) :
    (slide p d).testBit i = true ↔ p.testBit ((i+d)%144) = true := by
  change (((p ||| p <<< 144) >>> d) &&& allBits).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, bitAll, and_iff_left hi,
    Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  by_cases he : d+i < 144
  · have hm : (i+d)%144 = d+i := by omega
    simp [he.not_ge, hm]
  · have hn : p.testBit (d+i) = false := Bool.eq_false_iff.mpr (fun h => he (hp _ h))
    have hm : (i+d)%144 = d+i-144 := by omega
    simp [hn, Nat.le_of_not_lt he, hm]

theorem slideCell {p d : ℕ} (hp : Fits 144 p) (hd : d ≤ 144) (x : Site) :
    (slide p d).testBit x.val = true ↔ x + d ∈ cells p := by
  rw [slideBit hp (val144 x) hd, inCells, ZMod.val_add, ZMod.val_natCast]
  simp [Nat.add_mod_mod]

def Near (P : Finset Site) (d : ℕ) (x : Site) : Prop :=
  (x + d ∈ P) ∨ (x - d ∈ P)

theorem haloCell {p d : ℕ} (hp : Fits 144 p) (hd : d ≤ 144) (x : Site) :
    (halo p d).testBit x.val = true ↔ Near (cells p) d x := by
  unfold halo Near
  rw [Nat.lor_eq, Nat.sub_eq, Nat.testBit_or, Bool.or_eq_true,
    slideCell hp hd, slideCell hp (Nat.sub_le _ _), Nat.cast_sub hd, ZMod.natCast_self]
  simp [sub_eq_add_neg]

theorem nearIff (P : Finset Site) (d : ℕ) (x : Site) :
    Near P d x ↔ ∃ y ∈ P, x + d = y ∨ y + d = x := by
  unfold Near
  constructor
  · rintro (ha|ha)
    · exact ⟨_, ha, Or.inl rfl⟩
    · exact ⟨_, ha, Or.inr (sub_add_cancel _ _)⟩
  · rintro ⟨y, hy, he|he⟩
    · exact Or.inl (he.symm ▸ hy)
    · exact Or.inr (by rw [← he, add_sub_cancel_right]; exact hy)

theorem slideFits (p j : ℕ) : Fits 144 (slide p j) := by
  intro i hi
  rw [slide, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, bitAll] at hi
  exact hi.2

theorem fitsOr {a b : ℕ} (ha : Fits 144 a) (hb : Fits 144 b) : Fits 144 (Nat.lor a b) := by
  intro i hi
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem holes_ok {p k : ℕ} (hp : Fits 144 p) (hk : k ≤ 144)
    (x : Site) (h1 : x ∉ cells p) (h2 : x + k ∉ cells p)
    (h3 : ¬Near (cells p) k x) (h4 : ¬Near (cells p) k (x+k)) :
    (holes p (halo p k) k).testBit x.val = true := by
  let a := Nat.lor p (halo p k)
  have ha : Fits 144 a := fitsOr hp (fitsOr (slideFits _ _) (slideFits _ _))
  have hh (z : Site) : a.testBit z.val = true ↔ z ∈ cells p ∨ Near (cells p) k z := by
    dsimp only [a]
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, haloCell hp hk, inCells]
  have h5 : a.testBit x.val = false := Bool.eq_false_iff.mpr (fun hv => ((hh x).mp hv).elim h1 h3)
  have h6 : (slide a k).testBit x.val = false := Bool.eq_false_iff.mpr
    (by intro hv; rw [slideCell ha hk, inCells, hh] at hv; exact hv.elim h2 h4)
  have h7 := (bitAll _).mpr (val144 x)
  change (allBits ^^^ (a ||| slide a k)).testBit x.val = true
  rw [Nat.testBit_xor, Nat.testBit_or, h7, h5, h6]
  rfl

theorem cost_ok (n : ℕ) {p : ℕ} (hp : Fits 144 p) (hn : (cells p).card = n)
    (x : Site) : crossCost x.val n p = ∑ z ∈ cells p, weight (x-z).val := by
  induction n generalizing p with
  | zero =>
    rw [card_eq_zero.mp hn, sum_empty]
    rfl
  | succ n ih =>
    have hne : p ≠ 0 := by
      rintro rfl
      simp [cells] at hn
    obtain ⟨hbit, hdel⟩ := pos_spec hp hne
    let y : Site := fstBit p
    have he : y.val = fstBit p := ZMod.val_natCast_of_lt (hp _ hbit)
    have hy : y ∈ cells p := (inCells _ _).mpr (by rw [he]; exact hbit)
    have hu : cells (cut p) = (cells p).erase y := by
      ext z
      rw [inCells, mem_erase, inCells, hdel, ← he, and_comm, ne_eq, ne_eq,
        (ZMod.val_injective 144).eq_iff]
    have hcard : (cells (cut p)).card = n := by
      rw [hu, card_erase_of_mem hy, hn]
      omega
    have hb : Nat.beq p 0 = false := Bool.eq_false_iff.mpr (by simp [hne])
    change Bool.rec (motive := fun _ => ℕ)
      (weight ((x.val + (144 - fstBit p)) % 144) + crossCost x.val n (cut p))
      0 (Nat.beq p 0) = _
    rw [hb, ih hp.cut hcard, hu, ← he, ← vdiff]
    exact add_sum_erase _ (fun z => weight (x-z).val) hy

end
end StickSearch

-- S27Shift
namespace StickSearch
noncomputable section
open Finset

-- A frame stores the selected points, their reflection, remaining
-- distances, internal energy, number selected and outside height budget.
structure Frame where
  p : ℕ
  r : ℕ
  u : ℕ
  e : ℕ
  n : ℕ
  b : ℕ

def Frame.run (s : Frame) (f : Walk) := f s.p s.r s.u s.e s.n s.b

def Frame.hit (s : Frame) (i : ℕ) :=
  Nat.lor (slide s.p ((i + 99) % 144)) (slide s.r ((243-i) % 144))

def Frame.take (s : Frame) (i k : ℕ) : Frame :=
  ⟨Nat.lor s.p (Nat.shiftLeft 1 i),
   Nat.lor s.r (Nat.shiftLeft 1 ((144 - i)%144)),
   Nat.xor s.u (Nat.land s.u (s.hit i)), s.e + crossCost i s.n s.p,
   s.n+1, s.b-k⟩

def Frame.drop (s : Frame) : Frame := {s with u := cut s.u}

structure Valid (H : Site → ℕ) (s : Frame) : Prop where
  fp : Fits 144 s.p
  fr : Fits 144 s.r
  fu : Fits 45 s.u
  rev : reflected (cells s.p) s.r
  size : (cells s.p).card = s.n
  cost : 2 * s.e = pairCost (cells s.p)
  missing : NoPair (cells s.p) s.u
  cov : Covered H s.u
  budget : (∑ x ∈ (cells s.p)ᶜ, H x) ≤ s.b

theorem validDrop {s : Frame} {H : Site → ℕ} (h : Valid H s) (hn : s.u ≠ 0) :
    Valid H s.drop := by
  have hh (d : ℕ) (hd : label (cut s.u) d) := (((labelTop h.fu hn).2.2 d).mp hd).1
  exact ⟨h.fp, h.fr, h.fu.cut, h.rev, h.size, h.cost, fun d hd => h.missing d (hh d hd),
    fun d hd => h.cov d (hh d hd), h.budget⟩

theorem hitCell {s : Frame} {H : Site → ℕ} (h : Valid H s) (x : Site)
    {d : ℕ} (hd : d ≤ 45) :
    (s.hit x.val).testBit (45-d) = true ↔ Near (cells s.p) d x := by
  let y : Site := ((45-d : ℕ) : Site)
  have hy : y.val = 45-d := ZMod.val_natCast_of_lt (by omega)
  have hv := val144 x
  have h1 : y + (((x.val+99)%144 : ℕ) : Site) = x - d := by
    dsimp only [y, Site]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub hd]
    calc
      _ = x - d + (144 : ZMod 144) := by push_cast; ring
      _ = x - d := by rw [show (144 : ZMod 144) = 0 by decide, add_zero]
  have h2 : y + (((243-x.val)%144 : ℕ) : Site) = -(x + d) := by
    dsimp only [y, Site]
    rw [ZMod.natCast_mod, Nat.cast_sub hd, Nat.cast_sub (by omega : x.val ≤ 243),
      ZMod.natCast_zmod_val]
    calc
      _ = -(x + d) + (288 : ZMod 144) := by push_cast; ring
      _ = -(x + d) := by rw [show (288 : ZMod 144) = 0 by decide, add_zero]
  unfold Frame.hit Near
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, ← hy,
    slideCell h.fp (Nat.mod_lt _ (by decide : 0 < 144)).le,
    slideCell h.fr (Nat.mod_lt _ (by decide : 0 < 144)).le, h1, h2,
    inCells s.r, h.rev, neg_neg, or_comm]

theorem stripBit (u a j : ℕ) :
    (Nat.xor u (Nat.land u a)).testBit j = true ↔
    u.testBit j = true ∧ ¬ a.testBit j = true := by
  rw [Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit j <;> cases a.testBit j <;> decide

theorem compInsert (P : Finset Site) (x : Site) (hx : x ∉ P) (H : Site → ℕ) :
    H x + (∑ z ∈ (insert x P)ᶜ, H z) = ∑ z ∈ Pᶜ, H z := by
  have eq : (insert x P)ᶜ = Pᶜ.erase x := by
    ext i
    simp only [mem_compl, mem_insert, mem_erase]
    tauto
  rw [eq]
  exact add_sum_erase _ H (mem_compl.mpr hx)

theorem posStep {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 45) (x : Site) : x + d ≠ x := by
  intro he
  have h : (d : Site) = 0 := add_left_cancel (he.trans (add_zero x).symm)
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : d < 144), ZMod.val_zero] at hh
  omega

theorem validTake {s : Frame} {H : Site → ℕ} (h : Valid H s)
    {x : Site} {k : ℕ} (hx : x ∉ cells s.p) (hk : k ≤ H x) :
    Valid H (s.take x.val k) := by
  have sub (d : ℕ) (hd : label (s.take x.val k).u d) :
      label s.u d ∧ ¬Near (cells s.p) d x := by
    obtain ⟨h1,h2,h3⟩ := hd
    dsimp only [Frame.take] at h3
    rw [stripBit, hitCell h x h2] at h3
    exact ⟨⟨h1,h2,h3.1⟩, h3.2⟩
  constructor
  · exact fitsAdd h.fp x
  · dsimp only [Frame.take]
    rw [← vneg]
    exact fitsAdd h.fr _
  · intro j hj
    dsimp only [Frame.take] at hj
    exact h.fu _ ((stripBit _ _ _).mp hj).1
  · dsimp only [Frame.take]
    rw [cellAdd, ← vneg]
    exact reflAdd h.rev x
  · dsimp only [Frame.take]
    rw [cellAdd, card_insert_of_notMem hx, h.size]
  · dsimp only [Frame.take]
    rw [cellAdd, pairInsert _ _ hx, Nat.mul_add, h.cost, cost_ok _ h.fp h.size]
  · intro d hd y hy
    obtain ⟨hold, hno⟩ := sub d hd
    dsimp only [Frame.take] at hy
    rw [cellAdd, mem_insert, mem_insert] at hy
    rcases hy with ⟨hy|hy, hz|hz⟩
    · exact posStep hold.1 hold.2.1 y (hz.trans hy.symm)
    · subst y
      exact hno (Or.inl hz)
    · exact hno ((nearIff _ _ _).mpr ⟨y,hy,Or.inr hz⟩)
    · exact h.missing d hold y ⟨hy,hz⟩
  · exact fun d hd => h.cov d (sub d hd).1
  · dsimp only [Frame.take]
    rw [cellAdd]
    have he := (compInsert _ _ hx H).trans_le h.budget
    omega

end
end StickSearch

-- S27Tree
namespace StickSearch
noncomputable section
open Finset

def Frame.k (s : Frame) := top s.u
def Frame.single (s : Frame) (i : ℕ) := s.drop.take i s.k
def Frame.double (s : Frame) (i : ℕ) :=
  (s.single i).take ((i+s.k)%144) s.k
def Frame.front (s : Frame) := halo s.p s.k

theorem allFits : Fits 144 allBits := fun i => (bitAll i).mp

end
end StickSearch

-- Spill
namespace StickSearch
noncomputable section
open Finset

abbrev board (x y : ℕ → Site) : Finset (Site × Site) :=
  (Icc 1 47).biUnion fun k =>
    ({x k, x k + k} : Finset Site) ×ˢ ((range k).image fun i : ℕ => y k + i)

def high (x : ℕ → Site) (u : Site) : ℕ :=
  ((Icc (1 : ℕ) 47).filter fun k => u ∈ ({x k, x k + k} : Finset Site)).sup id

def slack (x y : ℕ → Site) (u : Site) : ℕ :=
  (univ.filter fun v => (u,v) ∈ board x y).card - high x u

def spill (t h v k : ℕ) : ℕ :=
  let d := (v + 144 - t) % 144
  min k (if d ≤ 72 then d + k - h else 144 - d)

theorem high_le (x : ℕ → Site) (u : Site) : high x u ≤ 47 := by
  exact Finset.sup_le fun k hk => (mem_Icc.mp (mem_filter.mp hk).1).2

theorem le_high {x : ℕ → Site} {u : Site} {k : ℕ} (hk : k ∈ Icc 1 47)
    (hu : u ∈ ({x k, x k + k} : Finset Site)) : k ≤ high x u := by
  exact le_sup (f := id) (mem_filter.mpr ⟨hk, hu⟩)

private def lineCells (x y : ℕ → Site) (u : Site) : Finset Site :=
  univ.filter fun v => (u,v) ∈ board x y

private def segmentCells (t : Site) (k : ℕ) : Finset Site :=
  (range k).image fun i : ℕ => t + i

private theorem segment_card (t : Site) {k : ℕ} (hk : k ≤ 47) :
    (segmentCells t k).card = k := by
  unfold segmentCells
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hv := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt (show i < 144 by omega),
      ZMod.val_natCast_of_lt (show j < 144 by omega)] at hv
  exact hv

private theorem segment_in_line {x y : ℕ → Site} {u : Site} {k : ℕ}
    (hk : k ∈ Icc 1 47) (hu : u ∈ ({x k, x k + k} : Finset Site)) :
    segmentCells (y k) k ⊆ lineCells x y u := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨k, hk, mem_product.mpr ⟨hu, hv⟩⟩⟩

private theorem high_le_line (x y : ℕ → Site) (u : Site) :
    high x u ≤ (lineCells x y u).card := by
  unfold high
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨hb,hu⟩ := mem_filter.mp hk
  change k ≤ _
  exact (segment_card (y k) (mem_Icc.mp hb).2).symm.trans_le
    (card_le_card (segment_in_line hb hu))

theorem card_board (x y : ℕ → Site) :
    (board x y).card = (∑ u, high x u) + ∑ u, slack x y u := by
  have dec : board x y = univ.biUnion fun u : Site =>
      ({u} : Finset Site) ×ˢ lineCells x y u := by
    ext ⟨u,v⟩
    simp [lineCells]
  rw [dec, card_biUnion, ← sum_add_distrib]
  · refine sum_congr rfl fun u _ => ?_
    rw [card_product, card_singleton, one_mul]
    exact (Nat.add_sub_of_le (high_le_line x y u)).symm
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hq
    exact huv ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hq).1))

-- If the second start is in the forward half, use its final e cells.
-- Otherwise use its first e cells. In either case, relative to the
-- longest side they lie between h and 143 without wrapping.
theorem spill_le_slack {x y : ℕ → Site} {u : Site} {h k : ℕ}
    (hh : h ∈ Icc 1 47) (hk : k ∈ Icc 1 47)
    (uh : u ∈ ({x h, x h + h} : Finset Site))
    (uk : u ∈ ({x k, x k + k} : Finset Site))
    (kh : k ≤ h) (hm : h = high x u) :
    spill (y h).val h (y k).val k ≤ slack x y u := by
  let d := (y k - y h).val
  let e := min k (if d ≤ 72 then d + k - h else 144 - d)
  let b := if d ≤ 72 then k - e else 0
  have deq : d = ((y k).val + 144 - (y h).val) % 144 := by
    have := val144 (y h)
    unfold d
    rw [vdiff, show (y k).val + (144 - (y h).val) =
      (y k).val + 144 - (y h).val by omega]
  have heq : spill (y h).val h (y k).val k = e := by
    simp only [spill, e, deq]
  have h47 := (mem_Icc.mp hh).2
  have fit (i : ℕ) (hi : i < e) :
      b + i < k ∧ h ≤ d + (b + i) ∧ d + (b + i) < 144 := by
    by_cases hd : d ≤ 72
    · simp only [b,e,if_pos hd] at hi ⊢
      omega
    · simp only [b,e,if_neg hd] at hi ⊢
      omega
  let f (i : ℕ) := y k + ((b + i : ℕ) : Site)
  have val (i : ℕ) (hi : i < e) : (f i - y h).val = d + (b + i) := by
    obtain ⟨hlt,_,htop⟩ := fit i hi
    have move : f i - y h = (y k - y h) + ((b + i : ℕ) : Site) := by
      unfold f
      ring
    rw [move, ZMod.val_add, ZMod.val_natCast_of_lt (show b + i < 144 by omega),
      Nat.mod_eq_of_lt htop]
  have htail : (range e).card ≤ (lineCells x y u \ segmentCells (y h) h).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      obtain ⟨hlt,hfar,_⟩ := fit i hi'
      refine mem_sdiff.mpr ⟨segment_in_line hk uk ?_, ?_⟩
      · exact mem_image.mpr ⟨b+i, mem_range.mpr hlt, rfl⟩
      · intro he
        obtain ⟨j,hj,heq'⟩ := mem_image.mp he
        have hj' := mem_range.mp hj
        have hval := val i hi'
        change y h + (j : Site) = f i at heq'
        rw [← heq', add_sub_cancel_left,
          ZMod.val_natCast_of_lt (show j < 144 by omega)] at hval
        omega
    · intro i hi j hj hij
      have hv := congrArg (fun z : Site => (z - y h).val) hij
      change (f i - y h).val = (f j - y h).val at hv
      rw [val i (mem_range.mp hi), val j (mem_range.mp hj)] at hv
      omega
  rw [card_range, card_sdiff_of_subset (segment_in_line hh uh), segment_card _ h47] at htail
  rw [heq]
  change e ≤ (lineCells x y u).card - high x u
  rw [← hm]
  exact htail

end
end StickSearch

-- FInterface
namespace StickSearch
noncomputable section
open Finset

def endsY (y : ℕ → Site) (D : Finset ℕ) := D.biUnion fun k => ({y k, y k + k} : Finset Site)

def FBlocks (y : ℕ → Site) (d : ℕ) (G : Finset (Finset Site)) : Prop :=
  (∀ A ∈ G, 2 ≤ A.card) ∧ (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
  G.biUnion id = endsY y (Icc d 47) ∧
  (∀ k ∈ Icc d 47, ∃ A ∈ G, y k ∈ A ∧ y k + k ∈ A)

def FNum (d n c : ℕ) : Prop :=
  let a := n - 2 * (c - 1)
  1 ≤ c ∧ 2 * c ≤ n ∧
  (∑ k ∈ Icc d 47, weight k) ≤ 1947 * (a*a + 4*(c-1)) ∧
  (d ≥ 24 → 48-d ≤ a*a/4 + (c-1)) ∧
  48-d ≤ a*(a-1)/2 + (c-1)

end
end StickSearch

-- FWidth
namespace StickSearch
noncomputable section
open Finset

private theorem natCount {α : Type} (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ j ∈ A, if p j then 1 else 0) = (A.filter p).card := by
  rw [sum_boole,Nat.cast_id]

def arcX (t : Site) (k : ℕ) : Finset Site :=
  (range k).image fun j : ℕ => t + j

def ribbon (x : ℕ → Site) : Finset Site :=
  (Icc 1 47).biUnion fun k => arcX (x k) k

theorem arcX_card (t : Site) {k : ℕ} (hk : k ≤ 47) :
    (arcX t k).card = k := by
  unfold arcX
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  have iu := mem_range.mp hi
  have ju := mem_range.mp hj
  have h := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (show i < 144 by omega),
      ZMod.val_natCast_of_lt (show j < 144 by omega)] at h
  exact h

private def rowY (x y : ℕ → Site) (t : Site) :=
  univ.filter fun u => (u,t) ∈ board y x

private theorem sizeRows (x y : ℕ → Site) :
    (board y x).card = ∑ t, (rowY x y t).card := by
  have he : board y x = univ.biUnion fun t : Site => rowY x y t ×ˢ ({t} : Finset Site) := by
    ext ⟨u,v⟩
    simp [rowY]
  rw [he, card_biUnion]
  · simp only [card_product, card_singleton, mul_one]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hq
    exact huv ((mem_singleton.mp (mem_product.mp hp).2).symm.trans
      (mem_singleton.mp (mem_product.mp hq).2))

theorem forestWidth (x y : ℕ → Site) {F : Finset ℕ} (hF : F ⊆ Icc 1 47)
    (hD : ∀ D ⊆ F, D.Nonempty → D.card < (endsY y D).card) :
    (∑ k ∈ F, k) + (ribbon x).card ≤ (board y x).card := by
  let T := fun t : Site => F.filter fun k => t ∈ arcX (x k) k
  have rows (t : Site) :
      (T t).card + (if t ∈ ribbon x then 1 else 0) ≤ (rowY x y t).card := by
    have sub : endsY y (T t) ⊆ rowY x y t := by
      intro u h
      obtain ⟨k,hk,hu⟩ := mem_biUnion.mp h
      obtain ⟨hs,ht⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨k,hF hs,mem_product.mpr ⟨hu,ht⟩⟩⟩
    by_cases ht : t ∈ ribbon x
    · rw [if_pos ht]
      rcases (T t).eq_empty_or_nonempty with he|hn
      · obtain ⟨k,hk,htk⟩ := mem_biUnion.mp ht
        rw [he, card_empty, zero_add]
        exact card_pos.mpr ⟨y k, mem_filter.mpr ⟨mem_univ _,
          mem_biUnion.mpr ⟨k,hk,mem_product.mpr ⟨by simp,htk⟩⟩⟩⟩
      · exact (hD _ (filter_subset _ _) hn).trans_le (card_le_card sub)
    · rw [if_neg ht, add_zero]
      rcases (T t).eq_empty_or_nonempty with he|hn
      · simp [he]
      · exact (hD _ (filter_subset _ _) hn).le.trans (card_le_card sub)
  have counted : ∑ t, (T t).card = ∑ k ∈ F, k := by
    simp only [T, ← natCount]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [natCount, filter_mem_eq_inter, univ_inter]
    exact arcX_card _ (mem_Icc.mp (hF hk)).2
  have h := sum_le_sum (s := (univ : Finset Site)) (fun t _ => rows t)
  rw [sum_add_distrib, counted, natCount, filter_mem_eq_inter, univ_inter, ← sizeRows] at h
  exact h

private theorem countHeight {b : ℕ} (hb : b ≤ 47) :
    (∑ d ∈ Icc (1 : ℕ) 47, if d ≤ b then 1 else 0) = b := by
  have hs : ((Icc (1 : ℕ) 47).filter fun d => d ≤ b) = Icc 1 b := by
    ext d
    simp only [mem_filter, mem_Icc]
    omega
  rw [natCount, hs, Nat.card_Icc]
  omega

theorem countForest {F : Finset ℕ} (hF : F ⊆ Icc 1 47) :
    (∑ d ∈ Icc 1 47, (F ∩ Icc d 47).card) = ∑ k ∈ F, k := by
  have he (d : ℕ) : F ∩ Icc d 47 = F.filter fun k => d ≤ k := by
    ext k
    simp only [mem_inter, mem_Icc, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(mem_Icc.mp (hF h.1)).2⟩⟩
  simp only [he, ← natCount]
  rw [sum_comm]
  exact sum_congr rfl fun _ hk => countHeight (mem_Icc.mp (hF hk)).2

theorem countVertices (y : ℕ → Site) :
    (∑ d ∈ Icc 1 47, (endsY y (Icc d 47)).card) = ∑ u, high y u := by
  have he (d : ℕ) (hd : d ∈ Icc 1 47) :
      endsY y (Icc d 47) = univ.filter fun u => d ≤ high y u := by
    have hl := (mem_Icc.mp hd).1
    ext u
    rw [mem_filter, and_iff_right (mem_univ _), endsY, mem_biUnion]
    constructor
    · rintro ⟨k,hk,hu⟩
      have ⟨h₁,h₂⟩ := mem_Icc.mp hk
      exact h₁.trans (le_high (mem_Icc.mpr ⟨hl.trans h₁,h₂⟩) hu)
    · intro h
      have lt : d-1 < high y u := by omega
      obtain ⟨k,hk,hgt⟩ := Finset.lt_sup_iff.mp lt
      obtain ⟨hp,hu⟩ := mem_filter.mp hk
      change d-1 < k at hgt
      exact ⟨k,mem_Icc.mpr ⟨by omega,(mem_Icc.mp hp).2⟩,hu⟩
  calc
    _ = ∑ d ∈ Icc 1 47, ∑ u, if d ≤ high y u then 1 else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [he d hd, natCount]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => countHeight (high_le y u)

end
end StickSearch

-- FSpan
namespace StickSearch
noncomputable section
open Finset

def reachesBand (x : ℕ → Site) (k l r : ℕ) : Prop :=
  47 + k ≤ (ribbon x).card ∨
  ∀ j : ℕ, j < 144 → j < r ∨ 144 ≤ j + l → (j : Site) ∈ ribbon x

def rimX (i : ℕ) : ℕ := Bool.rec (Nat.sub 144 i) 0 (Nat.ble i 95)
def portX (i : ℕ) : ℕ := Bool.rec 0 i (Nat.ble i 95)
def widerX (l i : ℕ) : ℕ := Bool.rec l i (Nat.ble l i)

theorem rimX_eq (i) : rimX i = if i ≤ 95 then 0 else 144 - i := by
  unfold rimX
  by_cases h : i ≤ 95
  · rw [Nat.ble_eq.mpr h, if_pos h]
  · rw [show Nat.ble i 95 = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h, if_neg h]
    rfl

theorem portX_eq (i) : portX i = if i ≤ 95 then i else 0 := by
  unfold portX
  by_cases h : i ≤ 95
  · rw [Nat.ble_eq.mpr h, if_pos h]
  · rw [show Nat.ble i 95 = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h, if_neg h]

theorem widerX_eq (l i) : widerX l i = max l i := by
  unfold widerX
  by_cases h : l ≤ i
  · rw [Nat.ble_eq.mpr h,max_eq_right h]
  · rw [show Nat.ble l i = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h,max_eq_left (le_of_not_ge h)]

variable {x : ℕ → Site} {k j l r : ℕ}

private theorem underRibbon (h : k ∈ Icc 1 47) : arcX (x k) k ⊆ ribbon x :=
  fun _ hu => mem_biUnion.mpr ⟨k,h,hu⟩

theorem arc_index {t : Site} (hj : j < 144) (hs : t.val ≤ j ∧ j < t.val+k ∨ j + 144 < t.val+k) :
    (j : Site) ∈ arcX t k := by
  have ht := val144 t
  refine mem_image.mpr ⟨(j + 144 - t.val)%144, mem_range.mpr ?_,?_⟩
  · omega
  · apply ZMod.val_injective 144
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : (j + 144 - t.val)%144 < 144),
        ZMod.val_natCast_of_lt hj]
    omega

theorem meets47 (hx : x 47 = 0) (hk : k ∈ Icc 1 47)
    (hu : (ribbon x).card < 47+k) :
    (x k).val < 47 ∨ 144 < (x k).val + k := by
  by_contra h
  have ht := val144 (x k)
  have hdis : Disjoint (arcX (x 47) 47) (arcX (x k) k) := by
    rw [disjoint_left]
    intro u hu1 hu2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu1
    obtain ⟨j,hj,e⟩ := mem_image.mp hu2
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hv := congrArg ZMod.val e
    rw [hx,zero_add,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : j < 144),
        ZMod.val_natCast_of_lt (by omega : i < 144)] at hv
    omega
  have he := card_le_card (union_subset (underRibbon (x:=x) (by decide : 47 ∈ Icc 1 47))
    (underRibbon hk))
  rw [card_union_of_disjoint hdis, arcX_card _ (by decide), arcX_card _ (mem_Icc.mp hk).2] at he
  omega

theorem raises (hx : x 47 = 0) (hu : (ribbon x).card < 47+k) (h1 : 1 ≤ k)
    {u : Site} (hw : k ≤ high x u) (hj : j < 144) (hj' : 47 ≤ j)
    (hp : j < portX u.val ∨ 144 ≤ j + rimX u.val) : (j : Site) ∈ ribbon x := by
  have hlt : k-1 < high x u := by omega
  obtain ⟨a,ha,hka⟩ := Finset.lt_sup_iff.mp hlt
  obtain ⟨ha,hm⟩ := mem_filter.mp ha
  change k-1 < a at hka
  have h47 := (mem_Icc.mp ha).2
  have ht := val144 (x a)
  have ho := meets47 hx ha (by omega)
  refine underRibbon ha (arc_index hj ?_)
  rw [portX_eq,rimX_eq] at hp
  rcases mem_insert.mp hm with h|h
  · rw [h] at hp
    split_ifs at hp <;> omega
  · rw [mem_singleton] at h
    rw [h,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : a < 144)] at hp
    split_ifs at hp <;> omega

theorem bandStart (hx : x 47 = 0) (hb : (x 46).val ≤ 72) :
    reachesBand x 46 0 (min 93 ((x 46).val + 46)) := by
  by_cases hu : 47+46 ≤ (ribbon x).card
  · exact Or.inl hu
  right
  intro i hi hh
  by_cases h : i < 47
  · apply underRibbon (x:=x) (by decide : 47 ∈ Icc 1 47)
    rw [hx]
    exact arc_index hi (by rw [ZMod.val_zero];omega)
  have hv := meets47 hx (by decide : 46 ∈ Icc 1 47) (by omega)
  apply underRibbon (x:=x) (by decide : 46 ∈ Icc 1 47)
  exact arc_index hi (by omega)

theorem reachesBand.lower {d : ℕ} (h : reachesBand x k l r) (hd : d ≤ k) :
    reachesBand x d l r := by
  rcases h with hu|hs
  · exact .inl (by omega)
  · exact .inr hs

theorem reachesBand.add (h : reachesBand x k l r) (hx : x 47 = 0) (hr : 47 ≤ r)
    (h1 : 1 ≤ k) {u : Site} (hu : k ≤ high x u) :
    reachesBand x k (widerX l (rimX u.val)) (widerX r (portX u.val)) := by
  by_cases ht : 47 + k ≤ (ribbon x).card
  · exact Or.inl ht
  right
  intro i hi hv
  rw [widerX_eq,widerX_eq] at hv
  by_cases ho : i < r ∨ 144 ≤ i + l
  · exact h.resolve_left ht i hi ho
  · exact raises hx (lt_of_not_ge ht) h1 hu hi (by omega) (by omega)

theorem reachesBand.size (h : reachesBand x k l r) (hl : l ≤ 48) (hr : r ≤ 95) :
    min (47+k) (l+r) ≤ (ribbon x).card := by
  rcases h with h|h
  · exact (min_le_left _ _).trans h
  have sub : ((range r ∪ Ico (144-l) 144).image (fun i : ℕ => (i : Site))) ⊆ ribbon x := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    simp only [mem_union,mem_range,mem_Ico] at hi
    exact h i (by omega) (by omega)
  have hcard := card_le_card sub
  have dis : Disjoint (range r) (Ico (144-l) 144) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_range,mem_Ico] at hi hj
    omega
  rw [card_image_of_injOn, card_union_of_disjoint dis,card_range,Nat.card_Ico] at hcard
  · omega
  · intro i hi j hj he
    simp only [mem_coe, mem_union, mem_range, mem_Ico] at hi hj
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : i<144),ZMod.val_natCast_of_lt (by omega : j<144)] at hv
    exact hv

end
end StickSearch

-- QBand
namespace StickSearch
noncomputable section
open Finset

/-- Either the ribbon already costs q, or it contains the indicated band
    of l cells before zero and r cells starting at zero. -/
def QBand (x : ℕ → Site) (q l r : ℕ) : Prop :=
  q ≤ (ribbon x).card ∨
  ∀ j : ℕ, j < 144 → j < r ∨ 144 ≤ j + l → (j : Site) ∈ ribbon x

namespace QBand

variable {x : ℕ → Site} {q l r : ℕ}

private def spanCells (l r : ℕ) : Finset Site :=
  (range r ∪ Ico (144-l) 144).image (fun i : ℕ => (i : Site))

private theorem span_card (h : l+r ≤ 144) : (spanCells l r).card = l+r := by
  have dis : Disjoint (range r) (Ico (144-l) 144) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_range,mem_Ico] at hi hj
    omega
  unfold spanCells
  rw [card_image_of_injOn,card_union_of_disjoint dis,card_range,Nat.card_Ico]
  · omega
  · intro i hi j hj he
    simp only [mem_coe,mem_union,mem_range,mem_Ico] at hi hj
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : i<144),
        ZMod.val_natCast_of_lt (by omega : j<144)] at hv
    exact hv

private theorem span_sub (h : l+r ≤ 144)
    (hs : ∀ j : ℕ, j < 144 → j < r ∨ 144 ≤ j+l → (j : Site) ∈ ribbon x) :
    spanCells l r ⊆ ribbon x := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  simp only [mem_union,mem_range,mem_Ico] at hi
  exact hs i (by omega) (by omega)

theorem size (h : QBand x q l r) (hl : l ≤ 48) (hr : r ≤ 95) :
    min q (l+r) ≤ (ribbon x).card := by
  rcases h with h|hs
  · exact (min_le_left _ _).trans h
  have hb : l+r ≤ 144 := by omega
  exact (min_le_right _ _).trans ((span_card hb).symm.trans_le
    (card_le_card (span_sub hb hs)))

-- If the entire new arc lay in the gap, its length would have to be
-- paid on top of l+r. No shared start or special root is required.
private theorem meets {a : ℕ} (ha : a ∈ Icc 1 47)
    (hb : l+r ≤ 144) (hs : spanCells l r ⊆ ribbon x)
    (hc : (ribbon x).card < l+r+a) :
    (x a).val < r ∨ 144 < (x a).val+a+l := by
  have h47 := (mem_Icc.mp ha).2
  by_contra h
  have dis : Disjoint (spanCells l r) (arcX (x a) a) := by
    rw [disjoint_left]
    intro u hu hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,e⟩ := mem_image.mp hw
    simp only [mem_union,mem_range,mem_Ico] at hi
    have hj' := mem_range.mp hj
    have hv := congrArg ZMod.val e
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : j < 144),
        ZMod.val_natCast_of_lt (by omega : i < 144)] at hv
    omega
  have sub : arcX (x a) a ⊆ ribbon x := fun _ hu => mem_biUnion.mpr ⟨a,ha,hu⟩
  have he := card_le_card (union_subset hs sub)
  rw [card_union_of_disjoint dis,span_card hb,arcX_card _ h47] at he
  exact Nat.not_lt_of_ge he hc

-- The cut between residues 95 and 96 cannot be crossed in a way that
-- reverses the direction of an extension. Either such crossing already
-- covers 96 cells, or the added arc was disjoint from the old span.
private theorem sides {a : ℕ} (ha : a ∈ Icc 1 47)
    (hs : ∀ j : ℕ, j < 144 → j < r ∨ 144 ≤ j+l → (j : Site) ∈ ribbon x)
    (hr : 47 ≤ r) (hc : (ribbon x).card < 93) :
    ((x a).val < r → (x a).val+a ≤ 95) ∧
    (144 < (x a).val+a+l → 95 < (x a).val) := by
  have sub : arcX (x a) a ⊆ ribbon x := fun _ hu => mem_biUnion.mpr ⟨a,ha,hu⟩
  constructor
  · intro ht
    by_contra h
    have cover : spanCells 0 96 ⊆ ribbon x := by
      apply span_sub (by decide)
      intro j hj he
      by_cases ho : j < r
      · exact hs j hj (.inl ho)
      exact sub (arc_index hj (by omega))
    have he := card_le_card cover
    rw [span_card (by decide)] at he
    omega
  · intro ht
    by_contra h
    have cover : spanCells 49 47 ⊆ ribbon x := by
      apply span_sub (by decide)
      intro j hj he
      by_cases ho : j < r ∨ 144 ≤ j+l
      · exact hs j hj ho
      exact sub (arc_index hj (by omega))
    have he := card_le_card cover
    rw [span_card (by decide)] at he
    omega

theorem add {k : ℕ} {u : Site} (h : QBand x q l r) (hq : q ≤ 93)
    (hl : l ≤ 48) (hr : 47 ≤ r) (hu : r ≤ 95) (h1 : 1 ≤ k) (hw : k ≤ high x u) :
    QBand x (min q (l+r+k)) (widerX l (rimX u.val)) (widerX r (portX u.val)) := by
  by_cases hc : min q (l+r+k) ≤ (ribbon x).card
  · exact .inl hc
  have hs := h.resolve_left (by omega)
  have hlt : k-1 < high x u := by omega
  obtain ⟨a,ha,hka⟩ := Finset.lt_sup_iff.mp hlt
  obtain ⟨ha,hm⟩ := mem_filter.mp ha
  change k-1 < a at hka
  have h47 := (mem_Icc.mp ha).2
  have ht := val144 (x a)
  have hh : l+r ≤ 144 := by omega
  have ho := meets ha hh (span_sub hh hs) (by omega)
  have ⟨right,left⟩ := sides ha hs hr (by omega)
  right
  intro j hj hp
  by_cases old : j < r ∨ 144 ≤ j+l
  · exact hs j hj old
  rw [widerX_eq,widerX_eq,portX_eq,rimX_eq] at hp
  refine mem_biUnion.mpr ⟨a,ha,arc_index hj ?_⟩
  rcases mem_insert.mp hm with h|h
  · rw [h] at hp
    split_ifs at hp <;> omega
  · rw [mem_singleton] at h
    rw [h,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : a < 144)] at hp
    split_ifs at hp <;> omega

end QBand
end
end StickSearch

-- StarMantel
namespace StickSearch
noncomputable section

open Finset

def edgeCap (k d m : ℕ) : ℕ :=
  if k < 2*d then m*m/4 else m*(m-1)/2

-- Adapted from @justinehler's mantel_level_ge_24 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/a477e4f74600d919d4686561cd1d0b33c9c436df/reductions/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.lean#L332-L522
-- For a narrow band, no three signed steps sum to zero mod 144:
-- three forward steps are below 144, and two outweigh a single reverse step.
private theorem noTriangleSteps {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 45)
    (hshort : k < 2*d) (a b c : ℕ)
    (ha : (d ≤ a ∧ a ≤ k) ∨ (144 - k ≤ a ∧ a ≤ 144 - d))
    (hb : (d ≤ b ∧ b ≤ k) ∨ (144 - k ≤ b ∧ b ≤ 144 - d))
    (hc : (d ≤ c ∧ c ≤ k) ∨ (144 - k ≤ c ∧ c ≤ 144 - d))
    (hz : (a + b + c) % 144 = 0) : False := by
  have hsum : a + b + c = 144 ∨ a + b + c = 288 := by
    have h₁ : 0 < a ∧ a < 144 := by omega
    have h₂ : 0 < b ∧ b < 144 := by omega
    have h₃ : 0 < c ∧ c < 144 := by omega
    have hdiv := Nat.mod_add_div (a + b + c) 144
    rw [hz, zero_add] at hdiv
    have cases : (a + b + c) / 144 = 1 ∨ (a + b + c) / 144 = 2 := by omega
    rcases cases with h|h <;> rw [h] at hdiv <;> omega
  clear hz
  omega

-- In either case each label costs two oriented edges on the chosen sites.
theorem internalEdgeCap (A : Finset Site) (D : Finset ℕ) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ 45) (hD : D ⊆ Icc d k)
    (hc : ∀ j ∈ D, ∃ u ∈ A, u + (j : Site) ∈ A) :
    D.card ≤ edgeCap k d A.card := by
  by_cases hD0 : D.card = 0
  · rw [hD0]
    exact Nat.zero_le _
  have hb : ∀ j ∈ D, d ≤ j ∧ j ≤ k := fun j hj => mem_Icc.mp (hD hj)
  let isEdge (u v : Site) : Prop := (v - u).val ∈ D ∨ (u - v).val ∈ D
  let E := (A ×ˢ A).filter fun p => isEdge p.1 p.2
  let N (u : Site) := A.filter fun v => isEdge u v
  have hsymm (u v : Site) : isEdge u v ↔ isEdge v u := by
    exact or_comm
  have hneg (u v : Site) (h : (v - u).val ∈ D) :
      (u - v).val = 144 - (v - u).val := by
    have hp := hb _ h
    have hn : v - u ≠ 0 := ZMod.val_pos.mp (by omega)
    rw [← neg_sub v u, ZMod.neg_val, if_neg hn]
  have hE_lb : 2 * D.card ≤ E.card := by
    let flipDist (d : ℕ) := 144 - d
    let diff (p : Site × Site) := (p.2 - p.1).val
    have hpair (d : ℕ) (hd : d ∈ D) :
        d ∈ E.image diff ∧ flipDist d ∈ E.image diff := by
      obtain ⟨u, hu, hv⟩ := hc d hd
      let v := u + (d : Site)
      have hlim := hb d hd
      have hvu : (v - u).val = d := by
        have hdiff : v - u = (d : Site) := by
          unfold v
          ring
        rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      have h : (v - u).val ∈ D := by
        rw [hvu]
        exact hd
      constructor
      · exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, Or.inl h⟩, hvu⟩
      · refine mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, Or.inr h⟩, ?_⟩
        change (u - v).val = 144 - d
        rw [hneg u v h, hvu]
    have hdis : Disjoint D (D.image flipDist) := by
      rw [disjoint_left]
      intro x hx hrev
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hrev
      have h₁ := hb d hd
      have h₂ := hb _ hx
      unfold flipDist at h₂
      omega
    have hinj : Set.InjOn flipDist ↑D := by
      intro x hx y hy heq
      have h₁ := hb x hx
      have h₂ := hb y hy
      unfold flipDist at heq
      omega
    have hsub : D ∪ D.image flipDist ⊆ E.image diff := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (hpair x h).1
      · obtain ⟨d, hd, rfl⟩ := mem_image.mp h
        exact (hpair d hd).2
    have hcount := (card_le_card hsub).trans card_image_le
    rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at hcount
    omega
  unfold edgeCap
  by_cases hshort : k < 2*d
  case neg =>
    rw [if_neg hshort, Nat.mul_sub, Nat.mul_one]
    have hzero : 0 ∉ D := by
      intro h
      have := hb 0 h
      omega
    have hsub : E ⊆ A.offDiag := by
      rintro ⟨u,v⟩ hp
      obtain ⟨hA,h⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp hA
      refine mem_offDiag.mpr ⟨hu,hv,?_⟩
      change u ≠ v
      rintro rfl
      simp [isEdge, hzero] at h
    have hbound := card_le_card hsub
    rw [offDiag_card] at hbound
    omega
  rw [if_pos hshort]
  have hrange (u v : Site) (h : isEdge u v) :
      (d ≤ (v - u).val ∧ (v - u).val ≤ k) ∨
      (144 - k ≤ (v - u).val ∧ (v - u).val ≤ 144 - d) := by
    rcases h with h | h
    · exact Or.inl (hb _ h)
    · right
      rw [hneg v u h]
      have := hb _ h
      omega
  have hno_tri (u v : Site) (huv : isEdge u v) : Disjoint (N u) (N v) := by
    rw [disjoint_left]
    intro w hwu hwv
    have huw : isEdge u w := (mem_filter.mp hwu).2
    have hvw : isEdge v w := (mem_filter.mp hwv).2
    apply noTriangleSteps hd hk hshort _ _ _ (hrange u v huv) (hrange v w hvw) (hrange w u ((hsymm u w).mp huw))
    have hz : (((v - u).val + (w - v).val + (u - w).val : ℕ) : Site) = 0 := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    rw [← ZMod.val_natCast, hz, ZMod.val_zero]
  have hdeg_sum (p : Site × Site) (hp : p ∈ E) :
      (N p.1).card + (N p.2).card ≤ A.card := by
    have huv : isEdge p.1 p.2 := (mem_filter.mp hp).2
    rw [← card_union_of_disjoint (hno_tri p.1 p.2 huv)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Count each vertex once for each directed edge starting there.
  have hsum (f : Site → ℕ) :
      ∑ p ∈ E, f p.1 = ∑ u ∈ A, (N u).card * f u := by
    unfold E
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (∑ v ∈ A, if isEdge u v then f u else 0) = _
    rw [← Finset.sum_filter (fun v => isEdge u v) (fun _ => f u), Finset.sum_const, smul_eq_mul]
  have hE_card : E.card = ∑ u ∈ A, (N u).card := by
    simpa using hsum (fun _ => 1)
  have hsum1 : ∑ p ∈ E, (N p.1).card = ∑ u ∈ A, (N u).card ^ 2 := by
    simpa only [sq] using hsum (fun u => (N u).card)
  have hsum2 : ∑ p ∈ E, (N p.2).card = ∑ u ∈ A, (N u).card ^ 2 := by
    rw [← hsum1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · intro p _
      rfl
  have h2sum_sq : 2 * ∑ u ∈ A, (N u).card ^ 2 ≤ E.card * A.card := by
    have h := Finset.sum_le_sum hdeg_sum
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, smul_eq_mul] at h
    omega
  have hcs : E.card ^ 2 ≤ A.card * ∑ u ∈ A, (N u).card ^ 2 := by
    rw [hE_card]
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => ((N u).card : ℤ))
    exact_mod_cast h
  have hE_pos : 0 < E.card := by omega
  have h2E_le : 2 * E.card ≤ A.card ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    calc
      _ = 2 * E.card ^ 2 := by ring
      _ ≤ 2 * (A.card * ∑ u ∈ A, (N u).card ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = A.card * (2 * ∑ u ∈ A, (N u).card ^ 2) := by ring
      _ ≤ A.card * (E.card * A.card) := Nat.mul_le_mul_left A.card h2sum_sq
      _ = A.card ^ 2 * E.card := by ring
  rw [sq] at h2E_le
  omega

end
end StickSearch

-- StarCount
namespace StickSearch
noncomputable section

open Finset

def touches (A : Finset Site) (x : Site) (j : ℕ) : Prop :=
  x + (j : Site) ∈ A ∨ x - (j : Site) ∈ A

instance instDecidableTouches (A : Finset Site) (x : Site) (j : ℕ) :
    Decidable (touches A x j) := by
  unfold touches
  infer_instance

def spokes (A : Finset Site) (x : Site) (D : Finset ℕ) : Finset ℕ :=
  D.filter (touches A x)

def bothSpokes (A B : Finset Site) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun j => ∃ x ∈ B, touches A x j)

-- The chosen sites in B are charged collectively. Other sites of X have
-- at most b cross labels each. The remaining labels need pairs inside X.
theorem starCount {A X B : Finset Site} {D : Finset ℕ} {k d b t : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ 45) (hD : D ⊆ Icc d k)
    (hAX : Disjoint A X) (hB : B ⊆ X)
    (hc : ∀ j ∈ D, ∃ z ∈ A ∪ X, z + (j : Site) ∈ A ∪ X)
    (hm : ∀ j ∈ D, ∀ z ∈ A, z + (j : Site) ∉ A)
    (hb : ∀ x : Site, (spokes A x D).card ≤ b)
    (ht : t = 0 ∨ (t = 1 ∧ k ∉ D ∧ d ≤ k ∧ ∃ x ∈ B, x + (k : Site) ∈ B)) :
    D.card + t ≤ (bothSpokes A B D).card + (X.card - B.card)*b + edgeCap k d X.card := by
  let F := (X \ B).biUnion fun x => spokes A x D
  let S := bothSpokes A B D ∪ F
  have hF : F.card ≤ (X.card - B.card)*b := by
    rw [← card_sdiff_of_subset hB]
    exact card_biUnion_le_card_mul _ _ _ (fun x _ => hb x)
  have hS : S.card ≤ (bothSpokes A B D).card + (X.card - B.card)*b :=
    (card_union_le _ _).trans (Nat.add_le_add_left hF _)
  have cross (j : ℕ) (hj : j ∈ D) (x : Site) (hx : x ∈ X)
      (h : touches A x j) : j ∈ S := by
    by_cases hxB : x ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,x,hxB,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨hx,hxB⟩,mem_filter.mpr ⟨hj,h⟩⟩)
  have old (z : Site) (hz : z ∈ A ∪ X) : z ∈ A ↔ z ∉ X :=
    ⟨fun ha => disjoint_left.mp hAX ha, fun hn => (mem_union.mp hz).resolve_right hn⟩
  have inner (j : ℕ) (hj : j ∈ D \ S) : ∃ z ∈ X, z + (j : Site) ∈ X := by
    obtain ⟨hjD,hjS⟩ := mem_sdiff.mp hj
    obtain ⟨z,hz,hw⟩ := hc j hjD
    have hX : z ∈ X := by
      by_contra h
      have ha := (old z hz).mpr h
      have hY := (mem_union.mp hw).resolve_left (hm j hjD z ha)
      exact hjS (cross j hjD _ hY (Or.inr (by simpa only [add_sub_cancel_right] using ha)))
    refine ⟨z,hX,?_⟩
    by_contra h
    exact hjS (cross j hjD z hX (Or.inl ((old _ hw).mpr h)))
  have small : D \ S ⊆ Icc d k := fun _ hj => hD (mem_sdiff.mp hj).1
  have cap : (D \ S).card + t ≤ edgeCap k d X.card := by
    rcases ht with rfl|⟨rfl,hkD,hdk,x,hx,hy⟩
    · exact internalEdgeCap X (D \ S) hd hk small inner
    · have nk : k ∉ D \ S := fun h => hkD (mem_sdiff.mp h).1
      rw [← card_insert_of_notMem nk]
      apply internalEdgeCap X _ hd hk
      · exact insert_subset (mem_Icc.mpr ⟨hdk,le_rfl⟩) small
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact ⟨x,hB hx,hB hy⟩
        · exact inner j hj
  have cover : D ⊆ S ∪ (D \ S) := by
    intro j hj
    by_cases h : j ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  omega

end
end StickSearch

-- LayerStep
namespace StickSearch
noncomputable section
open Finset

def population (H : Site → ℕ) (s : Frame) (d : ℕ) :=
  ((cells s.p)ᶜ.filter fun y => d ≤ H y).card

theorem population_anti (H : Site → ℕ) (s : Frame) {d d' : ℕ} (h : d ≤ d') :
    population H s d' ≤ population H s d := by
  apply card_le_card
  intro y hy
  obtain ⟨hy',hdy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy',h.trans hdy⟩

theorem population_lower {H : Site → ℕ} {s : Frame} {B : Finset Site} {d : ℕ}
    (h : ∀ z ∈ B, z ∉ cells s.p ∧ d ≤ H z) : B.card ≤ population H s d := by
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_compl.mpr (h y hy).1, (h y hy).2⟩

-- Count each site at most once per level up to its height.
theorem sum_population (H : Site → ℕ) (s : Frame) :
    (∑ i ∈ Icc 1 45, population H s i) ≤ ∑ z ∈ (cells s.p)ᶜ, H z := by
  calc
    _ = ∑ i ∈ Icc 1 45, ∑ z ∈ (cells s.p)ᶜ, if i ≤ H z then 1 else (0 : ℕ) := by
      simp only [population, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ z ∈ (cells s.p)ᶜ, ∑ i ∈ Icc 1 45, if i ≤ H z then 1 else (0 : ℕ) :=
      sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have h : (Icc 1 45).filter (fun i => i ≤ H z) ⊆ Icc 1 (H z) := by
        intro i hi
        obtain ⟨hi',hiz⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp hi').1,hiz⟩
      simpa using card_le_card h

private def popSites (H : Site → ℕ) (s : Frame) (d : ℕ) : Finset Site :=
  (cells s.p)ᶜ.filter (fun y => d ≤ H y)

private theorem popDisjoint (H : Site → ℕ) (s : Frame) (d : ℕ) :
    Disjoint (cells s.p) (popSites H s d) :=
  disjoint_left.mpr (fun _ hy hz => mem_compl.mp (mem_filter.mp hz).1 hy)

private theorem popWitness {H : Site → ℕ} {s : Frame} {d j : ℕ}
    (v : Valid H s) (hj : j ∈ pending s.u d) :
    ∃ z ∈ cells s.p ∪ popSites H s d, z + (j : Site) ∈ cells s.p ∪ popSites H s d ∧
      ¬ (z ∈ cells s.p ∧ z + (j : Site) ∈ cells s.p) := by
  obtain ⟨hl,hdj⟩ := (memPending _ _ _).mp hj
  have inc (y : Site) (hy : j ≤ H y) : y ∈ cells s.p ∪ popSites H s d := by
    by_cases h : y ∈ cells s.p
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,hdj.trans hy⟩)
  obtain ⟨z,hz,hw⟩ := v.cov j hl
  exact ⟨z,inc _ hz,inc _ hw,v.missing j hl z⟩

theorem population_energy {H : Site → ℕ} {s : Frame} (v : Valid H s) (d : ℕ) :
    s.e + (∑ j ∈ pending s.u d, weight j) ≤ limE (s.n + population H s d) := by
  have h : pairCost (cells s.p) + 2 * ∑ j ∈ pending s.u d, weight j ≤
      2 * limE (cells s.p ∪ popSites H s d).card := by
    refine energyBound (cells s.p) _ _ subset_union_left ?_ (fun _ hj => popWitness v hj)
    intro j hj
    have hj' := ((memPending _ _ _).mp hj).1
    exact ⟨hj'.1,hj'.2.1⟩
  rw [← v.cost, card_union_of_disjoint (popDisjoint H s d), v.size] at h
  change s.e + _ ≤ limE (s.n + (popSites H s d).card)
  omega

theorem bothSpokes_le {A B : Finset Site} {D : Finset ℕ} {b : ℕ}
    (hmax : ∀ z, (spokes A z D).card ≤ b) : (bothSpokes A B D).card ≤ B.card*b := by
  have sub : bothSpokes A B D ⊆ B.biUnion (fun z => spokes A z D) := by
    intro j hj
    obtain ⟨hjD,z,hz,ht⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hjD,ht⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun z _ => hmax z))

theorem population_spokes {H : Site → ℕ} {s : Frame} {B : Finset Site} {r d b : ℕ}
    (v : Valid H s) (hn : s.u ≠ 0) (hr : r=1 ∨ r=2) (hb : B.card=r)
    (hsub : ∀ z ∈ B, z ∉ cells s.p ∧ s.k ≤ H z)
    (hpair : r=2 → ∃ z ∈ B, z + (s.k : Site) ∈ B)
    (hd : label (cut s.u) d)
    (hmax : ∀ z, (spokes (cells s.p) z (pending (cut s.u) d)).card ≤ b) :
    (pending (cut s.u) d).card + (r-1) ≤
      (bothSpokes (cells s.p) B (pending (cut s.u) d)).card +
      (population H s d-r)*b + edgeCap s.k d (population H s d) := by
  obtain ⟨ht,hle,hcut⟩ := labelTop v.fu hn
  have hdk : d ≤ s.k := hle d ((hcut d).mp hd).1
  have hB : B ⊆ popSites H s d := by
    intro z hz
    obtain ⟨hz',hy⟩ := hsub z hz
    exact mem_filter.mpr ⟨mem_compl.mpr hz',hdk.trans hy⟩
  have old (j : ℕ) (hj : j ∈ pending (cut s.u) d) : j ∈ pending s.u d := by
    obtain ⟨hl,hdj⟩ := (memPending _ _ _).mp hj
    exact (memPending _ _ _).mpr ⟨((hcut j).mp hl).1,hdj⟩
  have hD : pending (cut s.u) d ⊆ Icc d s.k := by
    intro j hj
    obtain ⟨hl,hdj⟩ := (memPending _ _ _).mp (old j hj)
    exact mem_Icc.mpr ⟨hdj,hle j hl⟩
  have miss : s.k ∉ pending (cut s.u) d := by
    intro h
    exact ((hcut s.k).mp ((memPending _ _ _).mp h).1).2 rfl
  have hc (j : ℕ) (hj : j ∈ pending (cut s.u) d) :
      ∃ z ∈ cells s.p ∪ popSites H s d, z + (j : Site) ∈ cells s.p ∪ popSites H s d := by
    obtain ⟨z,hz,hw,_⟩ := popWitness v (old j hj)
    exact ⟨z,hz,hw⟩
  have hm (j : ℕ) (hj : j ∈ pending (cut s.u) d) (z : Site) (hz : z ∈ cells s.p)
      (hw : z + (j : Site) ∈ cells s.p) : False :=
    v.missing j ((memPending _ _ _).mp (old j hj)).1 z ⟨hz,hw⟩
  have h := starCount (k := s.k) (t := r-1) hd.1 ht.2.1 hD (popDisjoint H s d) hB
    hc hm hmax (hr.imp (by omega) (fun hr' => ⟨by omega,miss,hdk,hpair hr'⟩))
  rw [hb] at h
  exact h

-- The first test uses a uniform bound on spokes. The second may save
-- an additional site by counting the chosen spokes only once.
def layerM (n k d r b E i m : ℕ) : ℕ :=
  if E ≤ limE (n+m) ∧ i+(r-1) ≤ m*b + edgeCap k d m then m else m+1

def layerF (k d r b i g m m' f : ℕ) : ℕ :=
  if i+(r-1) ≤ g+(m'-r)*b + edgeCap k d m' then (if m'=m then f else 0) else 1

theorem layerF_le_one {k d r b i g m m' f : ℕ} (hf : f ≤ 1) :
    layerF k d r b i g m m' f ≤ 1 := by
  unfold layerF
  split_ifs <;> omega

theorem layerBound {n k d r b E i g m f p : ℕ}
    (he : E ≤ limE (n+p)) (hg : g ≤ r*b)
    (hc : i+(r-1) ≤ g+(p-r)*b + edgeCap k d p)
    (hrm : r ≤ m) (hf : f ≤ 1) (hm : m+f ≤ p) :
    let m' := layerM n k d r b E i m
    m' + layerF k d r b i g m m' f ≤ p := by
  have uniform : i+(r-1) ≤ p*b + edgeCap k d p := by
    apply hc.trans
    apply Nat.add_le_add_right
    calc
      _ ≤ r*b + (p-r)*b := Nat.add_le_add_right hg _
      _ = p*b := by rw [← Nat.add_mul, show r+(p-r) = p by omega]
  let m' := layerM n k d r b E i m
  change m' + layerF k d r b i g m m' f ≤ p
  have hle : m' ≤ p := by
    unfold m' layerM
    split
    · omega
    · next h =>
      have hne : m ≠ p := by
        rintro rfl
        exact h ⟨he,uniform⟩
      omega
  rcases hle.eq_or_lt with hp | hp
  · rw [hp, layerF, if_pos hc]
    split <;> omega
  · exact (Nat.add_le_add_left (layerF_le_one hf) m').trans hp

theorem layerStep {H : Site → ℕ} {s : Frame} {B : Finset Site} {r d b m f E i g : ℕ}
    (v : Valid H s) (hn : s.u ≠ 0) (hr : r=1 ∨ r=2) (hb : B.card=r)
    (hsub : ∀ z ∈ B, z ∉ cells s.p ∧ s.k ≤ H z)
    (hpair : r=2 → ∃ z ∈ B, z + (s.k : Site) ∈ B)
    (hd : label (cut s.u) d)
    (hE : E = s.e + ∑ j ∈ pending s.u d, weight j)
    (hi : i = (pending (cut s.u) d).card)
    (hg : g = (bothSpokes (cells s.p) B (pending (cut s.u) d)).card)
    (hmax : ∀ z, (spokes (cells s.p) z (pending (cut s.u) d)).card ≤ b)
    (hrm : r ≤ m) (hf : f ≤ 1) (hm : m+f ≤ population H s d) :
    let m' := layerM s.n s.k d r b E i m
    m' + layerF s.k d r b i g m m' f ≤ population H s d := by
  rw [hE,hi,hg]
  have hsp : (bothSpokes (cells s.p) B (pending (cut s.u) d)).card ≤ r*b := by
    rw [← hb]
    exact bothSpokes_le hmax
  exact layerBound (population_energy v d) hsp
    (population_spokes v hn hr hb hsub hpair hd hmax) hrm hf hm

end
end StickSearch

-- Octet
namespace StickSearch.Octet

/-- The least significant bit of each of the 144 bytes. -/
def unit : Nat := 0x010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101

def lane (v i : Nat) := Nat.land (Nat.shiftRight v (Nat.mul i 8)) 255

def Valid (v b : Nat) : Prop :=
  v < 2^1152 ∧ ∀ i < 144, lane v i ≤ b

-- Keep the variable multiplier on the right for symbolic evaluation.
def ge (v t : Nat) :=
  Nat.land (Nat.shiftRight (Nat.add v (Nat.mul unit (Nat.sub 128 t))) 7) unit

def rotate (v d : Nat) :=
  Nat.land (Nat.lor (Nat.shiftRight v (Nat.mul d 8))
    (Nat.shiftLeft v (Nat.mul (Nat.sub 144 d) 8))) (2^1152-1)

variable {v w a b i t d : Nat}

private theorem highBit {n j v : Nat} (h : v < 2^n) (hj : n ≤ j) :
    v.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hj))

theorem lane_mod (v i : Nat) : lane v i = (v >>> (i*8)) % 2^8 :=
  Nat.and_two_pow_sub_one_eq_mod _ 8

theorem lane_le (v i : Nat) : lane v i ≤ 255 := Nat.and_le_right

theorem testBit_lane (v i j : Nat) :
    (lane v i).testBit j = (decide (j < 8) && v.testBit (i*8+j)) := by
  rw [lane_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem testBit_of_lane (v j : Nat) :
    v.testBit j = (lane v (j/8)).testBit (j%8) := by
  rw [testBit_lane, decide_eq_true (Nat.mod_lt j (by decide : 0 < 8)),
    Bool.true_and, show j / 8 * 8 + j % 8 = j by omega]

@[simp] theorem lane_zero (i : Nat) : lane 0 i = 0 := by
  simp [lane_mod]

theorem zero_valid : Valid 0 0 :=
  ⟨by decide +kernel, fun i _ => by simp⟩

theorem Valid.mono (hv : Valid v a) (hab : a ≤ b) : Valid v b :=
  ⟨hv.1, fun i hi => Nat.le_trans (hv.2 i hi) hab⟩

theorem Valid.high (hv : Valid v a) {j : Nat} (hj : 1152 ≤ j) :
    v.testBit j = false :=
  highBit hv.1 hj

theorem Valid.ext (hv : Valid v a) (hw : Valid w b)
    (h : ∀ j < 144, lane v j = lane w j) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : 1152 ≤ j
  · rw [hv.high hj, hw.high hj]
  · rw [testBit_of_lane v, testBit_of_lane w, h _ (by omega)]

theorem Valid.eq_zero (hv : Valid v a)
    (h : ∀ j < 144, lane v j = 0) : v = 0 :=
  hv.ext zero_valid (fun j hj => by rw [h j hj, lane_zero])

private theorem unit_table : ∀ j : Fin 144, lane unit j.val = 1 := by
  decide +kernel

theorem lane_unit (hi : i < 144) : lane unit i = 1 := unit_table ⟨_, hi⟩

theorem unit_valid : Valid unit 1 :=
  ⟨by decide +kernel, fun _ hi => le_of_eq (lane_unit hi)⟩

theorem unit_bit (j : Nat) :
    unit.testBit j = true ↔ j < 1152 ∧ j % 8 = 0 := by
  by_cases hj : j < 1152
  · rw [testBit_of_lane, lane_unit (by omega), Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [hj]
  · simp [hj, unit_valid.high (Nat.le_of_not_gt hj)]

theorem lane_land (v w i : Nat) : lane (v &&& w) i = lane v i &&& lane w i := by
  simp only [lane_mod, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem lane_lor (v w i : Nat) : lane (v ||| w) i = lane v i ||| lane w i := by
  simp only [lane_mod, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem lane_xor (v w i : Nat) : lane (v ^^^ w) i = lane v i ^^^ lane w i := by
  simp only [lane_mod, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem Valid.land (hv : Valid v a) (w : Nat) : Valid (v &&& w) a := by
  refine ⟨lt_of_le_of_lt Nat.and_le_left hv.1, fun i hi => ?_⟩
  rw [lane_land]
  exact le_trans Nat.and_le_left (hv.2 i hi)

theorem Valid.land_left (hv : Valid v a) (w : Nat) : Valid (w &&& v) a := by
  rw [Nat.and_comm]
  exact hv.land _

private theorem binary_bounds {n : Nat} (hv : v < 2^n) (hw : w < 2^n) :
    (v ||| w) < 2^n ∧ (v ^^^ w) < 2^n :=
  ⟨Nat.or_lt_two_pow hv hw, Nat.xor_lt_two_pow hv hw⟩

theorem Valid.lor (hv : Valid v 1) (hw : Valid w 1) : Valid (v ||| w) 1 := by
  refine ⟨(binary_bounds hv.1 hw.1).1, fun i hi => ?_⟩
  rw [lane_lor]
  exact Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 1)
    (Nat.lt_succ_of_le (hv.2 i hi)) (Nat.lt_succ_of_le (hw.2 i hi)))

theorem Valid.xor (hv : Valid v 1) (hw : Valid w 1) : Valid (v ^^^ w) 1 := by
  refine ⟨(binary_bounds hv.1 hw.1).2, fun i hi => ?_⟩
  rw [lane_xor]
  exact Nat.le_of_lt_succ (Nat.xor_lt_two_pow (n := 1)
    (Nat.lt_succ_of_le (hv.2 i hi)) (Nat.lt_succ_of_le (hw.2 i hi)))

private theorem split_lane (v i : Nat) :
    v >>> (i*8) = lane v i + 256 * (v >>> ((i+1)*8)) := by
  rw [lane_mod, Nat.add_mul, one_mul, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (v >>> (i*8)) 8]
  exact (Nat.mod_add_div _ (2^8)).symm

private theorem shift_eq_zero (v n : Nat) : v >>> n = 0 ↔ v < 2^n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < 2))]

private theorem full_shift (v : Nat) : v >>> (144*8) = 0 ↔ v < 2^1152 :=
  shift_eq_zero v 1152

/-- Advancing by one byte in an addition with a scalar multiple. -/
private theorem step (v w k i : Nat)
    (h : (v+w*k) >>> (i*8) = v >>> (i*8) + (w >>> (i*8))*k)
    (hb : lane v i + lane w i * k ≤ 255) :
    lane (v+w*k) i = lane v i + lane w i * k ∧
    (v+w*k) >>> ((i+1)*8) = v >>> ((i+1)*8) + (w >>> ((i+1)*8))*k := by
  rw [split_lane (v+w*k) i, split_lane v i, split_lane w i,
    Nat.add_mul _ _ k, Nat.mul_assoc 256 _ k] at h
  have := lane_le (v+w*k) i
  omega

private theorem shift_mul_add (hv : Valid v a) (hw : Valid w b) (k : Nat)
    (h : a+b*k ≤ 255) (hi : i ≤ 144) :
    (v+w*k) >>> (i*8) = v >>> (i*8) + (w >>> (i*8))*k := by
  induction i with
  | zero => simp
  | succ i ih =>
    exact (step v w k i (ih (by omega)) (le_trans
      (Nat.add_le_add (hv.2 i hi) (Nat.mul_le_mul_right k (hw.2 i hi))) h)).2

theorem lane_mul_add (hv : Valid v a) (hw : Valid w b) (k : Nat)
    (h : a+b*k ≤ 255) (hi : i < 144) :
    lane (v+w*k) i = lane v i + lane w i*k :=
  (step v w k i (shift_mul_add hv hw k h hi.le)
    (le_trans (Nat.add_le_add (hv.2 i hi) (Nat.mul_le_mul_right k (hw.2 i hi))) h)).1

theorem Valid.mul_add (hv : Valid v a) (hw : Valid w b) (k : Nat)
    (h : a+b*k ≤ 255) : Valid (v+w*k) (a+b*k) := by
  constructor
  · rw [← full_shift, shift_mul_add hv hw k h (le_refl 144),
      (full_shift v).mpr hv.1, (full_shift w).mpr hw.1]
    simp
  · intro i hi
    rw [lane_mul_add hv hw k h hi]
    exact Nat.add_le_add (hv.2 i hi) (Nat.mul_le_mul_right k (hw.2 i hi))

theorem lane_add (hv : Valid v a) (hw : Valid w b) (h : a+b ≤ 255)
    (hi : i < 144) : lane (v+w) i = lane v i + lane w i := by
  simpa using lane_mul_add hv hw 1 (by simpa using h) hi

theorem Valid.add (hv : Valid v a) (hw : Valid w b) (h : a+b ≤ 255) :
    Valid (v+w) (a+b) := by
  simpa using hv.mul_add hw 1 (by simpa using h)

theorem lane_mul (hv : Valid v a) (k : Nat) (h : a*k ≤ 255) (hi : i < 144) :
    lane (v*k) i = lane v i * k := by
  simpa using lane_mul_add zero_valid hv k (by simpa using h) hi

theorem Valid.mul (hv : Valid v a) (k : Nat) (h : a*k ≤ 255) :
    Valid (v*k) (a*k) := by
  simpa using zero_valid.mul_add hv k (by simpa using h)

theorem lane_mul_left (hv : Valid v a) (k : Nat) (h : k*a ≤ 255) (hi : i < 144) :
    lane (k*v) i = k * lane v i := by
  rw [Nat.mul_comm k v, Nat.mul_comm k (lane v i)]
  exact lane_mul hv k (by rwa [Nat.mul_comm]) hi

theorem Valid.mul_left (hv : Valid v a) (k : Nat) (h : k*a ≤ 255) :
    Valid (k*v) (k*a) := by
  rw [Nat.mul_comm k v, Nat.mul_comm k a]
  exact hv.mul k (by rwa [Nat.mul_comm])

private theorem high_bit (v i : Nat) : lane (v >>> 7) i % 2 = lane v i / 128 := by
  rw [lane_mod, lane_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8),
    ← Nat.shiftRight_add, Nat.add_comm 7, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (v >>> (i*8)) 7]
  exact (Nat.mod_mul_right_div_self _ 128 2).symm

theorem ge_valid (v t : Nat) : Valid (ge v t) 1 :=
  unit_valid.land_left _

theorem Valid.ge (_hv : Valid v 127) (_ht : t ≤ 128) : Valid (ge v t) 1 :=
  ge_valid v t

theorem lane_ge (hv : Valid v 127) (ht : t ≤ 128) (hi : i < 144) :
    lane (ge v t) i = if t ≤ lane v i then 1 else 0 := by
  change lane (((v + unit*(128-t)) >>> 7) &&& unit) i = _
  have hm : 1*(128-t) ≤ 255 := by omega
  rw [lane_land, lane_unit hi, Nat.and_one_is_mod, high_bit,
    lane_add hv (unit_valid.mul _ hm) (by omega) hi,
    lane_mul unit_valid _ hm hi, lane_unit hi]
  have := hv.2 _ hi
  split <;> omega

private theorem rotate_bit (v d j : Nat) :
    (rotate v d).testBit j =
      ((v.testBit (d*8+j) ||
        (decide (j ≥ (144-d)*8) && v.testBit (j - (144-d)*8))) &&
        decide (j < 1152)) := by
  change (((v >>> (d*8)) ||| (v <<< ((144-d)*8))) &&& (2^1152-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]

theorem lane_rotate (hv : Valid v a) (hd : d ≤ 144) (hi : i < 144) :
    lane (rotate v d) i = lane v ((i+d)%144) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_lane, testBit_lane]
  by_cases hj : j < 8
  · rw [rotate_bit, decide_eq_true (by omega : i*8+j < 1152), Bool.and_true]
    by_cases h : i+d < 144
    · rw [decide_eq_false (by omega : ¬ i*8+j ≥ (144-d)*8), Bool.false_and,
        Bool.or_false, Nat.mod_eq_of_lt h, show d*8+(i*8+j) = (i+d)*8+j by omega]
    · rw [hv.high (show 1152 ≤ d*8+(i*8+j) by omega), Bool.false_or,
        decide_eq_true (by omega : i*8+j ≥ (144-d)*8), Bool.true_and,
        show i*8+j-(144-d)*8 = (i+d)%144*8+j by omega]
  · simp [hj]

private theorem mask_lt (v n : Nat) : (v &&& (2^n-1)) < 2^n :=
  Nat.and_lt_two_pow v (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide))

theorem Valid.rotate (hv : Valid v a) (hd : d ≤ 144) : Valid (Octet.rotate v d) a := by
  constructor
  · exact mask_lt _ 1152
  · intro i hi
    rw [lane_rotate hv hd hi]
    exact hv.2 _ (Nat.mod_lt _ (by decide))

end StickSearch.Octet

-- Flow
namespace StickSearch
noncomputable section
open Finset

def mark (p d : Nat) : Nat :=
  Nat.lor (Octet.rotate p d) (Octet.rotate p (Nat.sub 144 d))
def joinMark (a hop : Nat) : Nat :=
  Bool.rec (Nat.lor a (Octet.rotate a hop)) a (Nat.beq hop 0)
def maxInc (v b : Nat) : Nat :=
  Bool.rec (Nat.add b 1) b (Nat.beq (Octet.ge v (Nat.add b 1)) 0)
def edgeNum (k d m : Nat) : Nat :=
  Bool.rec (Nat.shiftRight (Nat.mul m m) 2) (Nat.shiftRight (Nat.mul m (Nat.sub m 1)) 1)
    (Nat.ble (Nat.mul d 2) k)
def stepSame (n k d m e i b : Nat) : Bool :=
  Bool.and (Nat.ble e (Nat.mul 1947 (Nat.mul (Nat.add n m) (Nat.add n m))))
    (Nat.ble i (Nat.add (Nat.mul m b) (edgeNum k d m)))
def nextM (m : Nat) (ok : Bool) : Nat := Bool.rec (Nat.add m 1) m ok
def nextF (k d m r i b g f : Nat) (ok : Bool) : Nat :=
  let need := Nat.sub i (Nat.add (Nat.mul (Nat.sub m r) b) (edgeNum k d m))
  let low := Bool.rec (Nat.xor Octet.unit (Octet.ge g need)) 0 (Nat.beq need 0)
  Nat.lor low (Bool.rec 0 f ok)
def permit (a b : Nat) : Nat :=
  Bool.rec (Nat.xor Octet.unit (Octet.ge a (Nat.add b 1))) Octet.unit (Nat.ble 45 b)

end
end StickSearch

-- FlowRanks
namespace StickSearch
noncomputable section
open Finset

theorem topZero : top 0 = 0 := by decide +kernel

theorem topCutLT {u : ℕ} (hu : Fits 45 u) (hn : u ≠ 0) :
    top (cut u) < top u := by
  obtain ⟨h,hm,hc⟩ := labelTop hu hn
  by_cases he : cut u = 0
  · rw [he, topZero]
    exact h.1
  obtain ⟨ha,hb⟩ := (hc _).mp (labelTop hu.cut he).1
  exact lt_of_le_of_ne (hm _ ha) hb

theorem dataCharge {u : ℕ} (hu : Fits 45 u) (hn : u ≠ 0) :
    Nat.shiftRight (data u) 6 = weight (top u) :=
  (dist_spec hu hn).2.2.2.2.2

structure Cursor (U u : ℕ) (D : Finset ℕ) : Prop where
  fit : Fits 45 u
  partition : ∀ j, label U j ↔ j ∈ D ∨ label u j
  prior : ∀ j ∈ D, top u < j

theorem cursor0 {U : ℕ} (h : Fits 45 U) : Cursor U U ∅ := by
  exact ⟨h,fun _ => by simp,fun _ he => (notMem_empty _ he).elim⟩

theorem Cursor.step {U u : ℕ} {D : Finset ℕ} (p : Cursor U u D) (hn : u ≠ 0) :
    label U (top u) ∧ top u ∉ D ∧ D.card < 45 ∧
    pending U (top u) = insert (top u) D ∧ Cursor U (cut u) (insert (top u) D) := by
  obtain ⟨h,hm,hc⟩ := labelTop p.fit hn
  have lt := topCutLT p.fit hn
  have ht := (p.partition _).mpr (.inr h)
  have hnew : top u ∉ D := fun hmem => (lt_irrefl _) (p.prior _ hmem)
  have hs : insert (top u) D ⊆ Icc 1 45 := by
    intro j hj
    rw [mem_insert] at hj
    have hl : label U j := hj.elim (fun e => e.symm ▸ ht) (fun e => (p.partition _).mpr (.inl e))
    exact mem_Icc.mpr ⟨hl.1,hl.2.1⟩
  have hcD := card_le_card hs
  rw [card_insert_of_notMem hnew, Nat.card_Icc] at hcD
  refine ⟨ht,hnew,by omega,?_,p.fit.cut,?_,?_⟩
  · ext j
    rw [memPending, mem_insert, p.partition]
    constructor
    · rintro ⟨hD | hu,hj⟩
      · exact .inr hD
      · exact .inl (le_antisymm (hm _ hu) hj)
    · rintro (rfl | hj)
      · exact ⟨.inr h,le_rfl⟩
      · exact ⟨.inl hj,(p.prior _ hj).le⟩
  · intro j
    rw [p.partition, mem_insert, hc]
    by_cases hj : j = top u
    · simp [hj,h]
    · simp [hj]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hD
    · exact lt
    · exact lt.trans (p.prior _ hD)

def layerTotal (H : Site → ℕ) (s : Frame) (d : ℕ) :=
  ∑ i ∈ range d, population H s (i+1)

theorem layerTotal_le {H : Site → ℕ} {s : Frame} (v : Valid H s) {d : ℕ}
    (hd : d ≤ 45) : layerTotal H s d ≤ s.b := by
  have eq : layerTotal H s d = ∑ i ∈ Icc 1 d, population H s i := by
    unfold layerTotal
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e
      omega
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  rw [eq]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hd)
    (by intros; omega)) ((sum_population H s).trans v.budget)

theorem dropTotal {H : Site → ℕ} {s : Frame} {d t m : ℕ}
    (ht : t ≤ d) (hm : m ≤ population H s d) :
    layerTotal H s t + m * (d-t) ≤ layerTotal H s d := by
  induction d with
  | zero =>
    have he : t = 0 := by omega
    simp [he]
  | succ d ih =>
    rcases ht.eq_or_lt with he|h
    · simp [he]
    have hl : t ≤ d := Nat.le_of_lt_succ h
    have le := ih hl (hm.trans (population_anti H s (Nat.le_succ _)))
    rw [show d+1-t=d-t+1 by omega,Nat.mul_succ]
    have he : layerTotal H s (d+1) = layerTotal H s d + population H s (d+1) :=
      sum_range_succ _ d
    rw [he]
    omega

theorem floorTotal {H : Site → ℕ} {s : Frame} {d m : ℕ}
    (hm : m ≤ population H s d) : m*d ≤ layerTotal H s d := by
  simpa [layerTotal] using dropTotal (Nat.zero_le d) hm

theorem chargeAdvance {H : Site → ℕ} {s : Frame} {m f d t a bal : ℕ}
    (ht : t ≤ d) (same : Bool)
    (hstep : nextM m same + f ≤ population H s d)
    (hbal : a + layerTotal H s d ≤ bal + m*d) :
    (same || Nat.ble d bal) = true ∧
      a + f*(d-t) + layerTotal H s t ≤
        (Bool.rec (Nat.sub bal d) bal same : ℕ) + nextM m same*t := by
  have hf := floorTotal (show nextM m same ≤ population H s d by omega)
  have hh := dropTotal ht hstep
  rw [Nat.add_mul, Nat.mul_sub] at hh
  have hmt := Nat.mul_le_mul_left (nextM m same) ht
  have hft := Nat.mul_le_mul_left f ht
  cases same
  · simp only [nextM, Bool.false_or, Nat.ble_eq, Nat.sub_eq,
      Nat.add_eq,Nat.add_mul, Nat.one_mul] at *
    constructor <;> omega
  · simp only [nextM, Bool.true_or, true_and] at *
    omega

end
end StickSearch

-- ByteSites
namespace StickSearch

-- A block of d consecutive bits starts at 8*(i/d*d). At each step the
-- upper half of every block moves by seven times its half-width.
private def bytePos (d i : Nat) := 8*(i/d*d)+i%d

private def byteMask256 : Nat := 0xffffffffffffffffffffffffffffffffffff

private def byteMask128 : Nat := 0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff

private def byteMask64 : Nat := 0xffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff

private def byteMask32 : Nat := 0xffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff

private def byteMask16 : Nat := 0xffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff

private def byteMask8 : Nat := 0xff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff

private def byteMask4 : Nat := 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f

private def byteMask2 : Nat := 0x300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003

private def byteUp (v delta mask : Nat) :=
  Nat.land (Nat.lor v (Nat.shiftLeft v delta)) mask

private def byteDown (v delta mask : Nat) :=
  Nat.land (Nat.lor v (Nat.shiftRight v delta)) mask

def spread (p : Nat) : Nat :=
  let v := byteUp p 896 byteMask128
  let v := byteUp v 448 byteMask64
  let v := byteUp v 224 byteMask32
  let v := byteUp v 112 byteMask16
  let v := byteUp v 56 byteMask8
  let v := byteUp v 28 byteMask4
  let v := byteUp v 14 byteMask2
  byteUp v 7 Octet.unit

def gather (v : Nat) : Nat :=
  let v := byteDown v 7 byteMask2
  let v := byteDown v 14 byteMask4
  let v := byteDown v 28 byteMask8
  let v := byteDown v 56 byteMask16
  let v := byteDown v 112 byteMask32
  let v := byteDown v 224 byteMask64
  let v := byteDown v 448 byteMask128
  byteDown v 896 byteMask256

-- A route records one unambiguous bit transfer, in both directions.
-- For an unmoved bit the shifted input is zero or out of bounds.
-- For a moved bit the unshifted input is zero.
private def ByteRoute (m n delta a b : Nat) : Prop :=
  m.testBit a = true ∧ n.testBit b = true ∧
    ((b = a ∧ (b < delta ∨ m.testBit (b-delta) = false) ∧ n.testBit (delta+a) = false) ∨
      (b = delta+a ∧ m.testBit b = false ∧ n.testBit a = false))

private instance byteRouteDec (m n delta a b : Nat) : Decidable (ByteRoute m n delta a b) := by
  unfold ByteRoute
  infer_instance

private def ByteTracks (d m v : Nat) (f : Nat → Bool) : Prop :=
  (∀ i, m.testBit i = false → v.testBit i = false) ∧
  (∀ i < 144, v.testBit (bytePos d i) = f i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute128 : ∀ i : Fin 144,
    ByteRoute byteMask256 byteMask128 896 (bytePos 256 i.val) (bytePos 128 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute64 : ∀ i : Fin 144,
    ByteRoute byteMask128 byteMask64 448 (bytePos 128 i.val) (bytePos 64 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute32 : ∀ i : Fin 144,
    ByteRoute byteMask64 byteMask32 224 (bytePos 64 i.val) (bytePos 32 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute16 : ∀ i : Fin 144,
    ByteRoute byteMask32 byteMask16 112 (bytePos 32 i.val) (bytePos 16 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute8 : ∀ i : Fin 144,
    ByteRoute byteMask16 byteMask8 56 (bytePos 16 i.val) (bytePos 8 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute4 : ∀ i : Fin 144,
    ByteRoute byteMask8 byteMask4 28 (bytePos 8 i.val) (bytePos 4 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute2 : ∀ i : Fin 144,
    ByteRoute byteMask4 byteMask2 14 (bytePos 4 i.val) (bytePos 2 i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem byteRoute1 : ∀ i : Fin 144,
    ByteRoute byteMask2 Octet.unit 7 (bytePos 2 i.val) (bytePos 1 i.val) := by
  decide +kernel

private theorem byteUpTracks {m n delta d e v : Nat} {f : Nat → Bool}
    (h : ByteTracks d m v f)
    (hr : ∀ i : Fin 144, ByteRoute m n delta (bytePos d i.val) (bytePos e i.val)) :
    ByteTracks e n (byteUp v delta n) f := by
  constructor
  · intro i hi
    change ((v ||| (v <<< delta)) &&& n).testBit i = false
    rw [Nat.testBit_and, hi, Bool.and_false]
  intro i hi
  obtain ⟨_,hn,cases'⟩ := hr ⟨i,hi⟩
  change ((v ||| (v <<< delta)) &&& n).testBit (bytePos e i) = f i
  rw [Nat.testBit_and, hn, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases cases' with ⟨eq,hl,_⟩|⟨eq,hm,_⟩
  · have h0 : (decide (bytePos e i ≥ delta) && v.testBit (bytePos e i - delta)) = false := by
      rcases hl with low|off
      · exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false (not_le.mpr low)))
      · rw [h.1 _ off, Bool.and_false]
    rw [h0, Bool.or_false, eq, h.2 i hi]
  · rw [h.1 _ hm, Bool.false_or, eq, Nat.add_sub_cancel_left,
      decide_eq_true (Nat.le_add_right _ _), Bool.true_and, h.2 i hi]

private theorem byteDownTracks {m n delta d e v : Nat} {f : Nat → Bool}
    (h : ByteTracks e n v f)
    (hr : ∀ i : Fin 144, ByteRoute m n delta (bytePos d i.val) (bytePos e i.val)) :
    ByteTracks d m (byteDown v delta m) f := by
  constructor
  · intro i hi
    change ((v ||| (v >>> delta)) &&& m).testBit i = false
    rw [Nat.testBit_and, hi, Bool.and_false]
  intro i hi
  obtain ⟨hm,_,cases'⟩ := hr ⟨i,hi⟩
  change ((v ||| (v >>> delta)) &&& m).testBit (bytePos d i) = f i
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftRight]
  rcases cases' with ⟨eq,_,hn⟩|⟨eq,_,hn⟩
  · rw [h.1 _ hn, Bool.or_false, ← eq, h.2 i hi]
  · rw [h.1 _ hn, Bool.false_or, ← eq, h.2 i hi]

private theorem byteBase (i : Nat) (hi : i < 144) : bytePos 256 i = i := by
  have h : i < 256 := by omega
  simp [bytePos, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

private theorem byteLast (i : Nat) : bytePos 1 i = i*8 := by
  simp [bytePos, Nat.mul_comm]
  omega

private theorem byteMaskEq : byteMask256 = 2^144-1 := by decide +kernel

private theorem packedBit {i v : Nat} (hv : Octet.Valid v 1) (hi : i < 144) :
    v.testBit (i*8) = true ↔ Octet.lane v i = 1 := by
  have he : (Octet.lane v i).testBit 0 = v.testBit (i*8) := by
    rw [Octet.testBit_lane, Nat.add_zero]
    rfl
  rw [← he, Nat.testBit_zero, decide_eq_true_iff]
  have := hv.2 i hi
  omega

theorem spread_valid (p : Nat) : Octet.Valid (spread p) 1 := by
  unfold spread byteUp
  exact Octet.unit_valid.land_left _

private theorem spreadTracks {p : Nat} (hp : Fits 144 p) :
    ByteTracks 1 Octet.unit (spread p) p.testBit := by
  have h0 : ByteTracks 256 byteMask256 p p.testBit := by
    constructor
    · intro i hi
      rw [byteMaskEq, Nat.testBit_two_pow_sub_one] at hi
      exact Bool.eq_false_iff.mpr fun h => by
        rw [decide_eq_true (hp i h)] at hi
        contradiction
    · intro i hi
      rw [byteBase i hi]
  have h1 := byteUpTracks h0 byteRoute128
  have h2 := byteUpTracks h1 byteRoute64
  have h3 := byteUpTracks h2 byteRoute32
  have h4 := byteUpTracks h3 byteRoute16
  have h5 := byteUpTracks h4 byteRoute8
  have h6 := byteUpTracks h5 byteRoute4
  have h7 := byteUpTracks h6 byteRoute2
  have h8 := byteUpTracks h7 byteRoute1
  exact h8

theorem spread_lane {p i : Nat} (hp : Fits 144 p) (hi : i < 144) :
    Octet.lane (spread p) i = if p.testBit i then 1 else 0 := by
  have h := (spreadTracks hp).2 i hi
  rw [byteLast] at h
  have e := packedBit (spread_valid p) hi
  rw [h] at e
  split
  · exact e.mp ‹_›
  · rename_i hn
    have hne : Octet.lane (spread p) i ≠ 1 := mt e.mpr hn
    have hlim := (spread_valid p).2 i hi
    exact Nat.eq_zero_of_le_zero (show Octet.lane (spread p) i ≤ 0 by omega)

theorem spread_spec {p : Nat} (hp : Fits 144 p) :
    Octet.Valid (spread p) 1 ∧
    ∀ i < 144, Octet.lane (spread p) i = if p.testBit i then 1 else 0 :=
  ⟨spread_valid p, fun _ hi => spread_lane hp hi⟩

private theorem gatherTracks {v : Nat} (hv : Octet.Valid v 1) :
    ByteTracks 256 byteMask256 (gather v) (fun i => v.testBit (i*8)) := by
  have h0 : ByteTracks 1 Octet.unit v (fun i => v.testBit (i*8)) := by
    constructor
    · intro i hi
      by_cases hlt : i < 1152
      · have hn : i%8 ≠ 0 := by
          intro he
          rw [(Octet.unit_bit i).mpr ⟨hlt,he⟩] at hi
          contradiction
        rw [Octet.testBit_of_lane]
        have hlim := hv.2 (i/8) (by omega)
        rcases (show Octet.lane v (i/8) = 0 ∨ Octet.lane v (i/8) = 1 by omega) with h|h
        · simp [h]
        · rw [h]
          exact Bool.eq_false_iff.mpr fun h => hn (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      · exact hv.high (Nat.le_of_not_gt hlt)
    · intro i _
      rw [byteLast]
  have h1 := byteDownTracks h0 byteRoute1
  have h2 := byteDownTracks h1 byteRoute2
  have h3 := byteDownTracks h2 byteRoute4
  have h4 := byteDownTracks h3 byteRoute8
  have h5 := byteDownTracks h4 byteRoute16
  have h6 := byteDownTracks h5 byteRoute32
  have h7 := byteDownTracks h6 byteRoute64
  have h8 := byteDownTracks h7 byteRoute128
  exact h8

theorem gather_fits {v : Nat} (hv : Octet.Valid v 1) : Fits 144 (gather v) := by
  intro i hi
  by_contra hn
  have h : byteMask256.testBit i = false := by
    rw [byteMaskEq, Nat.testBit_two_pow_sub_one, decide_eq_false hn]
  rw [(gatherTracks hv).1 i h] at hi
  contradiction

theorem gather_bit {v i : Nat} (hv : Octet.Valid v 1) (hi : i < 144) :
    (gather v).testBit i = true ↔ Octet.lane v i = 1 := by
  have h := (gatherTracks hv).2 i hi
  rw [byteBase i hi] at h
  rw [h, packedBit hv hi]

theorem gather_spec {v : Nat} (hv : Octet.Valid v 1) :
    Fits 144 (gather v) ∧
    ∀ i < 144, (gather v).testBit i = true ↔ Octet.lane v i = 1 :=
  ⟨gather_fits hv, fun _ hi => gather_bit hv hi⟩

end StickSearch

-- FlowMarks
namespace StickSearch
noncomputable section

open Finset

private theorem laneRotateSite {v a d : Nat} (hv : Octet.Valid v a)
    (hd : d ≤ 144) (x : Site) :
    Octet.lane (Octet.rotate v d) x.val = Octet.lane v (x+d).val := by
  rw [Octet.lane_rotate hv hd (val144 x), ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

private theorem oneOr (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : Nat) ||| (if Q then 1 else 0 : Nat)) =
      if P ∨ Q then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp only [hp,hq] <;> decide

theorem mark_valid (p : Nat) {d : Nat} (hd : d ≤ 45) :
    Octet.Valid (mark (spread p) d) 1 :=
  ((spread_valid p).rotate (show d ≤ 144 by omega)).lor
    ((spread_valid p).rotate (Nat.sub_le 144 d))

theorem mark_lane {p d : Nat} (hp : Fits 144 p) (hd : d ≤ 45) (z : Site) :
    Octet.lane (mark (spread p) d) z.val =
      if touches (cells p) z d then 1 else 0 := by
  have hd' : d ≤ 144 := by omega
  rw [mark, Nat.lor_eq, Nat.sub_eq, Octet.lane_lor,
    laneRotateSite (spread_valid p) hd' z,
    laneRotateSite (spread_valid p) (Nat.sub_le 144 d) z,
    spread_lane hp (val144 _), spread_lane hp (val144 _),
    Nat.cast_sub hd', ZMod.natCast_self, zero_sub, ← sub_eq_add_neg]
  unfold touches
  simp only [inCells]
  exact oneOr _ _

theorem joinMark_valid {v hop : Nat} (hv : Octet.Valid v 1) (hh : hop ≤ 45) :
    Octet.Valid (joinMark v hop) 1 := by
  unfold joinMark
  cases Nat.beq hop 0
  · exact hv.lor (hv.rotate (by omega))
  · exact hv

theorem joinMark_lane {p d hop : Nat} (hp : Fits 144 p) (hd : d ≤ 45)
    (hh : hop ≤ 45) (x : Site) :
    Octet.lane (joinMark (mark (spread p) d) hop) x.val =
      if ∃ y ∈ ({x,x+hop} : Finset Site), touches (cells p) y d then 1 else 0 := by
  by_cases he : hop = 0
  · subst hop
    change Octet.lane (mark (spread p) d) x.val = _
    rw [mark_lane hp hd]
    simp
  have hn : Nat.beq hop 0 = false :=
    Bool.eq_false_iff.mpr (fun h => he (Nat.beq_eq.mp h))
  unfold joinMark
  rw [hn]
  let w := mark (spread p) d
  change Octet.lane (w ||| Octet.rotate w hop) x.val = _
  rw [Octet.lane_lor, laneRotateSite (mark_valid p hd) (show hop ≤ 144 by omega) x]
  unfold w
  rw [mark_lane hp hd, mark_lane hp hd, oneOr]
  simp

private theorem countPlus {D : Finset ℕ} {d : ℕ} (hn : d ∉ D)
    (P : ℕ → Prop) [DecidablePred P] :
    (D.filter P).card + (if P d then 1 else 0) = ((insert d D).filter P).card := by
  have h : d ∉ D.filter P := fun hd => hn (mem_filter.mp hd).1
  rw [Finset.filter_insert]
  by_cases hp : P d
  · rw [if_pos hp, if_pos hp, card_insert_of_notMem h]
  · rw [if_neg hp, if_neg hp, Nat.add_zero]

-- Add one new label. V counts the cross labels of individual sites, and
-- G counts their union for the pair, once per label even when hop is zero.
theorem addMarks {p hop d v g : Nat} {x : Site} {D : Finset ℕ}
    (hp : Fits 144 p) (hh : hop ≤ 45) (hc : D.card < 45) (hd : d ≤ 45) (hn : d ∉ D)
    (hv : Octet.Valid v D.card)
    (hvl : ∀ z : Site, Octet.lane v z.val = (spokes (cells p) z D).card)
    (hg : Octet.Valid g D.card)
    (hgl : Octet.lane g x.val = (bothSpokes (cells p) {x,x+hop} D).card) :
    let w := mark (spread p) d
    let v' := Nat.add v w
    let g' := Nat.add g (joinMark w hop)
    let D' := insert d D
    Octet.Valid v' D'.card ∧
      (∀ z : Site, Octet.lane v' z.val = (spokes (cells p) z D').card) ∧
      Octet.Valid g' D'.card ∧
      Octet.lane g' x.val = (bothSpokes (cells p) {x,x+hop} D').card := by
  have hcap : D.card + 1 ≤ 255 := by omega
  have hw := mark_valid p hd
  have hpair := joinMark_valid hw hh
  dsimp only
  rw [card_insert_of_notMem hn]
  refine ⟨hv.add hw hcap, ?_, hg.add hpair hcap, ?_⟩
  · intro z
    rw [Nat.add_eq, Octet.lane_add hv hw hcap (val144 z), hvl, mark_lane hp hd]
    exact countPlus hn (touches (cells p) z)
  · rw [Nat.add_eq, Octet.lane_add hg hpair hcap (val144 x), hgl, joinMark_lane hp hd hh]
    exact countPlus hn (fun j => ∃ y ∈ ({x,x+hop} : Finset Site), touches (cells p) y j)

end
end StickSearch

-- FlowState
namespace StickSearch
noncomputable section
open Finset

structure AnchorPick (H : Site → ℕ) (s : Frame) (x : Site) (r hop : ℕ) : Prop where
  valid : Valid H s
  hn : s.u ≠ 0
  hr : r=1 ∨ r=2
  hh : hop ≤ 45
  hb : ({x,x+hop} : Finset Site).card=r
  hsub : ∀ z ∈ ({x,x+hop} : Finset Site), z ∉ cells s.p ∧ s.k ≤ H z
  hpair : r=2 → ∃ z ∈ ({x,x+hop} : Finset Site), z + s.k ∈ ({x,x+hop} : Finset Site)

structure ScanInv (H : Site → ℕ) (s : Frame) (x : Site) (r hop : ℕ) (D : Finset ℕ)
    (u e i v b g m f a bal : ℕ) : Prop where
  pos : Cursor (cut s.u) u D
  energy : e = s.e + weight s.k + ∑ j ∈ D, weight j
  count : i = D.card + (r-1)
  cv : Octet.Valid v D.card
  cl : ∀ z : Site, Octet.lane v z.val = (spokes (cells s.p) z D).card
  cg : Octet.Valid g D.card
  gl : Octet.lane g x.val = (bothSpokes (cells s.p) {x,x+hop} D).card
  best : b ≤ D.card
  mx : ∀ z : Site, Octet.lane v z.val ≤ b
  mr : r ≤ m
  ff : Octet.Valid f 1
  height : m + Octet.lane f x.val ≤ population H s (top u)
  fees : Octet.Valid a (45-top u)
  book : Octet.lane a x.val + layerTotal H s (top u) ≤ bal + m * top u

variable {H : Site → ℕ} {s : Frame} {x : Site} {r hop : ℕ} {D : Finset ℕ}
    {u e i v b g m f a bal : ℕ}

theorem AnchorPick.start (pick : AnchorPick H s x r hop) :
    ScanInv H s x r hop ∅ (cut s.u) (Nat.add s.e (Nat.shiftRight (data s.u) 6))
      (Nat.sub r 1) 0 0 0 r 0 0 (Nat.sub s.b (Nat.mul r s.k)) := by
  have hp : r ≤ population H s s.k := pick.hb ▸ population_lower pick.hsub
  have hle : top (cut s.u) ≤ s.k := (topCutLT pick.valid.fu pick.hn).le
  have hk : s.k ≤ 45 := (labelTop pick.valid.fu pick.hn).1.2.1
  refine ⟨cursor0 pick.valid.fu.cut,?_,by simp,Octet.zero_valid,?_,
    Octet.zero_valid,?_,by simp,by simp,le_rfl,Octet.zero_valid.mono (by decide),?_,
    Octet.zero_valid.mono (Nat.zero_le _),?_⟩
  · rw [dataCharge pick.valid.fu pick.hn, sum_empty, Nat.add_zero]
    rfl
  · simp [spokes]
  · simp [bothSpokes]
  · rw [Octet.lane_zero,Nat.add_zero]
    exact hp.trans (population_anti H s hle)
  · have hc := (dropTotal hle hp).trans (layerTotal_le pick.valid hk)
    rw [Nat.mul_sub] at hc
    rw [Octet.lane_zero,Nat.sub_eq,Nat.mul_eq]
    omega

theorem ScanInv.atEnd (h : ScanInv H s x r hop D u e i v b g m f a bal) :
    Octet.lane a x.val ≤ bal := by
  have he := h.height
  have hl := floorTotal (show m ≤ population H s (top u) by omega)
  have hb := h.book
  omega

end
end StickSearch

-- FlowArith
namespace StickSearch
noncomputable section

theorem edgeNum_spec (k d m : ℕ) : edgeNum k d m = edgeCap k d m := by
  unfold edgeNum edgeCap
  by_cases h : d * 2 ≤ k
  · have ht : Nat.ble (Nat.mul d 2) k = true := Nat.ble_eq_true_of_le h
    rw [ht, if_neg (by omega : ¬ k < 2*d)]
    exact Nat.shiftRight_eq_div_pow (m*(m-1)) 1
  · have hf : Nat.ble (Nat.mul d 2) k = false := Bool.eq_false_iff.mpr (by
      simp only [ne_eq, Nat.ble_eq]
      exact h)
    rw [hf, if_pos (by omega : k < 2*d)]
    exact Nat.shiftRight_eq_div_pow (m*m) 2

theorem stepSame_spec (n k d m E i b : ℕ) :
    stepSame n k d m E i b = true ↔
      E ≤ limE (n+m) ∧ i ≤ m*b + edgeCap k d m := by
  unfold stepSame
  rw [edgeNum_spec, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  rfl

theorem nextM_spec (n k d m E j r b : ℕ) :
    nextM m (stepSame n k d m E (j+(r-1)) b) = layerM n k d r b E j m := by
  have h := stepSame_spec n k d m E (j+(r-1)) b
  unfold layerM
  cases e : stepSame n k d m E (j+(r-1)) b with
  | false =>
    rw [if_neg (fun hh => Bool.false_ne_true (e.symm.trans (h.mpr hh)))]
    rfl
  | true =>
    rw [if_pos (h.mp e)]
    rfl

-- A clear comparison mask certifies that no lane reaches b+1.
private theorem maxMasked (b z : ℕ) (a : ℕ → ℕ)
    (hz : ∀ i < 144, Octet.lane z i = if b+1 ≤ a i then 1 else 0)
    (hle : ∀ i < 144, a i ≤ b+1) :
    let q := Bool.rec (motive := fun _ => Nat) (Nat.add b 1) b (Nat.beq z 0)
    q ≤ b+1 ∧ ∀ i < 144, a i ≤ q := by
  by_cases h : z = 0
  · subst z
    refine ⟨Nat.le_succ _, fun i hi => Nat.le_of_not_lt (fun ht => ?_)⟩
    have h' := hz i hi
    rw [Octet.lane_zero,if_pos (show b+1 ≤ a i from ht)] at h'
    exact Nat.zero_ne_one h'
  · have hf : Nat.beq z 0 = false := Bool.eq_false_iff.mpr (by
      simp only [ne_eq,Nat.beq_eq]
      exact h)
    rw [hf]
    exact ⟨le_rfl,hle⟩

theorem maxInc_spec {v b : ℕ} (hv : Octet.Valid v 45) (hb : b ≤ 45)
    (hle : ∀ i < 144, Octet.lane v i ≤ b+1) :
    maxInc v b ≤ b+1 ∧ ∀ i < 144, Octet.lane v i ≤ maxInc v b := by
  unfold maxInc
  exact maxMasked b (Octet.ge v (Nat.add b 1)) (Octet.lane v)
    (fun _ hi => Octet.lane_ge (hv.mono (by decide : 45 ≤ 127))
      (show b+1 ≤ 128 from le_trans (Nat.succ_le_succ hb) (by decide)) hi) hle

theorem permit_spec (bal : ℕ) {a : ℕ} (ha : Octet.Valid a 45) :
    Octet.Valid (permit a bal) 1 ∧
      ∀ x < 144, Octet.lane (permit a bal) x = 1 ↔ Octet.lane a x ≤ bal := by
  unfold permit
  by_cases h : 45 ≤ bal
  · rw [Nat.ble_eq_true_of_le h]
    exact ⟨Octet.unit_valid, fun _ hx =>
      ⟨fun _ => (ha.2 _ hx).trans h, fun _ => Octet.lane_unit hx⟩⟩
  · have hf : Nat.ble 45 bal = false := Bool.eq_false_iff.mpr (by simp only [ne_eq, Nat.ble_eq]; exact h)
    rw [hf]
    refine ⟨Octet.unit_valid.xor (Octet.ge_valid a (bal+1)), fun x hx => ?_⟩
    change Octet.lane (Octet.unit ^^^ Octet.ge a (bal+1)) x = 1 ↔ _
    rw [Octet.lane_xor, Octet.lane_unit hx,
      Octet.lane_ge (ha.mono (by decide : 45 ≤ 127)) (by omega : bal+1 ≤ 128) hx]
    split
    · rw [Nat.xor_self]
      omega
    · rw [Nat.xor_zero]
      omega

-- The zero-threshold shortcut gives the same complement as the ordinary test.
private theorem low_eq {g : ℕ} (hg : Octet.Valid g 45) (t : ℕ) :
    Bool.rec (motive := fun _ => Nat) (Nat.xor Octet.unit (Octet.ge g t)) 0
      (Nat.beq t 0) = Octet.unit ^^^ Octet.ge g t := by
  by_cases h : t = 0
  · subst t
    have hz : Octet.ge g 0 = Octet.unit := by
      apply (Octet.ge_valid _ _).ext Octet.unit_valid
      intro x hx
      rw [Octet.lane_ge (hg.mono (by decide : 45 ≤ 127)) (by decide : 0 ≤ 128) hx,
        if_pos (Nat.zero_le _), Octet.lane_unit hx]
    rw [hz,Nat.xor_self]
    rfl
  · have hf : Nat.beq t 0 = false := Bool.eq_false_iff.mpr (by simp only [ne_eq, Nat.beq_eq]; exact h)
    rw [hf]
    rfl

theorem nextF_bit {r j g f : ℕ} (k d m b : ℕ) (ok : Bool)
    (hr : 1 ≤ r ∧ r ≤ 2) (hj : j ≤ 45) (hg : Octet.Valid g 45) (hf : Octet.Valid f 1) :
    let m' := nextM m ok
    let F' := nextF k d m' r (j+(r-1)) b g f ok
    Octet.Valid F' 1 ∧ ∀ x < 144, Octet.lane F' x =
      layerF k d r b j (Octet.lane g x) m m' (Octet.lane f x) := by
  let m' := nextM m ok
  let t := j+(r-1) - ((m'-r)*b + edgeCap k d m')
  let z := Bool.rec (motive := fun _ => Nat) 0 f ok
  have hz : Octet.Valid z 1 ∧ ∀ x, Octet.lane z x =
      if m' = m then Octet.lane f x else 0 := by
    unfold z m' nextM
    cases ok
    · change Octet.Valid 0 1 ∧ ∀ x, Octet.lane 0 x = if m+1 = m then Octet.lane f x else 0
      exact ⟨Octet.zero_valid.mono (by decide), fun x => by simp⟩
    · change Octet.Valid f 1 ∧ ∀ x, Octet.lane f x = if m = m then Octet.lane f x else 0
      exact ⟨hf, fun x => by simp⟩
  have hF : nextF k d m' r (j+(r-1)) b g f ok = (Octet.unit ^^^ Octet.ge g t) ||| z := by
    unfold nextF
    rw [edgeNum_spec]
    change (Bool.rec (motive := fun _ => Nat) (Nat.xor Octet.unit (Octet.ge g t)) 0
      (Nat.beq t 0) ||| z) = _
    rw [low_eq hg]
  have ht : t ≤ 128 := by unfold t; omega
  dsimp only
  rw [hF]
  refine ⟨(Octet.unit_valid.xor (Octet.ge_valid _ _)).lor hz.1, fun x hx => ?_⟩
  rw [Octet.lane_lor, Octet.lane_xor, Octet.lane_unit hx,
    Octet.lane_ge (hg.mono (by decide : 45 ≤ 127)) ht hx]
  unfold layerF
  by_cases h : t ≤ Octet.lane g x
  · have hp : j+(r-1) ≤ Octet.lane g x + (m'-r)*b + edgeCap k d m' := by
      unfold t at h
      omega
    rw [if_pos h, Nat.xor_self, Nat.zero_or, if_pos hp]
    exact hz.2 x
  · have hp : ¬ j+(r-1) ≤ Octet.lane g x + (m'-r)*b + edgeCap k d m' := by
      unfold t at h
      omega
    rw [if_neg h, Nat.xor_zero, if_neg hp]
    have hzx := hz.1.2 x hx
    rcases show Octet.lane z x = 0 ∨ Octet.lane z x = 1 by omega with h0|h1
    · rw [h0,Nat.or_zero]
    · rw [h1,Nat.or_self]

theorem nextF_spec {r j g f : ℕ} (n k d m E b : ℕ)
    (hr : 1 ≤ r ∧ r ≤ 2) (hj : j ≤ 45) (hg : Octet.Valid g 45) (hf : Octet.Valid f 1) :
    let ok := stepSame n k d m E (j+(r-1)) b
    let m' := nextM m ok
    let F' := nextF k d m' r (j+(r-1)) b g f ok
    Octet.Valid F' 1 ∧ ∀ x < 144, Octet.lane F' x =
      layerF k d r b j (Octet.lane g x) m m' (Octet.lane f x) :=
  nextF_bit k d m b (stepSame n k d m E (j+(r-1)) b) hr hj hg hf

end
end StickSearch

-- Forecast
namespace StickSearch
noncomputable section
open Finset
variable {H : Site → ℕ} {s : Frame} {x : Site} {r hop : ℕ} {D : Finset ℕ}
    {u e i v b g m f a bal : ℕ}

theorem ScanInv.maxNext (h : ScanInv H s x r hop D u e i v b g m f a bal)
    {d : ℕ} (hd : d ≤ 45) (hc : D.card < 45) :
    let v' := Nat.add v (mark (spread s.p) d)
    maxInc v' b ≤ D.card+1 ∧ ∀ z : Site, Octet.lane v' z.val ≤ maxInc v' b := by
  have hv := h.cv
  have hw := mark_valid s.p hd
  have hc' : D.card+1 ≤ 255 := by omega
  have hv' := (hv.add hw hc').mono (show D.card+1 ≤ 45 by omega)
  have hle : ∀ j < 144, Octet.lane (v + mark (spread s.p) d) j ≤ b+1 := by
    intro j hj
    have ht := h.mx (j : Site)
    rw [ZMod.val_natCast_of_lt hj] at ht
    rw [Octet.lane_add hv hw hc' hj]
    exact Nat.add_le_add ht (hw.2 j hj)
  obtain ⟨hb,hm⟩ := maxInc_spec hv' (h.best.trans hc.le) hle
  exact ⟨hb.trans (Nat.add_le_add_right h.best 1),fun z => hm _ (val144 z)⟩

theorem ScanInv.forecast (pick : AnchorPick H s x r hop)
    (h : ScanInv H s x r hop D u e i v b g m f a bal)
    {D' : Finset ℕ} {e' i' b' g' : ℕ}
    (hd : label (cut s.u) (top u))
    (hc : D'.card ≤ 45)
    (hp : pending (cut s.u) (top u) = D')
    (he : e' = s.e + weight s.k + ∑ j ∈ D', weight j)
    (hi : i' = D'.card + (r-1))
    (hg : Octet.Valid g' D'.card)
    (hgl : Octet.lane g' x.val = (bothSpokes (cells s.p) {x,x+hop} D').card)
    (hm : ∀ z, (spokes (cells s.p) z D').card ≤ b') :
    let ok := stepSame s.n s.k (top u) m e' i' b'
    let m' := nextM m ok
    let f' := nextF s.k (top u) m' r i' b' g' f ok
    Octet.Valid f' 1 ∧ m' + Octet.lane f' x.val ≤ population H s (top u) := by
  have hh : e' = s.e + ∑ j ∈ pending s.u (top u), weight j := by
    rw [sumCut pick.valid.fu pick.hn hd,hp,← Nat.add_assoc]
    exact he
  have hs := layerStep pick.valid pick.hn pick.hr pick.hb pick.hsub pick.hpair hd hh
    (congrArg Finset.card hp.symm) (hp.symm ▸ hgl) (by rw [hp]; exact hm)
    h.mr (h.ff.2 _ (val144 x)) h.height
  have hr : 1 ≤ r ∧ r ≤ 2 := by have := pick.hr; omega
  obtain ⟨hv,hl⟩ := nextF_spec s.n s.k (top u) m e' b' hr hc (hg.mono hc) h.ff
  dsimp only
  rw [hi]
  refine ⟨hv,?_⟩
  rw [hl _ (val144 x), nextM_spec]
  exact hs

end
end StickSearch

-- HeightChoices
namespace StickSearch

def putHeight (z i k : ℕ) := Nat.add z (Nat.shiftLeft k (Nat.mul i 8))

-- Reject a deficient endpoint first, then test the sum of both heights.
def options (z k b : Nat) : Nat :=
  let y := Octet.rotate z k
  let t := Nat.sub k b
  gather (Nat.land (Nat.land (Octet.ge z t) (Octet.ge y t))
    (Octet.ge (Nat.add z y) (Nat.sub (Nat.mul k 2) b)))

private theorem short_high {k u : Nat} (hk : k ≤ 47) (hu : 8 ≤ u) :
    k.testBit u = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : k < 2^8)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hu))

private theorem single_lane {k : Nat} (hk : k ≤ 47) (i j : Nat) :
    Octet.lane (k <<< (i*8)) j = if j = i then k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Octet.testBit_lane, Nat.testBit_shiftLeft]
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, decide_eq_true (show i*8 + t ≥ i*8 by omega),
      Bool.true_and, Nat.add_sub_cancel_left]
    by_cases ht : t < 8
    · rw [decide_eq_true ht,Bool.true_and]
    · rw [short_high hk (by omega),Bool.and_false]
  · rw [if_neg he, Nat.zero_testBit]
    by_cases ht : t < 8
    · rcases lt_or_gt_of_ne he with hj | hj
      · rw [decide_eq_false (show ¬ j*8 + t ≥ i*8 by omega), Bool.false_and, Bool.and_false]
      · rw [short_high hk (by omega), Bool.and_false, Bool.and_false]
    · rw [decide_eq_false ht,Bool.false_and]

private theorem single_lt {k n i : Nat} (hk : k ≤ 47) (hi : i*8+8 ≤ n) :
    k <<< (i*8) < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [Nat.testBit_shiftLeft, short_high hk (by omega), Bool.and_false]

private theorem single_valid {k i : Nat} (hk : k ≤ 47) (hi : i < 144) :
    Octet.Valid (k <<< (i*8)) 47 := by
  refine ⟨single_lt hk (by omega), fun j _ => ?_⟩
  rw [single_lane hk]
  split <;> omega

theorem putHeight_spec {z i k : Nat} (hz : Octet.Valid z 47) (hi : i < 144)
    (hz0 : Octet.lane z i = 0) (hk : k ≤ 47) :
    Octet.Valid (putHeight z i k) 47 ∧
      ∀ j < 144, Octet.lane (putHeight z i k) j = if j=i then k else Octet.lane z j := by
  have hs := single_valid hk hi
  have update (j : Nat) (hj : j < 144) :
      Octet.lane (putHeight z i k) j = if j=i then k else Octet.lane z j := by
    change Octet.lane (z + (k <<< (i*8))) j = _
    rw [Octet.lane_add hz hs (by decide) hj, single_lane hk]
    by_cases he : j = i <;> simp [he, hz0]
  refine ⟨⟨(hz.add hs (by decide)).1, fun j hj => ?_⟩,update⟩
  rw [update j hj]
  split
  · exact hk
  · exact hz.2 j hj

private theorem maskValid (z y t u : Nat) :
    Octet.Valid ((Octet.ge z t &&& Octet.ge y t) &&& Octet.ge (z+y) u) 1 :=
  ((Octet.ge_valid z t).land _).land _

theorem options_fits (z k b : Nat) : Fits 144 (options z k b) :=
  gather_fits (maskValid z (Octet.rotate z k) (k-b) (k*2-b))

private theorem threeAnd (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    (((if P then 1 else 0 : Nat) &&& (if Q then 1 else 0 : Nat)) &&&
      (if R then 1 else 0 : Nat)) = 1 ↔ P ∧ Q ∧ R := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
    simp only [hp,hq,hr] <;> decide

private theorem enough (k b x y : Nat) :
    (k-b ≤ x ∧ k-b ≤ y ∧ k*2-b ≤ x+y) ↔ (k-x)+(k-y) ≤ b := by
  omega

theorem options_spec {z k b i : Nat}
    (hz : Octet.Valid z 47) (hk : k ≤ 47) (_hb : b ≤ 3) (hi : i < 144) :
    (options z k b).testBit i = true ↔
      (k-Octet.lane z i) + (k-Octet.lane z ((i+k)%144)) ≤ b := by
  have hd : k ≤ 144 := by omega
  have hy := hz.rotate hd
  have hsum := hz.add hy (by decide)
  have ht : k-b ≤ 128 := by omega
  have hu : k*2-b ≤ 128 := by omega
  refine (gather_bit (maskValid z (Octet.rotate z k) (k-b) (k*2-b)) hi).trans ?_
  rw [Octet.lane_land, Octet.lane_land, Octet.lane_ge (hz.mono (by decide)) ht hi,
    Octet.lane_ge (hy.mono (by decide)) ht hi,
    Octet.lane_ge (hsum.mono (by decide)) hu hi,
    Octet.lane_add hz hy (by decide) hi, Octet.lane_rotate hz hd hi, threeAnd]
  exact enough _ _ _ _

end StickSearch

-- S27Start
namespace StickSearch
noncomputable section
open Finset

-- At the empty frame, every distance in [1,45] is required. Subsequent
-- insertions only forget requirements that could already be realized.
def startFrame (b : ℕ) : Frame := ⟨0,0,2^45-1,0,0,b⟩

theorem emptyOK {H : Site → ℕ} {B : ℕ} (hs : (∑ z, H z) ≤ B)
    (hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ z : Site, d ≤ H z ∧ d ≤ H (z+d)) :
    Valid H (startFrame B) := by
  have empty : cells 0 = ∅ := by ext; simp [cells]
  constructor
  · intro i hi
    change Nat.testBit 0 i = true at hi
    simp at hi
  · intro i hi
    change Nat.testBit 0 i = true at hi
    simp at hi
  · intro i hi
    change (2^45 - 1 : ℕ).testBit i = true at hi
    rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
  · intro x
    simp [startFrame,empty]
  · simp [startFrame,empty]
  · simp [startFrame,empty,pairCost]
  · intro d hd x
    simp [startFrame,empty]
  · exact fun d hd => hc d hd.1 hd.2.1
  · simpa [startFrame,empty] using hs

def pairFrame (B : ℕ) : Frame := ((startFrame B).take 0 47).take 47 47

end
end StickSearch

-- Profile
namespace StickSearch
noncomputable section
open Finset

def level (z : ℕ) (x : Site) := Octet.lane z x.val

structure Profile (H : Site → ℕ) (s : Frame) (z : ℕ) : Prop where
  valid : Valid H s
  initial : (∑ x, H x) ≤ 469
  ok : Octet.Valid z 47
  outside : ∀ x ∉ cells s.p, level z x = 0
  le : ∀ x, level z x ≤ H x
  mass : (∑ x, level z x) + s.b = 469

variable {H : Site → ℕ} {s : Frame} {z : ℕ}

theorem profileZero (hs : (∑ x, H x) ≤ 469)
    (hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ x : Site, d ≤ H x ∧ d ≤ H (x+d)) :
    Profile H (startFrame 469) 0 := by
  refine ⟨emptyOK hs hc,hs,Octet.zero_valid.mono (by decide),?_,?_,?_⟩ <;>
    simp [level,startFrame]

theorem Profile.drop (p : Profile H s z) (hn : s.u ≠ 0) :
    Profile H s.drop z :=
  ⟨validDrop p.valid hn,p.initial,p.ok,p.outside,p.le,p.mass⟩

theorem Profile.take (p : Profile H s z) {x : Site} {k : ℕ}
    (hx : x ∉ cells s.p) (hk : k ≤ H x) (h47 : k ≤ 47) :
    Profile H (s.take x.val k) (putHeight z x.val k) := by
  obtain ⟨hv,hw⟩ := putHeight_spec p.ok (val144 x) (p.outside x hx) h47
  have he (y : Site) : level (putHeight z x.val k) y = level z y + (if y=x then k else 0) := by
    unfold level
    rw [hw y.val (val144 y)]
    by_cases hh : y=x
    · subst y
      have hp := p.outside x hx
      simp [level] at hp
      simp [hp]
    have hne : y.val ≠ x.val := fun h => hh (ZMod.val_injective 144 h)
    simp [hne,hh]
  refine ⟨validTake p.valid hx hk,p.initial,hv,?_,?_,?_⟩
  · intro y hy
    dsimp only [Frame.take] at hy
    rw [cellAdd,mem_insert] at hy
    rw [he, if_neg (fun hyx => hy (.inl hyx)),Nat.add_zero]
    exact p.outside y (fun h => hy (.inr h))
  · intro y
    rw [he]
    by_cases hh : y=x
    · subst y
      rw [p.outside x hx,if_pos rfl,Nat.zero_add]
      exact hk
    rw [if_neg hh,Nat.add_zero]
    exact p.le y
  · have hcost := (compInsert _ x hx H).trans_le p.valid.budget
    have hm := p.mass
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,Frame.take]
    omega

theorem Profile.total (p : Profile H s z) : 469 - s.b ≤ ∑ x, H x := by
  have hle := sum_le_sum (s:=univ) (fun i _ => p.le i)
  have := p.mass
  omega

theorem Profile.residual (p : Profile H s z) :
    (∑ x, (H x - level z x)) ≤ s.b := by
  have he : (∑ x, (H x - level z x)) + (∑ x, level z x) = ∑ x, H x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (p.le i))
  have hm := p.mass
  have hi := p.initial
  omega

theorem Profile.choice (p : Profile H s z) (hb : s.b ≤ 3)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 47) {x : Site} (hx : k ≤ H x)
    (hy : k ≤ H (x+k)) : (options z k s.b).testBit x.val = true := by
  let y := x + k
  have hkv : (k : Site).val = k := ZMod.val_natCast_of_lt (by omega : k < 144)
  have hne : x ≠ y := by
    intro h
    have h0 := add_left_cancel (show x + 0 = x + (k : Site) by rw [add_zero]; exact h)
    rw [← h0, ZMod.val_zero] at hkv
    omega
  have hsum : (∑ w ∈ ({x,y} : Finset Site), (H w - level z w)) ≤ s.b :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)).trans p.residual
  rw [sum_pair hne] at hsum
  have he : y.val = (x.val+k)%144 := by rw [show y = x+k from rfl,ZMod.val_add,hkv]
  rw [options_spec p.ok hk hb (val144 x),← he]
  change k - level z x + (k - level z y) ≤ s.b
  exact le_trans (Nat.add_le_add (Nat.sub_le_sub_right hx _) (Nat.sub_le_sub_right hy _)) hsum

end
end StickSearch

-- ProfilesRoot
namespace StickSearch
noncomputable section
open Finset

def axisRoot (a : ℕ) : Frame :=
  let s := pairFrame 469
  (if a = 47 then s else s.take a 46).take (a + 46) 46

def axisZ (a : ℕ) : ℕ :=
  let z := putHeight (putHeight 0 0 47) 47 47
  putHeight (if a = 47 then z else putHeight z a 46) (a + 46) 46

private theorem freshPair {u : Site} (h0 : u.val ≠ 0) (h47 : u.val ≠ 47) :
    u ∉ cells (pairFrame 469).p := by
  have ne0 : u ≠ 0 := fun e => h0 (congrArg ZMod.val e)
  have ne47 : u ≠ 47 := fun e => h47 (congrArg ZMod.val e)
  change u ∉ cells (((startFrame 469).take (0 : Site).val 47).take (47 : Site).val 47).p
  dsimp only [Frame.take]
  rw [cellAdd, cellAdd]
  simp [startFrame, cells, ne0, ne47]

theorem axis_start (x : ℕ → Site) (h47 : x 47 = 0)
    (ha : 2 ≤ (x 46).val) (hb : (x 46).val ≤ 72) (hc : (∑ z, high x z) ≤ 469) :
    Profile (high x) (axisRoot (x 46).val) (axisZ (x 46).val) := by
  have cover (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 47) :
      d ≤ high x (x d) ∧ d ≤ high x (x d + d) := by
    have hi := mem_Icc.mpr ⟨hd, hu⟩
    exact ⟨le_high hi (by simp), le_high hi (by simp)⟩
  have start := profileZero hc (fun d hd hu => ⟨x d, cover d hd (by omega)⟩)
  have top := cover 47 (by decide) le_rfl
  simp only [h47, zero_add, Nat.cast_ofNat] at top
  have left := start.take (by simp [startFrame, cells] : (0 : Site) ∉ cells (startFrame 469).p)
    top.1 le_rfl
  have free47 : (47 : Site) ∉ cells ((startFrame 469).take (0 : Site).val 47).p := by
    dsimp only [Frame.take]
    rw [cellAdd]
    simp [startFrame, cells, show (47 : Site) ≠ 0 by decide]
  have pair : Profile (high x) (pairFrame 469) (putHeight (putHeight 0 0 47) 47 47) :=
    left.take free47 top.2 le_rfl
  have next := cover 46 (by decide) (by decide)
  simp only [Nat.cast_ofNat] at next
  have hv : (x 46 + 46).val = (x 46).val + 46 := by
    rw [ZMod.val_add, show (46 : Site).val = 46 by decide, Nat.mod_eq_of_lt (by omega)]
  have free : x 46 + 46 ∉ cells (pairFrame 469).p := freshPair (by omega) (by omega)
  dsimp only [axisRoot, axisZ]
  rw [← hv]
  by_cases he : (x 46).val = 47
  · rw [if_pos he, if_pos he]
    exact pair.take free next.2 (by decide)
  rw [if_neg he, if_neg he]
  have first := pair.take (freshPair (u := x 46) (by omega) he) next.1 (by decide)
  have fresh : x 46 + 46 ∉ cells ((pairFrame 469).take (x 46).val 46).p := by
    dsimp only [Frame.take]
    rw [cellAdd, mem_insert]
    have ne : x 46 + 46 ≠ x 46 := fun e => by
      have := congrArg ZMod.val e
      omega
    exact not_or.mpr ⟨ne, free⟩
  exact first.take fresh next.2 (by decide)

end
end StickSearch

-- FitSpan
namespace StickSearch
noncomputable section
open Finset

def minX (a b : Nat) : Nat := Bool.rec b a (Nat.ble a b)
def bandCost (q l r : Nat) : Nat :=
  Nat.sub 469 (Nat.div (Nat.sub 3663 (Nat.mul 5 (minX q (Nat.add l r)))) 7)
def qNext (q l r k : Nat) := minX q (Nat.add (Nat.add l r) k)
def lNext (l i : Nat) := widerX l (rimX i)
def rNext (r i : Nat) := widerX r (portX i)
def Frame.less (s : Frame) (a : Nat) : Frame := {s with b := s.b - a}

structure FitSpan (x : ℕ → Site) (q l r : Nat) : Prop where
  hq : q ≤ 93
  hl : l ≤ 48
  hr : 47 ≤ r
  hu : r ≤ 95
  band : QBand x q l r

variable {x : ℕ → Site} {s : Frame} {k q l r i z : Nat}

private theorem toDiv (a b : ℕ) : Nat.div a b = a / b := rfl

theorem minX_eq (a b) : minX a b = min a b := by
  unfold minX
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h,min_eq_left h]
  · rw [show Nat.ble a b = false by rw [← Bool.not_eq_true,Nat.ble_eq];exact h,
      min_eq_right (le_of_not_ge h)]

theorem FitSpan.start (hx : x 47 = 0) (h2 : 2 ≤ (x 46).val) (h72 : (x 46).val ≤ 72) :
    FitSpan x 93 0 (min 93 ((x 46).val + 46)) :=
  ⟨le_rfl, by decide, by omega, by omega,bandStart hx h72⟩

theorem FitSpan.charge (h : FitSpan x q l r)
    (he : 7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663)
    (hx : (∑ u, high x u) ≤ 469) :
    (∑ u, high x u) + bandCost q l r ≤ 469 := by
  have hb := h.band.size h.hl h.hu
  unfold bandCost
  rw [minX_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,toDiv,Nat.sub_eq]
  omega

theorem FitSpan.next (h : FitSpan x q l r) (hk : 1 ≤ k)
    {u : Site} (hu : k ≤ high x u) :
    FitSpan x (qNext q l r k) (lNext l u.val) (rNext r u.val) := by
  rw [qNext,minX_eq,Nat.add_eq,Nat.add_eq]
  refine ⟨(min_le_left _ _).trans h.hq,?_,?_,?_,h.band.add h.hq h.hl h.hr h.hu hk hu⟩
  · rw [lNext,widerX_eq,rimX_eq]
    have := h.hl
    split <;> omega
  · rw [rNext,widerX_eq]
    exact h.hr.trans (le_max_left ..)
  · rw [rNext,widerX_eq,portX_eq]
    have := h.hu
    split <;> omega

theorem bandCost_mono (q l r i k : ℕ) :
    bandCost q l r ≤ bandCost (qNext q l r k) (lNext l i) (rNext r i) := by
  simp only [bandCost,qNext,lNext,rNext,widerX_eq,minX_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,toDiv]
  omega

theorem bandCost_two (q l r i j k : ℕ) :
    bandCost q l r ≤ bandCost (qNext q l r k) (lNext (lNext l i) j) (rNext (rNext r i) j) := by
  simp only [bandCost,qNext,lNext,rNext,widerX_eq,minX_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,toDiv]
  omega

theorem FitSpan.pair (h : FitSpan x q l r) (hk : 1 ≤ k) {u v : Site}
    (hu : k ≤ high x u) (hv : k ≤ high x v) :
    FitSpan x (qNext q l r k) (lNext (lNext l u.val) v.val) (rNext (rNext r u.val) v.val) := by
  have ht := (h.next hk hu).next hk hv
  have he : qNext (qNext q l r k) (lNext l u.val) (rNext r u.val) k = qNext q l r k := by
    simp only [qNext,minX_eq,lNext,rNext,widerX_eq,Nat.add_eq]
    omega
  rwa [he] at ht

theorem Profile.paid (p : Profile (high x) s z) (h : FitSpan x q l r)
    (he : 7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663) :
    Valid (high x) (s.less (bandCost q l r)) ∧ bandCost q l r ≤ s.b := by
  have hp := h.charge he p.initial
  have hn := p.mass
  have hle : (∑ u ∈ (cells s.p)ᶜ, high x u) + (∑ u, level z u) ≤ ∑ u, high x u := by
    have hz : ∑ u, level z u = ∑ u ∈ cells s.p, level z u := by
      exact (sum_subset (subset_univ _) (fun u _ hu => p.outside u hu)).symm
    rw [hz,add_comm]
    exact (Nat.add_le_add_right (sum_le_sum fun u _ => p.le u) _).trans_eq
      (sum_add_sum_compl _ _)
  have v := p.valid
  exact ⟨⟨v.fp,v.fr,v.fu,v.rev,v.size,v.cost,v.missing,v.cov,by
    change (∑ u ∈ (cells s.p)ᶜ, high x u) ≤ s.b - bandCost q l r
    omega⟩, by omega⟩

end
end StickSearch

-- OctConv
namespace StickSearch.Octet

-- The carry boundary is the 1152nd bit of the ordinary product.

/-- Fold the 288-byte product into the cyclic convolution on 144 slots.
    Test the lower seven bits separately to avoid carrying into the next
    byte when adding 127 to each lane of a count vector. -/
def mix (v w : Nat) : Nat :=
  let z := Nat.mul v w
  let a := Nat.add (Nat.land z (2^1152-1)) (Nat.shiftRight z 1152)
  Nat.lor (ge (Nat.land a (Nat.mul unit 127)) 1)
    (Nat.land (Nat.shiftRight a 7) unit)

theorem mix_valid (v w : Nat) : Valid (mix v w) 1 :=
  (ge_valid _ _).lor (unit_valid.land_left _)

private theorem high_value (a i : Nat) : lane (a >>> 7) i % 2 = lane a i / 128 := by
  rw [lane_mod, lane_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8),
    ← Nat.shiftRight_add, Nat.add_comm 7, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (a >>> (i*8)) 7]
  exact (Nat.mod_mul_right_div_self _ 128 2).symm

private theorem nonzero_flag {a i : Nat} (hi : i < 144) (ha : 1 ≤ lane a i) :
    lane (ge (a &&& (unit * 127)) 1 ||| ((a >>> 7) &&& unit)) i = 1 := by
  have hl : Valid (a &&& (unit * 127)) 127 :=
    (unit_valid.mul 127 (by decide)).land_left _
  rw [lane_lor, lane_ge hl (by decide) hi, lane_land (a >>> 7) unit, lane_unit hi,
    Nat.and_one_is_mod, high_value, lane_land, lane_mul unit_valid _ (by decide) hi, lane_unit hi]
  have hmax := lane_le a i
  change ((if 1 ≤ lane a i &&& (2^7 - 1) then 1 else 0) ||| (lane a i / 128)) = 1
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : lane a i < 128
  · rw [Nat.mod_eq_of_lt h, if_pos ha, Nat.div_eq_of_lt h]
    decide
  · rw [show lane a i / 128 = 1 by omega]
    split <;> decide

-- The ordinary shifted word splits at the 144-byte boundary into two
-- pieces with disjoint lane supports. Their sum is a cyclic shift.
private theorem parts {v n : Nat} (hv : Valid v 1) (hn : n < 144) :
    ∃ l h : Nat, v * 2^(n*8) = l + 2^1152 * h ∧ l+h = rotate v (144-n) := by
  let q := (144-n)*8
  let r := v % 2^q
  let h := v >>> q
  have he : n*8 + q = 1152 := by unfold q; omega
  have hh : h < 2^(n*8) := by
    rw [show h = v / 2^q by exact Nat.shiftRight_eq_div_pow _ _,
      Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← pow_add, he]
    exact hv.1
  refine ⟨r <<< (n*8),h,?_,?_⟩
  · have hv' : r + 2^q*h = v := by
      unfold r h
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_add_div]
    have pow : (2:Nat)^1152 = 2^(n*8) * 2^q := by rw [← pow_add,he]
    rw [Nat.shiftLeft_eq, ← hv', pow]
    ring
  · rw [Nat.shiftLeft_add_eq_or_of_lt hh]
    change r <<< (n*8) ||| h =
      (h ||| v <<< ((144-(144-n))*8)) &&& (2^1152-1)
    rw [show 144-(144-n) = n by omega, Nat.or_comm h]
    apply Nat.eq_of_testBit_eq
    intro j
    unfold r h
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    by_cases hj : j < 1152
    · rw [decide_eq_true hj,Bool.and_true,decide_eq_true (show j-n*8 < q by omega),
        Bool.true_and]
    · rw [decide_eq_false hj,Bool.and_false,decide_eq_false (show ¬ j-n*8 < q by omega),
        Bool.false_and,Bool.and_false,hv.high (by omega),Bool.false_or]

private theorem digit {v w n : Nat} (hv : Valid v 1) (hw : Valid w 1) (hn : n < 144) :
    ∃ l h : Nat, v * 2^(n*8) * lane w n = l + 2^1152 * h ∧ Valid (l+h) 1 ∧
      ∀ i < 144, lane v i = 1 → lane w n = 1 → lane (l+h) ((i+n)%144) = 1 := by
  have hw' := hw.2 n hn
  by_cases hw0 : lane w n = 0
  · refine ⟨0,0,by rw [hw0,mul_zero,mul_zero,add_zero],zero_valid.mono (by decide),?_⟩
    intro _ _ _ h
    omega
  have hw1 : lane w n = 1 := by omega
  obtain ⟨l,h,split,rot⟩ := parts hv hn
  refine ⟨l,h,by rwa [hw1,mul_one],?_,?_⟩
  · rw [rot]
    exact hv.rotate (by omega)
  · intro i hi ha _
    rw [rot,lane_rotate hv (by omega) (by omega),
      show ((i+n)%144+(144-n))%144 = i by omega,ha]

private theorem digit_split (w n : Nat) :
    w >>> (n*8) = lane w n + 256*(w >>> ((n+1)*8)) := by
  rw [lane_mod,Nat.add_mul,one_mul,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (w >>> (n*8)) 8]
  exact (Nat.mod_add_div _ (2^8)).symm

-- After n input bytes the sum of the low and high words is valid with
-- bound n. In particular, neither the low word nor its lanes overflow.
private theorem accum {v w : Nat} (hv : Valid v 1) (hw : Valid w 1) (n : Nat) (hn : n ≤ 144) :
    ∃ l h : Nat, v*w = l + 2^1152*h + v*2^(n*8)*(w >>> (n*8)) ∧ Valid (l+h) n ∧
      ∀ i j : Nat, i < 144 → j < n → lane v i = 1 → lane w j = 1 →
        1 ≤ lane (l+h) ((i+j)%144) := by
  induction n with
  | zero =>
    exact ⟨0,0,by rw [Nat.zero_mul,pow_zero,mul_one,Nat.shiftRight_zero,mul_zero,add_zero,zero_add],zero_valid,by simp⟩
  | succ n ih =>
    obtain ⟨l,h,eq,valid,old⟩ := ih (by omega)
    obtain ⟨a,b,term,hnew,new⟩ := digit hv hw hn
    have eq' : (l+a)+(h+b) = (l+h)+(a+b) := by omega
    refine ⟨l+a,h+b,?_,?_,?_⟩
    · have scale : (2:Nat)^((n+1)*8) = 2^(n*8)*256 := by
        rw [Nat.add_mul,one_mul,pow_add,show (2:Nat)^8 = 256 by decide]
      rw [digit_split w n, mul_add, term] at eq
      rw [scale,eq]
      ring
    · rw [eq']
      exact valid.add hnew (by omega)
    · intro i j hi hj ha hb
      rw [eq',lane_add valid hnew (by omega) (by omega)]
      by_cases e : j = n
      · subst j
        exact Nat.le_add_left_of_le (new i hi ha hb).ge
      · exact Nat.le_add_right_of_le (old i j hi (by omega) ha hb)

theorem lane_mix {v w i j : Nat} (hv : Valid v 1) (hw : Valid w 1)
    (hi : i < 144) (hj : j < 144) (ha : lane v i = 1) (hb : lane w j = 1) :
    lane (mix v w) ((i+j)%144) = 1 := by
  obtain ⟨l,h,prod,valid,pos⟩ := accum hv hw 144 le_rfl
  have wzero : w >>> (144*8) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    change w / 2^1152 = 0
    exact Nat.div_eq_of_lt (a:=w) (b:=2^1152) hw.1
  rw [wzero,mul_zero,add_zero] at prod
  have hl : l < 2^1152 := (Nat.le_add_right _ _).trans_lt valid.1
  have fold : ((v*w) &&& (2^1152-1)) + ((v*w) >>> 1152) = l+h := by
    rw [prod,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hl,zero_add]
  apply nonzero_flag (by omega)
  change 1 ≤ lane (((v*w) &&& (2^1152-1)) + ((v*w) >>> 1152)) _
  rw [fold]
  exact pos i j hi hj ha hb

end StickSearch.Octet

-- ConvCount
namespace StickSearch
noncomputable section
open Finset

namespace ConvAux

-- On the chosen sites B there is no remaining label. With one extra
-- site there is at most one. In the two-site case first put k back:
-- the narrow-band bound on three sites then leaves only one other label.
private theorem small {B U : Finset Site} {D : Finset ℕ} {r d k t : ℕ}
    (hr : r = 1 ∨ r = 2) (ht : t = 0 ∨ t = 1) (hb : B ⊆ U) (hu : U.card ≤ r + t)
    (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k ≤ 45)
    (hpair : r = 2 → ∃ z ∈ B, z + (k : Site) ∈ B)
    (huse : r = 1 ∨ k < 2*d) (hD : D ⊆ Icc d k) (hmiss : k ∉ D)
    (hc : ∀ j ∈ D, ∃ z ∈ U, z + (j : Site) ∈ U) : D.card ≤ t := by
  have lim (m : ℕ) (hm : m ≤ r+t) : edgeCap k d m ≤ r-1+t := by
    have hm3 : m ≤ 3 := by omega
    unfold edgeCap
    split <;> interval_cases m <;> omega
  have hlim := lim _ hu
  rcases hr with h1 | h2
  · have := internalEdgeCap U D hd hk hD hc
    omega
  · have h : (insert k D).card ≤ edgeCap k d U.card := by
      apply internalEdgeCap U _ hd hk (insert_subset (mem_Icc.mpr ⟨hdk,le_rfl⟩) hD)
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · obtain ⟨z,hz,hw⟩ := hpair h2
        exact ⟨z,hb hz,hb hw⟩
      · exact hc j hj
    rw [card_insert_of_notMem hmiss] at h
    omega

theorem replace {A B : Finset Site} {D : Finset ℕ} {r d k b : ℕ}
    (hr : r = 1 ∨ r = 2) (hb : B.card = r) (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k ≤ 45)
    (hpair : r = 2 → ∃ z ∈ B, z + (k : Site) ∈ B)
    (huse : r = 1 ∨ k < 2*d) (hD : D ⊆ Icc d k) (hkD : k ∉ D)
    (hmax : ∀ z, (spokes A z D).card ≤ b)
    (hmiss : ∀ z, (spokes A z D).card = b → ∀ j ∈ D, ¬ touches B z j)
    (hm : ∀ j ∈ D, ∀ z ∈ A, z + (j : Site) ∉ A) :
    (∀ j ∈ D \ bothSpokes A B D, ∀ z ∈ A ∪ B, z + (j : Site) ∉ A ∪ B) ∧
    (∀ z, (spokes (A ∪ B) z (D \ bothSpokes A B D)).card ≤ b) := by
  constructor
  · intro j hj z hz hw
    obtain ⟨hjD,hjS⟩ := mem_sdiff.mp hj
    rcases mem_union.mp hz with ha | hbz <;> rcases mem_union.mp hw with ha' | hb'
    · exact hm j hjD z ha ha'
    · exact hjS (mem_filter.mpr ⟨hjD,_,hb',Or.inr (by simpa only [add_sub_cancel_right] using ha)⟩)
    · exact hjS (mem_filter.mpr ⟨hjD,z,hbz,Or.inl ha'⟩)
    · have hh : ({j} : Finset ℕ).card ≤ 0 := by
        apply small hr (Or.inl rfl) (Subset.refl B) (by omega) hd hdk hk hpair huse
          (singleton_subset_iff.mpr (hD hjD))
        · exact fun he => hkD (singleton_subset_iff.mpr hjD he)
        · intro i hi
          rw [mem_singleton.mp hi]
          exact ⟨z,hbz,hb'⟩
      simp at hh
  · intro z
    have splitSpokes {j : ℕ} (hj : j ∈ spokes (A ∪ B) z (D \ bothSpokes A B D)) :
        j ∈ spokes A z D ∨ j ∈ spokes B z D := by
      obtain ⟨hj',h⟩ := mem_filter.mp hj
      have hjD := (mem_sdiff.mp hj').1
      rcases h with hp | hn
      · rcases mem_union.mp hp with ha | hb'
        · exact Or.inl (mem_filter.mpr ⟨hjD,Or.inl ha⟩)
        · exact Or.inr (mem_filter.mpr ⟨hjD,Or.inl hb'⟩)
      · rcases mem_union.mp hn with ha | hb'
        · exact Or.inl (mem_filter.mpr ⟨hjD,Or.inr ha⟩)
        · exact Or.inr (mem_filter.mpr ⟨hjD,Or.inr hb'⟩)
    rcases (hmax z).eq_or_lt with he | hl
    · rw [← he]
      apply card_le_card
      intro j hj
      apply (splitSpokes hj).resolve_right
      intro h
      exact hmiss z he j (mem_filter.mp h).1 (mem_filter.mp h).2
    have hsp : (spokes B z D).card ≤ 1 := by
      have hu : (insert z B).card ≤ r+1 := by
        rw [← hb]
        exact card_insert_le _ _
      apply small hr (Or.inr rfl) (subset_insert z B) hu hd hdk hk hpair huse
        (fun _ hj => hD (mem_filter.mp hj).1) (fun hj => hkD (mem_filter.mp hj).1)
      intro j hj
      rcases (mem_filter.mp hj).2 with h | h
      · exact ⟨z,mem_insert_self _ _,mem_insert_of_mem h⟩
      · exact ⟨z - (j : Site),mem_insert_of_mem h,by simp⟩
    have sub : spokes (A ∪ B) z (D \ bothSpokes A B D) ⊆ spokes A z D ∪ spokes B z D :=
      fun _ hj => mem_union.mpr (splitSpokes hj)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

end ConvAux

theorem convCount {H : Site → ℕ} {s : Frame} {B : Finset Site} {r d b : ℕ}
    (v : Valid H s) (hn : s.u ≠ 0) (hr : r=1 ∨ r=2) (hb : B.card=r)
    (hsub : ∀ z ∈ B, z ∉ cells s.p ∧ s.k ≤ H z)
    (hpair : r=2 → ∃ z ∈ B, z + (s.k : Site) ∈ B)
    (hd : label (cut s.u) d)
    (hmax : ∀ z, (spokes (cells s.p) z (pending (cut s.u) d)).card ≤ b)
    (huse : r = 1 ∨ s.k < 2*d)
    (hmiss : ∀ z : Site, (spokes (cells s.p) z (pending (cut s.u) d)).card = b →
      ∀ j ∈ pending (cut s.u) d, ¬ touches B z j) :
    let D := pending (cut s.u) d
    let t := population H s d - r
    D.card ≤ (bothSpokes (cells s.p) B D).card + t * b + edgeCap s.k d t := by
  let A := cells s.p
  let X := Aᶜ.filter (fun z => d ≤ H z)
  let D := pending (cut s.u) d
  let S := bothSpokes A B D
  obtain ⟨ht,hle,hcut⟩ := labelTop v.fu hn
  have hdk : d ≤ s.k := hle d ((hcut d).mp hd).1
  have hB : B ⊆ X := by
    intro z hz
    obtain ⟨ha,hh⟩ := hsub z hz
    exact mem_filter.mpr ⟨mem_compl.mpr ha, hdk.trans hh⟩
  have hD : D ⊆ Icc d s.k := by
    intro j hj
    obtain ⟨hl,hdj⟩ := (memPending _ _ _).mp hj
    exact mem_Icc.mpr ⟨hdj,hle j ((hcut j).mp hl).1⟩
  have hkD : s.k ∉ D := fun hj => ((hcut s.k).mp ((memPending _ _ _).mp hj).1).2 rfl
  have old (j : ℕ) (hj : j ∈ D) : label s.u j :=
    ((hcut j).mp ((memPending _ _ _).mp hj).1).1
  have hm (j : ℕ) (hj : j ∈ D) (z : Site) (hz : z ∈ A) (hw : z + (j : Site) ∈ A) :
      False := v.missing j (old j hj) z ⟨hz,hw⟩
  obtain ⟨hnone,hbound⟩ := ConvAux.replace hr hb hd.1 hdk ht.2.1 hpair huse hD hkD hmax hmiss hm
  have dis : Disjoint (A ∪ B) (X \ B) := by
    refine disjoint_left.mpr ?_
    intro z hab hxb
    obtain ⟨hx,hnb⟩ := mem_sdiff.mp hxb
    exact mem_compl.mp (mem_filter.mp hx).1 ((mem_union.mp hab).resolve_right hnb)
  have cov (j : ℕ) (hj : j ∈ D \ S) :
      ∃ z ∈ (A ∪ B) ∪ (X \ B), z + (j : Site) ∈ (A ∪ B) ∪ (X \ B) := by
    have hjD := (mem_sdiff.mp hj).1
    have hdj := (mem_Icc.mp (hD hjD)).1
    have inc (z : Site) (hz : j ≤ H z) : z ∈ (A ∪ B) ∪ (X \ B) := by
      by_cases ha : z ∈ A
      · exact mem_union_left _ (mem_union_left _ ha)
      by_cases hb' : z ∈ B
      · exact mem_union_left _ (mem_union_right _ hb')
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_compl.mpr ha, hdj.trans hz⟩,hb'⟩)
    obtain ⟨z,hz,hw⟩ := v.cov j (old j hjD)
    exact ⟨z,inc _ hz,inc _ hw⟩
  have sub : D \ S ⊆ Icc d s.k := fun _ hj => hD (mem_sdiff.mp hj).1
  have cap := starCount (k := s.k) (B := ∅) (t := 0) hd.1 ht.2.1 sub dis
    (empty_subset _) cov hnone hbound (Or.inl rfl)
  have none : bothSpokes (A ∪ B) ∅ (D \ S) = ∅ := by simp [bothSpokes]
  simp only [none, card_empty, zero_add, Nat.sub_zero, Nat.add_zero,
    card_sdiff_of_subset hB, hb] at cap
  change D.card ≤ S.card + (X.card-r)*b + edgeCap s.k d (X.card-r)
  have hS : S ⊆ D := filter_subset _ _
  rw [card_sdiff_of_subset hS] at cap
  omega

end
end StickSearch

-- Orbit
namespace StickSearch
noncomputable section
open Finset

def Orbit (D : Finset ℕ) (w : ℕ) : Prop :=
  Octet.Valid w 1 ∧ ∀ j ∈ D, ∀ z a : Site, (a = z+j ∨ a = z-j) →
    Octet.lane w (a-z).val = 1

def orbitAdd (w d : Nat) := Nat.lor w (mark (spread 1) d)

theorem orbitZero : Orbit ∅ 0 :=
  ⟨Octet.zero_valid.mono (by decide),by simp⟩

theorem satOne {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a = 1 ∨ b = 1) :
    a ||| b = 1 := by
  interval_cases a <;> interval_cases b <;> first | rfl | omega

theorem Orbit.add {D : Finset ℕ} {w d : ℕ} (hw : Orbit D w) (hd : d ≤ 45) :
    Orbit (insert d D) (orbitAdd w d) := by
  have hv := mark_valid 1 hd
  refine ⟨hw.1.lor hv,?_⟩
  intro j hj z a h
  rw [orbitAdd, Nat.lor_eq, Octet.lane_lor]
  apply satOne (hw.1.2 _ (val144 _)) (hv.2 _ (val144 _))
  rcases mem_insert.mp hj with rfl|hj
  · right
    have hp : Fits 144 1 := by
      intro i hi
      have eq : i = 0 := by
        rw [show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at hi
        exact hi.symm
      omega
    have h0 : (0 : Site) ∈ cells 1 := by rw [inCells,ZMod.val_zero]; decide
    rw [mark_lane hp hd, if_pos]
    rcases h with rfl|rfl
    · right
      convert h0 using 1
      ring
    · left
      convert h0 using 1
      ring
  · exact .inl (hw.2 _ hj z a h)

private theorem jointOne {w hop : ℕ} {x a : Site} (hv : Octet.Valid w 1)
    (hh : hop ≤ 45) (ha : a ∈ ({x,x+hop} : Finset Site))
    (h : Octet.lane w a.val = 1) : Octet.lane (joinMark w hop) x.val = 1 := by
  by_cases hz : hop = 0
  · subst hop
    simp at ha
    subst a
    exact h
  rw [joinMark,show Nat.beq hop 0 = false by rw [← Bool.not_eq_true,Nat.beq_eq]; exact hz]
  change Octet.lane (w ||| Octet.rotate w hop) x.val = 1
  rw [Octet.lane_lor]
  have hd : hop ≤ 144 := by omega
  apply satOne (hv.2 _ (val144 _)) ((hv.rotate hd).2 _ (val144 _))
  rcases mem_insert.mp ha with rfl|ha
  · exact .inl h
  · rw [mem_singleton] at ha
    right
    rw [Octet.lane_rotate hv hd (val144 x)]
    rw [ha,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : hop < 144)] at h
    exact h

theorem Orbit.miss {D : Finset ℕ} {w hop v b : ℕ} {x : Site} (hw : Orbit D w)
    (hv : Octet.Valid v 127) (hb : b ≤ 128) (hh : hop ≤ 45)
    (hu : Octet.lane (joinMark (Octet.mix (Octet.ge v b) w) hop) x.val ≠ 1)
    (z : Site) (hz : Octet.lane v z.val = b) (j : ℕ) (hj : j ∈ D) :
    ¬ touches {x,x+hop} z j := by
  intro h
  obtain ⟨a,ha,hw'⟩ : ∃ a ∈ ({x,x+hop} : Finset Site), a = z+j ∨ a = z-j := by
    rcases h with h|h
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr rfl⟩
  have hm : Octet.lane (Octet.ge v b) z.val = 1 := by
    rw [Octet.lane_ge hv hb (val144 z),hz,if_pos le_rfl]
  have H := Octet.lane_mix (Octet.ge_valid _ _) hw.1 (val144 z) (val144 (a-z))
    hm (hw.2 _ hj z a hw')
  rw [← ZMod.val_add,show z+(a-z)=a by ring] at H
  exact hu (jointOne (Octet.mix_valid _ _) hh ha H)

end
end StickSearch

-- ConvExtra
namespace StickSearch
noncomputable section
open Finset

def nearMiss (k d m r hop i b v g w : Nat) : Nat :=
  let t := Nat.sub m r
  let need := Nat.sub i (Nat.add (Nat.sub r 1) (Nat.add (Nat.mul t b) (edgeNum k d t)))
  Bool.rec 0
    (Nat.xor Octet.unit
      (Nat.lor (Octet.ge g need) (joinMark (Octet.mix (Octet.ge v b) w) hop)))
    (Bool.and (Nat.ble 1 need) (Bool.and (Nat.ble (Nat.add r 1) m)
      (Bool.or (Nat.beq r 1) (Nat.ble (Nat.add k 1) (Nat.mul 2 d)))))

theorem nearMissBound {H : Site → ℕ} {s : Frame} {x : Site}
    {r hop d m i b v g w : Nat} {D : Finset Nat}
    (pick : AnchorPick H s x r hop)
    (hd : label (cut s.u) d) (hp : pending (cut s.u) d = D)
    (hc : D.card ≤ 45) (hi : i = D.card + (r-1))
    (hw : Orbit D w) (hv : Octet.Valid v D.card) (hg : Octet.Valid g D.card)
    (hb : b ≤ D.card) (hmx : ∀ y : Site, Octet.lane v y.val ≤ b)
    (hvz : ∀ y : Site, Octet.lane v y.val = (spokes (cells s.p) y D).card)
    (hgx : Octet.lane g x.val = (bothSpokes (cells s.p) {x,x+hop} D).card)
    (hm : m ≤ population H s d) :
    let badd := nearMiss s.k d m r hop i b v g w
    Octet.Valid badd 1 ∧ m + Octet.lane badd x.val ≤ population H s d := by
  let t := m-r
  let need := i - ((r-1) + (t*b + edgeCap s.k d t))
  let extra := joinMark (Octet.mix (Octet.ge v b) w) hop
  have hv' : Octet.Valid v 127 := hv.mono (by omega)
  have hb' : b ≤ 128 := by omega
  have hex : Octet.Valid extra 1 := joinMark_valid (Octet.mix_valid _ _) pick.hh
  have hs : nearMiss s.k d m r hop i b v g w =
      Bool.rec (motive := fun _ => Nat) 0 (Octet.unit ^^^ (Octet.ge g need ||| extra))
      (Bool.and (Nat.ble 1 need) (Bool.and (Nat.ble (r+1) m)
        (Bool.or (Nat.beq r 1) (Nat.ble (s.k+1) (2*d))))) := by
    simp only [nearMiss,edgeNum_spec,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,t,need,extra,
      Nat.xor_eq,Nat.lor_eq]
  dsimp only
  rw [hs]
  cases hz : (Bool.and (Nat.ble 1 need) (Bool.and (Nat.ble (r+1) m)
      (Bool.or (Nat.beq r 1) (Nat.ble (s.k+1) (2*d))))) with
  | false =>
    refine ⟨Octet.zero_valid.mono (by decide),?_⟩
    simpa using hm
  | true =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at hz
    have he := Octet.unit_valid.xor ((Octet.ge_valid g need).lor hex)
    refine ⟨he,?_⟩
    change m + Octet.lane (Octet.unit ^^^ (Octet.ge g need ||| extra)) x.val ≤ _
    rcases hm.eq_or_lt with heq|hlt
    · have hr : r=1 ∨ s.k < 2*d := by omega
      have ht : need ≤ 128 := by have := pick.hr; unfold need; omega
      have guard : need ≤ Octet.lane g x.val ∨ Octet.lane extra x.val = 1 := by
        by_cases eh : Octet.lane extra x.val = 1
        · exact .inr eh
        left
        have maxb (y : Site) : (spokes (cells s.p) y (pending (cut s.u) d)).card ≤ b := by
          rw [hp,← hvz y]
          exact hmx y
        have miss (z : Site) (he' : (spokes (cells s.p) z (pending (cut s.u) d)).card = b) :
            ∀ j ∈ pending (cut s.u) d, ¬ touches {x,x+hop} z j := by
          rw [hp,← hvz] at he'
          rw [hp]
          exact hw.miss hv' hb' pick.hh eh z he'
        have c := convCount pick.valid pick.hn pick.hr pick.hb pick.hsub pick.hpair hd maxb hr miss
        dsimp only at c
        rw [hp, ← heq, ← hgx] at c
        unfold need t
        omega
      rw [Octet.lane_xor,Octet.lane_unit (val144 x),Octet.lane_lor]
      have hh : Octet.lane (Octet.ge g need) x.val ||| Octet.lane extra x.val = 1 := by
        apply satOne ((Octet.ge_valid _ _).2 _ (val144 _)) (hex.2 _ (val144 _))
        exact guard.imp_left fun h => by
          rw [Octet.lane_ge (hg.mono (by omega)) ht (val144 _),if_pos h]
      rw [hh,Nat.xor_self,Nat.add_zero]
      exact heq.le
    · exact (Nat.add_le_add_left (he.2 _ (val144 _)) m).trans hlt

end
end StickSearch

-- ConvAdvance
namespace StickSearch
noncomputable section
open Finset
variable {H : Site → ℕ} {s : Frame} {x : Site} {r hop : ℕ} {D : Finset ℕ}
    {u e i v b g m f a bal : ℕ}

private theorem vanishRight {m x y : Nat} (h : m + x ≤ y) (hg : m = y) : x = 0 := by omega

theorem ScanInv.stepConvolution {o : Nat} (ho : Orbit D o) (pick : AnchorPick H s x r hop)
    (h : ScanInv H s x r hop D u e i v b g m f a bal) (hn : u ≠ 0) :
    let d := top u
    let e' := Nat.add e (Nat.shiftRight (data u) 6)
    let i' := Nat.add i 1
    let w := mark (spread s.p) d
    let v' := Nat.add v w
    let g' := Nat.add g (joinMark w hop)
    let b' := maxInc v' b
    let ok := stepSame s.n s.k d m e' i' b'
    let m' := nextM m ok
    let o' := orbitAdd o d
    let f' := Nat.lor (nextF s.k d m' r i' b' g' f ok)
      (nearMiss s.k d m' r hop i' b' v' g' o')
    let a' := Nat.add a (Nat.mul f' (Nat.sub d (top (cut u))))
    let bal' : Nat := Bool.rec (Nat.sub bal d) bal ok
    (ok || Nat.ble d bal) = true ∧
      Orbit (insert d D) o' ∧ ScanInv H s x r hop (insert d D) (cut u) e' i' v' b' g' m' f' a' bal' := by
  intro d e' i' w v' g' b' ok m' o' f' a' bal'
  obtain ⟨hd,hnD,hc,hp,hs⟩ := h.pos.step hn
  have hsc := card_insert_of_notMem hnD
  have hcs : (insert d D).card ≤ 45 := by rw [hsc]; omega
  have he : e' = s.e + weight s.k + ∑ j ∈ insert d D, weight j := by
    unfold e' d
    rw [Nat.add_eq,dataCharge h.pos.fit hn,sum_insert hnD,h.energy]
    omega
  have hi : i' = (insert d D).card + (r-1) := by
    unfold i' d
    rw [hsc, Nat.add_eq, h.count]
    omega
  obtain ⟨hv,hvl,hg,hgl⟩ :=
    addMarks pick.valid.fp pick.hh hc hd.2.1 hnD h.cv h.cl h.cg h.gl
  obtain ⟨hbest,hmax⟩ := h.maxNext hd.2.1 hc
  have hmax' : ∀ z, (spokes (cells s.p) z (insert d D)).card ≤ b' := by
    intro z
    rw [← hvl z]
    exact hmax z
  have ho' : Orbit (insert d D) o' := ho.add hd.2.1
  obtain ⟨hf0,hpop0⟩ := h.forecast pick hd hcs hp he hi hg hgl hmax'
  have hm' : m' ≤ population H s d :=
    (Nat.le_add_right _ _).trans hpop0
  obtain ⟨hf1,hpop1⟩ := nearMissBound pick hd hp hcs hi ho' hv hg (by rw [hsc];exact hbest) hmax hvl hgl hm'
  have hf : Octet.Valid f' 1 := hf0.lor hf1
  have hpop : m' + Octet.lane f' x.val ≤ population H s d := by
    rcases hm'.eq_or_lt with heq|hlt
    · have z0 := vanishRight hpop0 heq
      have z1 := vanishRight hpop1 heq
      unfold f'
      rw [Nat.lor_eq,Octet.lane_lor,z0,z1,Nat.or_zero,Nat.add_zero]
      exact hm'
    · exact (Nat.add_le_add_left (hf.2 _ (val144 _)) _).trans hlt
  have hle : top (cut u) ≤ d := (topCutLT h.pos.fit hn).le
  obtain ⟨hk,hcost⟩ := chargeAdvance hle ok hpop h.book
  have hm : r ≤ m' := by
    have := h.mr
    unfold m' nextM
    cases ok <;> simp <;> omega
  have hb : 45-d + 1*(d-top (cut u)) ≤ 45-top (cut u) := by
    have hdd : d ≤ 45 := hd.2.1
    rw [one_mul]
    omega
  have hb' := hb.trans (show 45-top (cut u) ≤ 255 by omega)
  refine ⟨hk,ho',hs,he,hi,hv,hvl,hg,hgl,?_,hmax,hm,hf,
    hpop.trans (population_anti H s hle),?_,?_⟩
  · rw [hsc]
    exact hbest
  · exact (h.fees.mul_add hf (d-top (cut u)) hb').mono hb
  · change Octet.lane (a + f'*(d-top (cut u))) x.val + _ ≤ _
    rw [Octet.lane_mul_add h.fees hf _ hb' (val144 x)]
    exact hcost

end
end StickSearch

-- Reserve
namespace StickSearch
open Finset

-- Low twelve bits hold the sum. The remaining base-64 digits, least
-- significant first, are the strictly decreasing forced heights.
def owed (v : Nat) : Nat := Nat.land v 4095
def peekFee (v : Nat) : Nat := Nat.land (Nat.shiftRight v 12) 63
def popFee (v : Nat) : Nat :=
  Nat.add (Nat.sub (owed v) (peekFee v)) (Nat.shiftLeft (Nat.shiftRight v 18) 12)
def pushFee (d v : Nat) : Nat :=
  Nat.add (Nat.add d (owed v))
    (Nat.shiftLeft (Nat.add d (Nat.shiftLeft (Nat.shiftRight v 12) 6)) 12)

def fastBill (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ more u e t => Bool.rec
      (let a := data u
       let s := Nat.add e (Nat.shiftRight a 6)
       Bool.rec
         (pushFee (Nat.land a 63) (more (cut u) s (Nat.add t 1)))
         (more (cut u) s t)
         (Nat.ble s (Nat.mul 1947 (Nat.mul t t))))
      0 (Nat.beq u 0)) fuel

@[simp] theorem owed_zero : owed 0 = 0 := by decide +kernel
@[simp] theorem peekFee_zero : peekFee 0 = 0 := by decide +kernel
@[simp] theorem popFee_zero : popFee 0 = 0 := by decide +kernel

private theorem owed_mod (v : ℕ) : owed v = v % 4096 :=
  Nat.and_two_pow_sub_one_eq_mod _ 12

private theorem peek_mod (v : ℕ) : peekFee v = v / 4096 % 64 := by
  change ((v >>> 12) &&& (2^6-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

private theorem push_eq (d v : ℕ) :
    pushFee d v = d + owed v + (d + (v/4096)*64)*4096 := by
  change d + owed v + ((d + ((v >>> 12) <<< 6)) <<< 12) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]

private theorem queue {d v : ℕ} (hd : d ≤ 45) (hb : d + owed v < 4096) :
    owed (pushFee d v) = d + owed v ∧ peekFee (pushFee d v) = d ∧
    popFee (pushFee d v) = v := by
  have val : owed (pushFee d v) = d + owed v := by
    rw [owed_mod,push_eq]
    omega
  have head : peekFee (pushFee d v) = d := by
    rw [peek_mod,push_eq,Nat.mul_comm _ 4096,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hb,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨val,head,?_⟩
  change (owed (pushFee d v) - peekFee (pushFee d v)) +
    (((pushFee d v) >>> 18) <<< 12) = v
  rw [val,head,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,push_eq,owed_mod]
  change d + v%4096 - d + (d + v%4096 + (d + v/4096*64)*4096)/262144 * 4096 = v
  rw [owed_mod] at hb
  omega

private theorem fast_next (l u e t : ℕ) (hne : u ≠ 0) (hu : Fits 45 u) :
    fastBill (l+1) u e t =
      if e + weight (top u) ≤ limE t then fastBill l (cut u) (e + weight (top u)) t
      else pushFee (top u) (fastBill l (cut u) (e + weight (top u)) (t+1)) := by
  have hb : Nat.beq u 0 = false := Bool.eq_false_iff.mpr (by simp [hne])
  change Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ)
    (pushFee (top u) (fastBill l (cut u) (Nat.add e (Nat.shiftRight (data u) 6)) (t+1)))
    (fastBill l (cut u) (Nat.add e (Nat.shiftRight (data u) 6)) t)
    (Nat.ble (Nat.add e (Nat.shiftRight (data u) 6)) (limE t))) 0 (Nat.beq u 0) = _
  rw [hb, dataCharge hu hne, Nat.add_eq]
  by_cases h : e + weight (top u) ≤ limE t
  · rw [if_pos h,Nat.ble_eq_true_of_le h]
  · have he : Nat.ble (e+weight (top u)) (limE t) = false :=
      Bool.eq_false_iff.mpr (by simpa using h)
    rw [if_neg h, he]

-- The sum never exceeds 45 * top u, even if fuel exceeds 45.
private theorem fast_spec (fuel : ℕ) {u : ℕ} (hu : Fits 45 u) (e t : ℕ) :
    owed (fastBill fuel u e t) = bill fuel u e t ∧
    owed (fastBill fuel u e t) ≤ 45 * top u ∧ peekFee (fastBill fuel u e t) ≤ top u := by
  induction fuel generalizing u e t with
  | zero =>
    change owed 0 = 0 ∧ owed 0 ≤ 45 * top u ∧ peekFee 0 ≤ top u
    simp
  | succ l ih =>
    by_cases hn : u = 0
    · subst u
      change owed 0 = 0 ∧ owed 0 ≤ 45 * top 0 ∧ peekFee 0 ≤ top 0
      simp
    rw [fast_next l u e t hn hu,billNext l u e t hn hu]
    have lt := topCutLT hu hn
    have ub := (labelTop hu hn).1.2.1
    split
    · obtain ⟨eq,hs,hp⟩ := ih hu.cut (e+weight (top u)) t
      exact ⟨eq,by omega,by omega⟩
    · obtain ⟨eq,hs,_⟩ := ih hu.cut (e+weight (top u)) (t+1)
      obtain ⟨hh,hp,_⟩ := queue (v := fastBill l (cut u) (e+weight (top u)) (t+1))
        ub (by omega)
      rw [hh,hp]
      exact ⟨by rw [eq],by omega,le_rfl⟩

theorem fastBill_eq (fuel : ℕ) {u : ℕ} (hu : Fits 45 u) (e t : ℕ) :
    owed (fastBill fuel u e t) = bill fuel u e t :=
  (fast_spec fuel hu e t).1

theorem fastBill_top (fuel : ℕ) {u : ℕ} (hu : Fits 45 u) (e t : ℕ) :
    peekFee (fastBill fuel u e t) ≤ top u :=
  (fast_spec fuel hu e t).2.2

/-- If d is the next forced height, at least m+1 unpaid sites reach d.
    The remaining queue makes the same assertion with m increased by one. -/
inductive Hold (H : Site → ℕ) (s : Frame) : ℕ → ℕ → Prop where
  | nil (m : ℕ) : Hold H s m 0
  | cons {m d v : ℕ} (hd : d ≤ 45) (hb : d + owed v < 4096) (hlt : peekFee v < d)
      (hm : m+1 ≤ population H s d) (rest : Hold H s (m+1) v) : Hold H s m (pushFee d v)

variable {H : Site → ℕ} {s : Frame} {m v t f : ℕ}

theorem Hold.pop (h : Hold H s m v) : Hold H s (m+1) (popFee v) := by
  cases h with
  | nil => rw [popFee_zero]; exact .nil _
  | cons hd hb _ _ rest => rw [(queue hd hb).2.2]; exact rest

theorem Hold.peek_pop (h : Hold H s m v) : peekFee (popFee v) ≤ peekFee v := by
  cases h with
  | nil => rw [popFee_zero]
  | cons hd hb hlt _ _ =>
    rw [(queue hd hb).2.2,(queue hd hb).2.1]
    exact hlt.le

theorem Hold.owed_pop (h : Hold H s m v) : peekFee v + owed (popFee v) = owed v := by
  cases h with
  | nil => simp
  | cons hd hb _ _ _ =>
    rw [(queue hd hb).2.2,(queue hd hb).2.1,(queue hd hb).1]

theorem Hold.due (h : Hold H s m v) (ht : peekFee v ≤ t) (hp : m+f ≤ population H s t) :
    owed v + m*t + f*(t-peekFee v) ≤ layerTotal H s t := by
  induction h generalizing t f with
  | nil m =>
    simpa only [owed_zero,peekFee_zero,Nat.zero_add,Nat.sub_zero,Nat.add_mul] using
      floorTotal hp
  | @cons m d v hd hb hlt hm _ ih =>
    rw [(queue hd hb).2.1] at ht
    rw [(queue hd hb).1,(queue hd hb).2.1]
    have base := ih (t := d) (f := 0) hlt.le (by simpa only [Nat.add_zero] using hm)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.add_mul,Nat.one_mul] at base
    have step := dropTotal ht hp
    rw [Nat.add_mul,Nat.mul_sub m] at step
    have mono := Nat.mul_le_mul_left m ht
    omega

-- The cursor has consumed a prefix D of labels. Its energy is precisely
-- the initial pair cost plus the weights of these already visited labels.
private theorem start_aux (hs : Valid H s) (fuel : ℕ) {u : ℕ} {D : Finset ℕ}
    (p : Cursor s.u u D) (m : ℕ) :
    Hold H s m (fastBill fuel u (s.e + ∑ j ∈ D, weight j) (s.n+m)) := by
  induction fuel generalizing u D m with
  | zero => exact .nil _
  | succ l ih =>
    by_cases hn : u = 0
    · subst u
      exact .nil _
    obtain ⟨hl,hnD,_,he,pc⟩ := p.step hn
    let total := s.e + ∑ j ∈ insert (top u) D, weight j
    have step : s.e + (∑ j ∈ D, weight j) + weight (top u) = total := by
      unfold total
      rw [sum_insert hnD]
      omega
    rw [fast_next _ _ _ _ hn p.fit,step]
    split
    · exact ih pc m
    · rename_i fail
      have pop : m+1 ≤ population H s (top u) := by
        have bound := population_energy hs (top u)
        rw [he] at bound
        by_contra h
        exact fail (bound.trans (limMono (by omega)))
      rw [Nat.add_assoc s.n m 1]
      have lim := (fast_spec l pc.fit total (s.n+(m+1))).2
      have lt := topCutLT p.fit hn
      have ub := hl.2.1
      exact .cons ub (by omega) (by omega) pop (ih pc (m+1))

theorem reserveStart (hs : Valid H s) (m : ℕ) :
    Hold H s m (fastBill 45 s.u s.e (s.n+m)) := by
  simpa only [Finset.sum_empty,Nat.add_zero] using start_aux hs 45 (cursor0 hs.fu) m

end StickSearch

-- Dry
namespace StickSearch
noncomputable section
open Finset

def charges (f a t v : Nat) := Nat.add a (Nat.mul f (Nat.sub t (peekFee v)))
def dry (cand v t f a bal : Nat) : Bool :=
  Bool.and (Nat.ble (peekFee v) t)
    (Bool.or (Nat.ble (Nat.add bal 1) (owed v))
      (Nat.beq (Nat.land cand (permit (charges f a t v) (Nat.sub bal (owed v)))) 0))

variable {H : Site → ℕ} {s : Frame} {x : Site} {r hop : ℕ} {D : Finset ℕ}
    {u e i v b g m f a bal o extra cand reserve : ℕ}

theorem ScanInv.still (h : ScanInv H s x r hop D u e i v b g m f a bal)
    (hr : Hold H s m reserve) (hc : Octet.lane cand x.val = 1) (extra : Nat) :
    dry cand reserve (top u) f a (bal+extra) = false := by
  by_cases ht : peekFee reserve ≤ top u
  · have he := hr.due ht h.height
    have hb := h.book
    have lo : Octet.lane a x.val + Octet.lane f x.val * (top u - peekFee reserve) +
        owed reserve ≤ bal + extra := by omega
    have htop : top u ≤ 45 := by
      by_cases hn : u = 0
      · rw [hn,topZero];omega
      · exact (labelTop h.pos.fit hn).1.2.1
    have fit : 45-top u + 1*(top u - peekFee reserve) ≤ 45 := by omega
    have fit' := fit.trans (by decide : 45 ≤ 255)
    have hval : Octet.Valid (charges f a (top u) reserve) 45 :=
      (h.fees.mul_add h.ff (top u - peekFee reserve) fit').mono fit
    have lane : Octet.lane (charges f a (top u) reserve) x.val ≤ bal+extra-owed reserve := by
      unfold charges
      rw [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Octet.lane_mul_add h.fees h.ff _ fit' (val144 x)]
      omega
    have hp := ((permit_spec _ hval).2 _ (val144 x)).mpr lane
    have ne : Nat.land cand (permit (charges f a (top u) reserve) (bal+extra-owed reserve)) ≠ 0 := by
      intro hzero
      have ha := congrArg (fun w => Octet.lane w x.val) hzero
      rw [Nat.land_eq,Octet.lane_land,hc,hp,Octet.lane_zero] at ha
      contradiction
    rw [dry, Nat.ble_eq.mpr ht,Bool.true_and, Nat.add_eq,Nat.sub_eq]
    simp only [← Bool.not_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
    omega
  · rw [dry, show Nat.ble (peekFee reserve) (top u) = false by
        rw [← Bool.not_eq_true,Nat.ble_eq];exact ht]
    rfl

def renew (reserve : Nat) (ok : Bool) : Nat := Bool.rec (popFee reserve) reserve ok

theorem Hold.next (h : Hold H s m reserve) (ok : Bool) :
    Hold H s (nextM m ok) (renew reserve ok) := by
  cases ok
  · exact h.pop
  · exact h

end
end StickSearch

-- ShareScan
namespace StickSearch
noncomputable section
open Finset

abbrev CRegs := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def cScan (n k r hop p cand : Nat) (fin : Nat → Nat → Bool) (fuel : Nat) : CRegs :=
  Nat.rec (motive := fun _ => CRegs)
    (fun _ _ _ _ _ _ _ _ a b _ _ => fin a b)
    (fun _ more u e i v b g m f a bal o reserve =>
     Bool.rec (Bool.rec
      (let dt := data u
       let d := Nat.land dt 63
       let e' := Nat.add e (Nat.shiftRight dt 6)
       let i' := Nat.add i 1
       let w := mark p d
       let v' := Nat.add v w
       let g' := Nat.add g (joinMark w hop)
       let b' := maxInc v' b
       let ok := stepSame n k d m e' i' b'
       Bool.rec true
        (let m' := nextM m ok
         let o' := orbitAdd o d
         let f' := Nat.lor (nextF k d m' r i' b' g' f ok)
           (nearMiss k d m' r hop i' b' v' g' o')
         let a' := Nat.add a (Nat.mul f' (Nat.sub d (top (cut u))))
         more (cut u) e' i' v' b' g' m' f' a' (Bool.rec (Nat.sub bal d) bal ok) o' (renew reserve ok))
        (Bool.or ok (Nat.ble d bal))) true (dry cand reserve (top u) f a bal))
      (fin a bal) (Nat.beq u 0)) fuel

def tape (u e n r : Nat) : Nat :=
  let a := fastBill 45 u e (Nat.add n 1)
  Bool.rec (popFee a) a (Nat.beq r 1)

def cFan (p u e n b r hop mask : Nat) (fin : Nat → Nat → Bool) : Bool :=
  cScan n (top u) r hop (spread p) (spread mask) fin 45 (cut u) (Nat.add e (Nat.shiftRight (data u) 6))
    (Nat.sub r 1) 0 0 0 r 0 0 (Nat.sub b (Nat.mul r (top u))) 0 (tape u e n r)

private theorem scanSucc (n k r hop p cand : Nat) (fin : Nat → Nat → Bool)
    (fuel u e i v b g m f a bal o reserve : Nat) :
    cScan n k r hop p cand fin (fuel+1) u e i v b g m f a bal o reserve =
     Bool.rec (Bool.rec
      (let d := top u
       let e' := Nat.add e (Nat.shiftRight (data u) 6)
       let i' := Nat.add i 1
       let w := mark p d
       let v' := Nat.add v w
       let g' := Nat.add g (joinMark w hop)
       let b' := maxInc v' b
       let ok := stepSame n k d m e' i' b'
       Bool.rec true
        (let m' := nextM m ok
         let o' := orbitAdd o d
         let f' := Nat.lor (nextF k d m' r i' b' g' f ok)
           (nearMiss k d m' r hop i' b' v' g' o')
         let a' := Nat.add a (Nat.mul f' (Nat.sub d (top (cut u))))
         cScan n k r hop p cand fin fuel (cut u) e' i' v' b' g' m' f' a'
           (Bool.rec (Nat.sub bal d) bal ok) o' (renew reserve ok))
        (Bool.or ok (Nat.ble d bal))) true (dry cand reserve (top u) f a bal))
      (fin a bal) (Nat.beq u 0) := rfl

private theorem reserveSub {d bal : ℕ} {ok : Bool} (extra : ℕ)
    (h : (ok || Nat.ble d bal) = true) :
    (ok || Nat.ble d (bal+extra)) = true ∧
    Bool.rec (motive := fun _ => Nat) (Nat.sub (bal+extra) d) (bal+extra) ok =
      Bool.rec (motive := fun _ => Nat) (Nat.sub bal d) bal ok + extra := by
  cases ok
  · simp only [Bool.false_or,Nat.ble_eq] at h ⊢
    change d ≤ bal+extra ∧ bal+extra-d = bal-d+extra
    omega
  · exact ⟨rfl,rfl⟩

def ValidStop (x : Site) (fin : Nat → Nat → Bool) (extra : ℕ) : Prop :=
  ∃ a t, Octet.Valid a 45 ∧ Octet.lane a x.val + extra ≤ t ∧ fin a t = true

variable {H : Site → ℕ} {s : Frame} {x : Site} {r hop : ℕ} {D : Finset ℕ}
    {u e i v b g m f a bal o extra reserve cand mask : ℕ} {fin : Nat → Nat → Bool}

theorem ScanInv.runC (pick : AnchorPick H s x r hop)
    (h : ScanInv H s x r hop D u e i v b g m f a bal) (ho : Orbit D o) (hr : Hold H s m reserve) (hc : Octet.lane cand x.val = 1) (fuel : ℕ)
    (he : cScan s.n s.k r hop (spread s.p) cand fin fuel u e i v b g m f a (bal+extra) o reserve = true) :
    ValidStop x fin extra := by
  induction fuel generalizing D u e i v b g m f a bal o reserve with
  | zero =>
    exact ⟨a,bal+extra,h.fees.mono (Nat.sub_le _ _),Nat.add_le_add_right h.atEnd _,he⟩
  | succ fuel ih =>
    rw [scanSucc] at he
    by_cases hz : u = 0
    · rw [show Nat.beq u 0 = true from Nat.beq_eq.mpr hz] at he
      exact ⟨a,bal+extra,h.fees.mono (Nat.sub_le _ _),Nat.add_le_add_right h.atEnd _,he⟩
    rw [show Nat.beq u 0 = false by rw [← Bool.not_eq_true,Nat.beq_eq];exact hz] at he
    obtain ⟨hk,ho',hs⟩ := h.stepConvolution ho pick hz
    obtain ⟨hk',heq⟩ := reserveSub extra hk
    dsimp only at he
    rw [h.still hr hc extra,hk',heq] at he
    exact ih hs ho' (hr.next _) he

theorem AnchorPick.hold (pick : AnchorPick H s x r hop) :
    Hold H s r (tape s.u s.e s.n r) ∧ peekFee (tape s.u s.e s.n r) ≤ s.k := by
  have h := reserveStart pick.valid 1
  have ht : peekFee (fastBill 45 s.u s.e (s.n+1)) ≤ s.k :=
    fastBill_top 45 pick.valid.fu _ _
  rcases pick.hr with (rfl|rfl)
  · exact ⟨h,ht⟩
  · exact ⟨h.pop,h.peek_pop.trans ht⟩

theorem AnchorPick.amount (pick : AnchorPick H s x r hop) :
    r * s.k + owed (tape s.u s.e s.n r) ≤ s.b := by
  have hp : r + 0 ≤ population H s s.k := pick.hb ▸ population_lower pick.hsub
  have ht := pick.hold.1.due pick.hold.2 hp
  have hb := layerTotal_le (d:=s.k) pick.valid (labelTop pick.valid.fu pick.hn).1.2.1
  omega

theorem AnchorPick.cFan {bank : ℕ} (pick : AnchorPick H s x r hop)
    (hm : Fits 144 mask) (hx : mask.testBit x.val = true)
    (hb : r * s.k ≤ s.b) (hbank : bank = s.b + extra)
    (hte : StickSearch.cFan s.p s.u s.e s.n bank r hop mask fin = true) :
    ValidStop x fin extra := by
  rw [StickSearch.cFan,hbank] at hte
  have h : Nat.sub (s.b+extra) (Nat.mul r (top s.u)) =
      Nat.sub s.b (Nat.mul r s.k) + extra := by
    change s.b + extra - r*s.k = s.b - r*s.k + extra
    omega
  rw [h] at hte
  have hc : Octet.lane (spread mask) x.val = 1 := by rw [spread_lane hm (val144 x),hx]; rfl
  exact pick.start.runC pick orbitZero pick.hold.1 hc 45 hte

end
end StickSearch

-- Frontier
namespace StickSearch
noncomputable section
open Finset

abbrev Scout := ℕ → Walk
abbrev GoalSet := ℕ → ℕ → Prop
def Found (P : GoalSet) (H : Site → ℕ) := ∃ (t : Frame) (z : ℕ), Profile H t z ∧ P z t.b
def Frame.zOne (s : Frame) (z i : ℕ) := putHeight z i s.k
def Frame.zTwo (s : Frame) (z i : ℕ) := putHeight (s.zOne z i) ((i+s.k)%144) s.k

end
end StickSearch

-- Descend
namespace StickSearch
noncomputable section
open Finset

def grow (k i : Nat) (f : Scout) : Scout := fun z => put (f (putHeight z i k)) i

end
end StickSearch

-- ShareRide
namespace StickSearch
noncomputable section
open Finset

abbrev Navigator := Nat → Nat → Nat → Scout

def settle (mask base : Nat) (tax : Nat → Nat) (act : Nat → Bool) (a bal : Nat) : Bool :=
  visit (fun i =>
    Bool.rec true (act i)
      (Nat.ble (Nat.add (Octet.lane a i) (Nat.sub (tax i) base)) bal))
    144 (Nat.land mask (gather (permit a bal)))

theorem settled {x : Site} {mask base : Nat} {tax : Nat → Nat} {act : Nat → Bool}
    (hx : mask.testBit x.val = true) (hf : Fits 144 mask)
    (hs : ValidStop x (settle mask base tax act) (tax x.val - base)) : act x.val = true := by
  obtain ⟨a,t,ha,ht,hs⟩ := hs
  obtain ⟨hv,hp⟩ := permit_spec t ha
  have hj := (gather_bit hv (val144 x)).mpr ((hp _ (val144 x)).mpr (by omega))
  have hm : (Nat.land mask (gather (permit a t))).testBit x.val = true := by
    rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hx,hj⟩
  unfold settle at hs
  have h := visit_ok hf.mask hs _ hm
  rw [Nat.add_eq,Nat.sub_eq,Nat.ble_eq.mpr ht] at h
  exact h

def drawOne (f : Navigator) (mask q l r z : Nat) : Walk := fun p rev u e n b =>
  let k := top u
  let base := bandCost q l r
  let q' := qNext q l r k
  cFan p u e n (Nat.sub b base) 1 0 (Nat.land mask (halo p k))
    (settle (Nat.land mask (halo p k)) base
      (fun i => bandCost q' (lNext l i) (rNext r i))
      (fun i => grow k i (f q' (lNext l i) (rNext r i)) z p rev (cut u) e n (Nat.sub b k)))

def taxTwo (q l r k i : Nat) : Nat :=
  let j := Nat.mod (Nat.add i k) 144
  bandCost (qNext q l r k) (lNext (lNext l i) j) (rNext (rNext r i) j)

def drawTwo (f : Navigator) (mask q l r z : Nat) : Walk := fun p rev u e n b =>
  let k := top u
  let base := bandCost q l r
  let q' := qNext q l r k
  cFan p u e n (Nat.sub b base) 2 k (Nat.land mask (holes p (halo p k) k))
    (settle (Nat.land mask (holes p (halo p k) k)) base (taxTwo q l r k)
      (fun i =>
        let j := Nat.mod (Nat.add i k) 144
        grow k i (grow k j (f q' (lNext (lNext l i) j) (rNext (rNext r i) j)))
          z p rev (cut u) e n (Nat.sub (Nat.sub b k) k)))

def steer (mask : Nat) (done : Nat → Nat → Bool) (f : Navigator) : Navigator :=
  fun q l r z p rev u e n b =>
  Bool.rec
    (let k := top u
     let bank := Nat.sub b (bandCost q l r)
     Bool.rec
       (Bool.rec false
         (Bool.rec (drawTwo f mask q l r z p rev u e n b) true
           (Nat.ble (Nat.add (Nat.sub bank k) 1) (Nat.add k (owed (tape u e n 2)))))
         (drawOne f mask q l r z p rev u e n b))
       true (Nat.ble (Nat.add bank 1) (Nat.add k (owed (tape u e n 1)))))
    (done z b) (Nat.beq u 0)

def sail (done : Nat → Nat → Bool) (fuel : Nat) : Navigator :=
  Nat.rec (motive := fun _ => Navigator) (fun _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ f => steer allBits done f) fuel

variable {q l r z mask : ℕ} {s : Frame} {f : Navigator}

theorem steerOK {done : Nat → Nat → Bool}
    (hs : s.run (steer mask done f q l r z) = true)
    (hn : s.u ≠ 0) (hb : s.k + owed (tape s.u s.e s.n 1) ≤ s.b - bandCost q l r) :
    s.run (drawOne f mask q l r z) = true ∧
      (s.k + owed (tape s.u s.e s.n 2) ≤ s.b - bandCost q l r - s.k → s.run (drawTwo f mask q l r z) = true) := by
  let bank := s.b - bandCost q l r
  have hg : Nat.beq s.u 0 = false := Bool.eq_false_iff.mpr (by simp [hn])
  have h1 : Nat.ble (bank+1) (s.k+owed (tape s.u s.e s.n 1)) = false :=
    Bool.eq_false_iff.mpr fun h' => (Nat.not_succ_le_self _) ((Nat.le_of_ble_eq_true h').trans hb)
  change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (Bool.rec false
        (Bool.rec (s.run (drawTwo f mask q l r z)) true (Nat.ble (bank-s.k+1) (s.k+owed (tape s.u s.e s.n 2))))
        (s.run (drawOne f mask q l r z)))
        true (Nat.ble (bank+1) (s.k+owed (tape s.u s.e s.n 1)))) (done z s.b) (Nat.beq s.u 0) = true at hs
  rw [hg,h1] at hs
  cases h : s.run (drawOne f mask q l r z) with
  | false => rw [h] at hs; contradiction
  | true =>
    refine ⟨rfl,fun h2 => ?_⟩
    have ht : Nat.ble (bank-s.k+1) (s.k+owed (tape s.u s.e s.n 2)) = false :=
      Bool.eq_false_iff.mpr fun he => (Nat.not_succ_le_self _) ((Nat.le_of_ble_eq_true he).trans h2)
    rw [h,ht] at hs
    exact hs

end
end StickSearch

-- ShareTrail
namespace StickSearch
noncomputable section
open Finset

def Mountain (P : GoalSet) (s : Frame) (z q l r : Nat) :=
  ∀ x : ℕ → Site, Profile (high x) s z → FitSpan x q l r →
    7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663 → Found P (high x)

def Ready (P : GoalSet) (f : Navigator) :=
  ∀ (s : Frame) z q l r, s.run (f q l r z) = true → Mountain P s z q l r

def taxOne (q l r k i : Nat) :=
  bandCost (qNext q l r k) (lNext l i) (rNext r i)

def Trail (P : GoalSet) (s : Frame) (z q l r mask : Nat) : Prop :=
  ∀ u : Site, mask.testBit u.val = true →
    let i := u.val
    let j := (i+s.k)%144
    let q' := qNext q l r s.k
    (s.front.testBit i = true → taxOne q l r s.k i ≤ s.b →
      (∃ H, AnchorPick H (s.less (taxOne q l r s.k i)) u 1 0) →
      Mountain P (s.single i) (s.zOne z i) q' (lNext l i) (rNext r i)) ∧
    ((holes s.p s.front s.k).testBit i = true → taxTwo q l r s.k i ≤ s.b →
      (∃ H, AnchorPick H (s.less (taxTwo q l r s.k i)) u 2 s.k) →
      Mountain P (s.double i) (s.zTwo z i) q'
        (lNext (lNext l i) j) (rNext (rNext r i) j))

variable {s : Frame} {H : Site → ℕ} {x : Site} {q l r z mask hop cnt base : Nat}
    {P : GoalSet} {f : Navigator}

private theorem takePaid {tax : Nat → Nat} {act : Nat → Bool}
    (hm : Fits 144 mask) (hx : mask.testBit x.val = true)
    (pick : AnchorPick H (s.less (tax x.val)) x cnt hop)
    (hle : base ≤ tax x.val) (hb : tax x.val ≤ s.b) (hp : cnt * s.k ≤ s.b - tax x.val)
    (hc : cFan s.p s.u s.e s.n (s.b-base) cnt hop mask (settle mask base tax act) = true) :
    act x.val = true := by
  apply settled hx hm (tax:=tax) (base:=base)
  exact pick.cFan hm hx hp (by change s.b-base = s.b-tax x.val+(tax x.val-base);omega) hc

theorem driveTrail {done : Nat → Nat → Bool}
    (hf : Ready P f) (hm : Fits 144 mask) (hs : s.run (steer mask done f q l r z) = true) :
    Trail P s z q l r mask := by
  intro x hx
  dsimp only
  constructor
  · rintro ht hb ⟨H,pick⟩
    have hlt : bandCost q l r ≤ taxOne q l r s.k x.val := bandCost_mono .. 
    have hfee : 1 * s.k + owed (tape s.u s.e s.n 1) ≤ s.b-taxOne q l r s.k x.val := pick.amount
    have h := (steerOK hs pick.hn (by omega)).1
    have hh : (Nat.land mask s.front).testBit x.val = true := by
      rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hx,ht⟩
    unfold Frame.run drawOne at h
    apply hf
    exact takePaid hm.mask hh pick hlt hb (by omega) h
  · rintro ht hb ⟨H,pick⟩
    have hlt : bandCost q l r ≤ taxTwo q l r s.k x.val := bandCost_two ..
    have hp : 2 * s.k + owed (tape s.u s.e s.n 2) ≤ s.b-taxTwo q l r s.k x.val := pick.amount
    have horig := reserveStart pick.valid 1
    have hc1 : peekFee (tape s.u s.e s.n 1) ≤ s.k := fastBill_top (u:=s.u) 45 pick.valid.fu s.e (s.n+1)
    have hp' : peekFee (tape s.u s.e s.n 1) + owed (tape s.u s.e s.n 2) =
        owed (tape s.u s.e s.n 1) := horig.owed_pop
    have h := (steerOK hs pick.hn (by omega)).2 (by omega)
    have hh : (Nat.land mask (holes s.p s.front s.k)).testBit x.val = true := by
      rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hx,ht⟩
    unfold Frame.run drawTwo at h
    apply hf
    exact takePaid hm.mask hh pick hlt hb (by omega) h

theorem Trail.join {i j : Nat} (h : Trail P s z q l r i) (h' : Trail P s z q l r j) :
    Trail P s z q l r (Nat.lor i j) := by
  intro x hx
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at hx
  exact hx.elim (h x) (h' x)

end
end StickSearch

-- ShareTrailEnd
namespace StickSearch
noncomputable section
open Finset

variable {s : Frame} {x : ℕ → Site} {q l r z : Nat} {P : GoalSet}

theorem Trail.first (hb : Trail P s z q l r allBits)
    (hn : s.u ≠ 0) (p : Profile (high x) s z) (h : FitSpan x q l r)
    (he : 7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663)
    {u : Site} (hx : u ∉ cells s.p) (hh : s.k ≤ high x u) (hy : Near (cells s.p) s.k u) :
    Found P (high x) := by
  have ht : label s.u s.k := (labelTop p.valid.fu hn).1
  have hnew := h.next ht.1 hh
  obtain ⟨v,hle⟩ := p.paid hnew he
  have pick : AnchorPick (high x) (s.less (taxOne q l r s.k u.val)) u 1 0 := by
    refine ⟨v,hn,.inl rfl,by decide,?_,?_,by simp⟩
    · simp
    · simpa [Frame.less,Frame.k] using And.intro hx hh
  have hs : s.front.testBit u.val = true :=
    (haloCell p.valid.fp (ht.2.1.trans (by decide)) u).mpr hy
  have ha := (hb u ((bitAll _).mpr (val144 _))).1 hs hle ⟨_,pick⟩
  exact ha x ((p.drop hn).take hx hh (ht.2.1.trans (by decide))) hnew he

theorem Trail.second (hb : Trail P s z q l r allBits)
    (hn : s.u ≠ 0) (p : Profile (high x) s z) (h : FitSpan x q l r)
    (he : 7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663)
    {u : Site} (hx : u ∉ cells s.p) (hh : s.k ≤ high x u) (hy : ¬ Near (cells s.p) s.k u)
    (hx' : u+s.k ∉ cells s.p) (hh' : s.k ≤ high x (u+s.k))
    (hy' : ¬ Near (cells s.p) s.k (u+s.k)) : Found P (high x) := by
  have ht : label s.u s.k := (labelTop p.valid.fu hn).1
  have hk := ht.2.1
  have hv : (u+s.k).val = (u.val+s.k)%144 := by
    rw [ZMod.val_add,ZMod.val_natCast_of_lt (by omega : s.k < 144)]
  have hnew := h.pair ht.1 hh hh'
  rw [hv] at hnew
  obtain ⟨v,hle⟩ := p.paid hnew he
  have pick : AnchorPick (high x) (s.less (taxTwo q l r s.k u.val)) u 2 s.k := by
    refine ⟨v,hn,.inr rfl,hk,?_,?_,?_⟩
    · rw [card_pair (Ne.symm (posStep ht.1 hk u))]
    · intro y hmem
      rcases mem_insert.mp hmem with rfl|hmem
      · exact ⟨hx,hh⟩
      rw [mem_singleton] at hmem
      exact hmem.symm ▸ And.intro hx' hh'
    · exact fun _ => ⟨u,by simp,by simp [Frame.less,Frame.k]⟩
  have hs : (holes s.p s.front s.k).testBit u.val = true :=
    holes_ok p.valid.fp (hk.trans (by decide)) u hx hx' hy hy'
  have ha := (hb u ((bitAll _).mpr (val144 _))).2 hs hle ⟨_,pick⟩
  have hw : Profile (high x) (s.single u.val) (s.zOne z u.val) :=
    (p.drop hn).take hx hh (hk.trans (by decide))
  have hz : u+s.k ∉ cells (s.single u.val).p := by
    dsimp only [Frame.single,Frame.take,Frame.drop]
    rw [cellAdd,mem_insert]
    exact fun hc => hc.elim (posStep ht.1 hk u) hx'
  have hq := hw.take hz hh' (hk.trans (by decide))
  rw [hv] at hq
  exact ha x hq hnew he

theorem Trail.complete (hb : Trail P s z q l r allBits) (hn : s.u ≠ 0) :
    Mountain P s z q l r := by
  intro x p h he
  by_contra hbad
  have ht : label s.u s.k := (labelTop p.valid.fu hn).1
  have miss (u : Site) (hx : u ∉ cells s.p) (hx' : s.k ≤ high x u) :
      ¬ Near (cells s.p) s.k u := fun hy => hbad (hb.first hn p h he hx hx' hy)
  obtain ⟨u,hx,hy⟩ := p.valid.cov s.k ht
  have none := p.valid.missing _ ht u
  have h1 : u ∉ cells s.p := by
    intro hm
    have hout : u+s.k ∉ cells s.p := fun h' => none ⟨hm,h'⟩
    exact miss _ hout hy ((nearIff _ _ _).mpr ⟨u,hm,Or.inr rfl⟩)
  have h2 : u+s.k ∉ cells s.p := fun hm => miss u h1 hx (Or.inl hm)
  exact hbad (hb.second hn p h he h1 hx (miss u h1 hx) h2 hy (miss _ h2 hy))

theorem sailing {done : Nat → Nat → Bool} (hfin : ∀ z b, done z b = true → P z b) (fuel : Nat) :
    Ready P (sail done fuel) := by
  induction fuel with
  | zero =>
    intro s z q l r he
    change false = true at he
    contradiction
  | succ fuel ih =>
    intro s z q l r he
    change s.run (steer allBits done (sail done fuel) q l r z) = true at he
    by_cases hn : s.u = 0
    · intro x p _ _
      refine ⟨s,z,p,hfin z s.b ?_⟩
      unfold Frame.run steer at he
      rw [show Nat.beq s.u 0 = true from Nat.beq_eq.mpr hn] at he
      exact he
    · exact (driveTrail ih allFits he).complete hn

end
end StickSearch

-- Record
namespace StickSearch
noncomputable section
open Finset

-- A word has 8 low bits for the start, 6 for the height, and 6 for
-- the excess already paid on this line.
def rT (s i : Nat) : Nat := Nat.land (Nat.shiftRight s (20*i)) 255
def rH (s i : Nat) : Nat := Nat.land (Nat.shiftRight s (20*i+8)) 63
def rE (s i : Nat) : Nat := Nat.land (Nat.shiftRight s (20*i+14)) 63

def rGain (s i v k : Nat) : Nat :=
  if rH s i = 0 then 0 else spill (rT s i) (rH s i) v k - rE s i

private def rInc (s i v k : Nat) : Nat :=
  if rH s i = 0 then v + 256*k else 16384 * rGain s i v k

def rAdd (s i v k : Nat) : Nat :=
  Nat.add s (Nat.shiftLeft (rInc s i v k) (20*i))

def RValid (x y : ℕ → Site) (s : ℕ) : Prop :=
  ∀ u : Site, (rH s u.val = 0 ∧ rT s u.val = 0 ∧ rE s u.val = 0) ∨
    (rH s u.val ∈ Icc 1 47 ∧
     u ∈ ({x (rH s u.val), x (rH s u.val) + rH s u.val} : Finset Site) ∧
     rH s u.val = high x u ∧ rT s u.val = (y (rH s u.val)).val ∧
     rE s u.val ≤ slack x y u ∧ rE s u.val ≤ 47)

def paid (s : ℕ) : ℕ := ∑ u : Site, rE s u.val

private def rWord (s i : ℕ) : ℕ := s / 2^(20*i) % 1048576

private theorem rFields (s i : ℕ) :
    rT s i = rWord s i % 256 ∧
    rH s i = rWord s i / 256 % 64 ∧
    rE s i = rWord s i / 16384 := by
  simp only [rT, rH, rE, rWord, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow,
    Nat.land_eq, show 255 = 2^8-1 by decide, show 63 = 2^6-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show (2:ℕ)^14 = 16384 by decide, show (2:ℕ)^8 = 256 by decide,
    show (2:ℕ)^6 = 64 by decide]
  omega

private theorem rWord_eq (s i : ℕ) :
    rWord s i = rT s i + 256 * rH s i + 16384 * rE s i := by
  obtain ⟨ht, hh, he⟩ := rFields s i
  omega

-- Addition in one word is independent of all the others if it cannot carry.
private theorem rWord_update (s i a j : ℕ) (fit : rWord s i + a < 1048576) :
    rWord (s + a * 2^(20*i)) j = rWord s j + if j = i then a else 0 := by
  unfold rWord at *
  rcases lt_trichotomy j i with lt|eq|gt
  · rw [if_neg (ne_of_lt lt), Nat.add_zero]
    have ha : a * 2^(20*i) = (1048576 * (a * 2^(20*(i-j-1)))) * 2^(20*j) := by
      rw [show 20*i = 20 + 20*(i-j-1) + 20*j by omega, Nat.pow_add, Nat.pow_add,
        show (2:ℕ)^20 = 1048576 by decide]
      ring
    rw [ha, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
  · subst j
    rw [if_pos rfl, Nat.add_mul_div_right _ _ (by positivity),
      ← Nat.mod_add_mod, Nat.mod_eq_of_lt fit]
  · rw [if_neg (ne_of_gt gt), Nat.add_zero]
    have same : (s + a * 2^(20*i)) / 2^(20*i) / 1048576 = s / 2^(20*i) / 1048576 := by
      rw [Nat.add_mul_div_right _ _ (by positivity)]
      omega
    have shift : (2:ℕ)^(20*j) = 2^(20*i) * 1048576 * 2^(20*(j-i-1)) := by
      rw [show 20*j = 20*i + 20 + 20*(j-i-1) by omega, Nat.pow_add, Nat.pow_add,
        show (2:ℕ)^20 = 1048576 by decide]
    simp only [shift, ← Nat.div_div_eq_div_mul, same]

private theorem rWord_add (s i v k j : ℕ) (fit : rWord s i + rInc s i v k < 1048576) :
    rWord (rAdd s i v k) j = rWord s j + if j = i then rInc s i v k else 0 := by
  simp only [rAdd, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  exact rWord_update s i _ j fit

private theorem entries_zero (i : ℕ) : rH 0 i = 0 ∧ rT 0 i = 0 ∧ rE 0 i = 0 := by
  obtain ⟨ht,hh,he⟩ := rFields 0 i
  simp [ht, hh, he, rWord]

theorem rValid_zero (x y : ℕ → Site) : RValid x y 0 :=
  fun u => Or.inl (entries_zero u.val)

theorem paid_zero : paid 0 = 0 := by
  exact sum_eq_zero fun u _ => (entries_zero u.val).2.2

theorem RValid.paid_le {x y : ℕ → Site} {s : ℕ} (hs : RValid x y s) :
    paid s ≤ ∑ u : Site, slack x y u := by
  refine sum_le_sum fun u _ => ?_
  rcases hs u with h | h
  · exact h.2.2.trans_le (Nat.zero_le _)
  · exact h.2.2.2.2.1


private theorem rSet (s i v k t h e : ℕ) (ht : t < 144) (hh : h ≤ 47) (he : e ≤ 47)
    (eq : rWord s i + rInc s i v k = t + 256*h + 16384*e) :
    rT (rAdd s i v k) i = t ∧ rH (rAdd s i v k) i = h ∧ rE (rAdd s i v k) i = e ∧
    ∀ j : ℕ, j ≠ i → rT (rAdd s i v k) j = rT s j ∧
      rH (rAdd s i v k) j = rH s j ∧ rE (rAdd s i v k) j = rE s j := by
  have fit : rWord s i + rInc s i v k < 1048576 := by omega
  have hi := rWord_add s i v k i fit
  rw [if_pos rfl, eq] at hi
  obtain ⟨t',h',e'⟩ := rFields (rAdd s i v k) i
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro j hj
  have hj' := rWord_add s i v k j fit
  rw [if_neg hj, Nat.add_zero] at hj'
  obtain ⟨a,b,c⟩ := rFields (rAdd s i v k) j
  rw [hj'] at a b c
  obtain ⟨a',b',c'⟩ := rFields s j
  exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm⟩

private theorem rEntry {x y : ℕ → Site} {s : ℕ} {u : Site} {k : ℕ}
    (hs : RValid x y s) (hk : k ∈ Icc 1 47)
    (hu : u ∈ ({x k, x k + k} : Finset Site))
    (hf : rH s u.val = 0 → high x u = k) :
    high x u ∈ Icc 1 47 ∧
    u ∈ ({x (high x u), x (high x u) + high x u} : Finset Site) ∧
    rE s u.val + rGain s u.val (y k).val k ≤ slack x y u ∧
    rE s u.val + rGain s u.val (y k).val k ≤ 47 ∧
    rWord s u.val + rInc s u.val (y k).val k =
      (y (high x u)).val + 256 * high x u +
        16384 * (rE s u.val + rGain s u.val (y k).val k) := by
  rw [rWord_eq]
  rcases hs u with ⟨hh, ht, he⟩ | ⟨hh, uh, hm, ht, hsle, he⟩
  · rw [hf hh]
    exact ⟨hk, hu, by simp [rGain,hh,he], by simp [rGain,hh,he],
      by simp [rInc,rGain,hh,he,ht]⟩
  · have kh := (le_high hk hu).trans_eq hm.symm
    have hn : rH s u.val ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hh).1
    have bound := spill_le_slack (y := y) hh hk uh hu kh hm
    rw [← ht] at bound
    have lim : spill (rT s u.val) (rH s u.val) (y k).val k ≤ 47 :=
      (min_le_left _ _).trans (mem_Icc.mp hk).2
    rw [← hm]
    refine ⟨hh, uh, ?_, ?_, ?_⟩
    · rw [rGain, if_neg hn]
      omega
    · rw [rGain, if_neg hn]
      omega
    · rw [rInc, if_neg hn, ← ht]
      ring

theorem RValid.add {x y : ℕ → Site} {s : ℕ} {u : Site} {k : ℕ}
    (hs : RValid x y s) (hk : k ∈ Icc 1 47)
    (hu : u ∈ ({x k, x k + k} : Finset Site))
    (hf : rH s u.val = 0 → high x u = k) :
    RValid x y (rAdd s u.val (y k).val k) ∧
    paid (rAdd s u.val (y k).val k) = paid s + rGain s u.val (y k).val k ∧
    ∀ z : Site, rH (rAdd s u.val (y k).val k) z.val ≠ 0 ↔ z = u ∨ rH s z.val ≠ 0 := by
  obtain ⟨hh, uh, es, e47, eq⟩ := rEntry hs hk hu hf
  obtain ⟨ht',hh',he',other⟩ :=
    rSet s u.val (y k).val k _ _ _ (val144 _) (high_le x u) e47 eq
  have ne {z : Site} (h : z ≠ u) : z.val ≠ u.val := fun e => h (ZMod.val_injective 144 e)
  refine ⟨?_,?_,?_⟩
  · intro z
    by_cases h : z = u
    · subst z
      right
      rw [ht', hh', he']
      exact ⟨hh, uh, rfl, rfl, es, e47⟩
    · obtain ⟨a,b,c⟩ := other z.val (ne h)
      rw [a,b,c]
      exact hs z
  · have each (z : Site) :
        rE (rAdd s u.val (y k).val k) z.val =
          rE s z.val + if z = u then rGain s u.val (y k).val k else 0 := by
      by_cases h : z = u
      · subst z
        rw [if_pos rfl]
        exact he'
      · rw [if_neg h, Nat.add_zero]
        exact (other z.val (ne h)).2.2
    simp only [paid, each, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  · intro z
    by_cases h : z = u
    · subst z
      rw [hh']
      exact iff_of_true (Nat.ne_of_gt (mem_Icc.mp hh).1) (Or.inl rfl)
    · rw [(other z.val (ne h)).2.1, or_iff_right h]


-- For a small affordable spill, the second start belongs to a single
-- circular interval about the first side, expanded by the paid allowance.
theorem rGain_window {s i v k B : ℕ} (hh : rH s i ≠ 0) (ht : rT s i < 144)
    (hv : v < 144) (hk : k ≤ 47) (hg : rGain s i v k ≤ B) (hb : B + rE s i < k) :
    ∃ j ≤ rH s i - k + 2 * (B + rE s i),
      v = (rT s i + 144 - (B + rE s i) + j) % 144 := by
  rw [rGain, if_neg hh] at hg
  let d := (v + 144 - rT s i) % 144
  change min k (if d ≤ 72 then d + k - rH s i else 144 - d) - rE s i ≤ B at hg
  have hd : d < 144 := Nat.mod_lt _ (by decide)
  by_cases h : d ≤ 72
  · rw [if_pos h] at hg
    refine ⟨d + (B + rE s i), by omega, ?_⟩
    omega
  · rw [if_neg h] at hg
    refine ⟨B + rE s i - (144 - d), by omega, ?_⟩
    omega

theorem RValid.window {x y : ℕ → Site} {s : ℕ} {u : Site} {k B : ℕ}
    (hs : RValid x y s) (hn : rH s u.val ≠ 0) (hk : k ∈ Icc 1 47)
    (hg : rGain s u.val (y k).val k ≤ B) (hb : B + rE s u.val < k) :
    ∃ j ≤ rH s u.val - k + 2 * (B + rE s u.val),
      (y k).val = (rT s u.val + 144 - (B + rE s u.val) + j) % 144 := by
  rcases hs u with h | ⟨_,_,_,ht,_,_⟩
  · exact (hn h.1).elim
  exact rGain_window hn (ht.trans_lt (val144 _)) (val144 _) (mem_Icc.mp hk).2 hg hb

end
end StickSearch

-- PrefixY
namespace StickSearch
noncomputable section
open Finset

-- The executable frame stores accrued height in b. Distances 46 and 47
-- need no mask bits. Their endpoints and pair costs are inserted in full.
def yEmpty : Frame := ⟨0, 0, 2^45-1, 0, 0, 0⟩

def Frame.yTake (s : Frame) (i k : ℕ) : Frame :=
  if s.p.testBit i then s else {s.take i k with b := s.b + k}

def Frame.yStep (s : Frame) (a k : ℕ) : Frame :=
  (s.yTake a k).yTake ((a+k)%144) k

def yRecord (r a v k : ℕ) : ℕ :=
  rAdd (rAdd r a v k) ((a+k)%144) v k

def yGain (r a v k : ℕ) : ℕ :=
  rGain r a v k + rGain (rAdd r a v k) ((a+k)%144) v k

-- Restore the complement budget only in propositions using the original
-- frame invariant. No sum over the 144 sites is evaluated by yStep.
def Frame.yOutside (s : Frame) (y : ℕ → Site) : Frame :=
  {s with b := ∑ z ∈ (cells s.p)ᶜ, high y z}

structure PrefixY (x y : ℕ → Site) (k : ℕ) (s : Frame) (r : ℕ) : Prop where
  valid : Valid (high y) (s.yOutside y)
  record : RValid y x r
  support : ∀ z : Site, z ∈ cells s.p ↔ rH r z.val ≠ 0
  unseen : ∀ z : Site, z ∉ cells s.p → high y z ≤ k
  cost : s.b + (∑ z ∈ (cells s.p)ᶜ, high y z) = ∑ z, high y z

theorem PrefixY.start (x y : ℕ → Site) : PrefixY x y 47 yEmpty 0 := by
  have empty : cells 0 = ∅ := by ext; simp [cells]
  refine ⟨?_, rValid_zero y x, ?_, fun z _ => high_le y z, ?_⟩
  · constructor
    · intro i hi
      change Nat.testBit 0 i = true at hi
      simp at hi
    · intro i hi
      change Nat.testBit 0 i = true at hi
      simp at hi
    · intro i hi
      change (2^45 - 1 : ℕ).testBit i = true at hi
      rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
    · intro u
      simp [Frame.yOutside, yEmpty, empty]
    · simp [Frame.yOutside, yEmpty, empty]
    · simp [Frame.yOutside, yEmpty, empty, pairCost]
    · intro j hj u
      simp [Frame.yOutside, yEmpty, empty]
    · intro j hj
      have hj' : j ∈ Icc 1 47 := mem_Icc.mpr ⟨hj.1, hj.2.1.trans (by decide)⟩
      exact ⟨y j, le_high hj' (by simp), le_high hj' (by simp)⟩
    · exact le_rfl
  · intro z
    have zero : rH 0 z.val = 0 := by
      simp [rH]
    simp [yEmpty, empty, zero]
  · simp [yEmpty, empty]

theorem PrefixY.lower {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) :
    s.b + bill 45 s.u s.e s.n ≤ ∑ u, high y u := by
  have hz : (cells s.p).card = s.n := hs.valid.size
  have ho := outsideBill hs.valid.fu hs.valid.cost hs.valid.missing hs.valid.cov
    (show cells s.p ⊆ cells s.p from le_rfl)
  rw [hz] at ho
  exact (Nat.add_le_add_left ho s.b).trans_eq hs.cost

theorem yTake_cells (s : Frame) (z : Site) (k : ℕ) :
    cells (s.yTake z.val k).p = insert z (cells s.p) := by
  unfold Frame.yTake
  by_cases hz : z ∈ cells s.p
  · rw [if_pos ((inCells _ _).mp hz), insert_eq_of_mem hz]
  · rw [if_neg (mt (inCells _ _).mpr hz)]
    exact cellAdd _ _

theorem yStep_cells (s : Frame) (z : Site) {k : ℕ} (hk : k ≤ 47) :
    cells (s.yStep z.val k).p = insert (z+k) (insert z (cells s.p)) := by
  have he : (z + k).val = (z.val + k) % 144 := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : k < 144)]
  rw [Frame.yStep, ← he, yTake_cells, yTake_cells]

theorem PrefixY.firstHeight {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) {u : Site}
    (hu : u ∈ ({y k, y k + k} : Finset Site)) (h0 : rH r u.val = 0) :
    high y u = k :=
  le_antisymm (hs.unseen u (fun hz => (hs.support u).mp hz h0)) (le_high hk hu)

private theorem PrefixY.takeOne {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) {u : Site}
    (hu : u ∈ ({y k, y k + k} : Finset Site)) :
    PrefixY x y k (s.yTake u.val k) (rAdd r u.val (x k).val k) ∧
    paid (rAdd r u.val (x k).val k) = paid r + rGain r u.val (x k).val k := by
  have hf := hs.firstHeight hk hu
  obtain ⟨hr, hp, he⟩ := hs.record.add hk hu hf
  refine ⟨⟨?_,hr,?_,?_,?_⟩,hp⟩
  · unfold Frame.yTake
    by_cases hz : u ∈ cells s.p
    · rw [if_pos ((inCells _ _).mp hz)]
      exact hs.valid
    · rw [if_neg (mt (inCells _ _).mpr hz)]
      have ht := validTake hs.valid (x := u) hz (le_high hk hu)
      exact ⟨ht.fp,ht.fr,ht.fu,ht.rev,ht.size,ht.cost,ht.missing,ht.cov,le_rfl⟩
  · intro z
    rw [yTake_cells, mem_insert, hs.support, he]
  · intro z hz
    rw [yTake_cells, mem_insert] at hz
    exact hs.unseen z (fun h => hz (Or.inr h))
  · by_cases hz : u ∈ cells s.p
    · rw [Frame.yTake, if_pos ((inCells _ _).mp hz)]
      exact hs.cost
    · have hku := hf (by
        by_contra h
        exact hz ((hs.support u).mpr h))
      rw [yTake_cells, Frame.yTake, if_neg (mt (inCells _ _).mpr hz)]
      change s.b + k + (∑ z ∈ (insert u (cells s.p))ᶜ, high y z) = _
      rw [Nat.add_assoc, ← hku, compInsert _ _ hz]
      exact hs.cost


private theorem PrefixY.both {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) :
    PrefixY x y k (s.yStep (y k).val k) (yRecord r (y k).val (x k).val k) ∧
    paid (yRecord r (y k).val (x k).val k) = paid r + yGain r (y k).val (x k).val k := by
  have h47 := (mem_Icc.mp hk).2
  have he : (y k + k).val = ((y k).val + k) % 144 := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : k < 144)]
  obtain ⟨h₁, hp₁⟩ := hs.takeOne hk (u := y k) (by simp)
  obtain ⟨h₂, hp₂⟩ := h₁.takeOne hk (u := y k + k) (by simp)
  rw [Frame.yStep, yRecord, yGain, ← he]
  exact ⟨h₂, by rw [hp₂, hp₁, Nat.add_assoc]⟩

theorem PrefixY.step {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) :
    PrefixY x y (k-1) (s.yStep (y k).val k) (yRecord r (y k).val (x k).val k) := by
  have h := (hs.both hk).1
  refine ⟨h.valid, h.record, h.support, ?_, h.cost⟩
  intro z hz
  have hle := h.unseen z hz
  rw [yStep_cells s _ (mem_Icc.mp hk).2, mem_insert, mem_insert] at hz
  unfold high
  refine Finset.sup_le fun j hj => ?_
  obtain ⟨hb,he⟩ := mem_filter.mp hj
  have hjk := (le_high hb he).trans hle
  have hne : j ≠ k := by
    rintro rfl
    rw [mem_insert, mem_singleton] at he
    exact hz (he.elim (fun e => Or.inr (Or.inl e)) Or.inl)
  change j ≤ k-1
  omega

theorem PrefixY.paid_step {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) :
    paid (yRecord r (y k).val (x k).val k) = paid r + yGain r (y k).val (x k).val k :=
  (hs.both hk).2

-- Charge for all new endpoints before computing the energy update.
theorem PrefixY.freshLower {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) :
    (s.yStep (y k).val k).b + bill 45 s.u s.e (s.yStep (y k).val k).n ≤
      ∑ u, high y u := by
  have h := hs.step hk
  have sub : cells s.p ⊆ cells (s.yStep (y k).val k).p := by
    rw [yStep_cells s _ (mem_Icc.mp hk).2]
    exact (subset_insert _ _).trans (subset_insert _ _)
  have hsum := outsideBill hs.valid.fu hs.valid.cost hs.valid.missing hs.valid.cov sub
  have hn : (cells (s.yStep (y k).val k).p).card = (s.yStep (y k).val k).n := h.valid.size
  rw [hn] at hsum
  exact (Nat.add_le_add_left hsum _).trans_eq h.cost

def Frame.yNew (s : Frame) (i : ℕ) : ℕ := if s.p.testBit i then 0 else 1

def Frame.yDays (s : Frame) (a k : ℕ) : ℕ :=
  s.yNew a + s.yNew ((a+k)%144)

private theorem yTake_charge (s : Frame) (i k : ℕ) :
    (s.yTake i k).b = s.b + k * s.yNew i ∧ (s.yTake i k).n = s.n + s.yNew i := by
  by_cases h : s.p.testBit i = true <;> simp [Frame.yTake, Frame.yNew, Frame.take, h]

theorem yStep_charge (s : Frame) (a : Site) {k : ℕ} (hk : k ∈ Icc 1 47) :
    (s.yStep a.val k).b = s.b + k * s.yDays a.val k ∧
    (s.yStep a.val k).n = s.n + s.yDays a.val k := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hk
  have he : (a + k).val = (a.val + k) % 144 := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : k < 144)]
  have hne : a + k ≠ a := by
    intro eq
    have h : (k : Site) = 0 := add_left_cancel (eq.trans (add_zero a).symm)
    have hz := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : k < 144), ZMod.val_zero] at hz
    omega
  have same : (s.yTake a.val k).yNew (a+k).val = s.yNew (a+k).val := by
    simp only [Frame.yNew, ← inCells, yTake_cells, mem_insert, or_iff_right hne]
  rw [Frame.yStep, Frame.yDays, ← he]
  obtain ⟨hb,hn⟩ := yTake_charge s a.val k
  obtain ⟨hb',hn'⟩ := yTake_charge (s.yTake a.val k) (a+k).val k
  rw [hb', hn', hb, hn, same, Nat.mul_add, Nat.add_assoc, Nat.add_assoc]
  exact ⟨rfl, rfl⟩

theorem PrefixY.daysLower {x y : ℕ → Site} {k : ℕ} {s : Frame} {r : ℕ}
    (hs : PrefixY x y k s r) (hk : k ∈ Icc 1 47) :
    s.b + k * s.yDays (y k).val k + bill 45 s.u s.e (s.n + s.yDays (y k).val k) ≤
      ∑ u, high y u := by
  have h := hs.freshLower hk
  obtain ⟨hb,hn⟩ := yStep_charge s (y k) hk
  rw [hb,hn] at h
  exact h

end
end StickSearch

-- PrefixXY
namespace StickSearch
noncomputable section
open Finset

-- Only Y needs a frame at evaluation time. The two records carry the
-- charged excess on each line. Their combined total is cached in e.
structure XYState where
  sy : Frame
  rx : ℕ
  ry : ℕ
  e : ℕ

def XYState.empty : XYState := ⟨yEmpty,0,0,0⟩

def XYState.cost (q : XYState) (c : ℕ) : ℕ :=
  c + max c (q.sy.b + bill 45 q.sy.u q.sy.e q.sy.n) + q.e

def XYState.budget (q : XYState) (c : ℕ) : ℕ := 938 - q.cost c

def XYState.gain (q : XYState) (a v k : ℕ) : ℕ :=
  yGain q.rx a v k + yGain q.ry v a k

def XYState.step (q : XYState) (a v k : ℕ) : XYState :=
  ⟨q.sy.yStep v k, yRecord q.rx a v k, yRecord q.ry v a k, q.e + q.gain a v k⟩

def XYState.pivot (q : XYState) (a k : ℕ) : ℕ :=
  if rH q.rx a = 0 then (a + k) % 144 else a

-- B is the available budget, supplied separately to avoid repeating
-- the energy computation. The final index of the window is inclusive.
def XYState.windowLo (q : XYState) (a k B : ℕ) : ℕ :=
  let i := q.pivot a k
  let r := B + rE q.rx i
  if rH q.rx i = 0 then 0 else if r < k then rT q.rx i + 144 - r else 0

def XYState.windowMax (q : XYState) (a k B : ℕ) : ℕ :=
  let i := q.pivot a k
  let r := B + rE q.rx i
  if rH q.rx i = 0 then 143 else if r < k then rH q.rx i - k + 2*r else 143

structure PrefixXY (x y : ℕ → Site) (c k : ℕ) (q : XYState) : Prop where
  bound : c ≤ ∑ u, high x u
  order : (∑ u, high x u) ≤ ∑ u, high y u
  cap : (board x y).card + (board y x).card ≤ 938
  px : ∃ sx : Frame, PrefixY y x k sx q.rx
  py : PrefixY x y k q.sy q.ry
  extra : q.e = paid q.rx + paid q.ry

namespace PrefixXY

variable {x y : ℕ → Site} {c k : ℕ} {q : XYState}

theorem start (hx : c ≤ ∑ u, high x u) (ho : (∑ u, high x u) ≤ ∑ u, high y u)
    (hcap : (board x y).card + (board y x).card ≤ 938) :
    PrefixXY x y c 47 XYState.empty := by
  exact ⟨hx, ho, hcap, ⟨yEmpty, PrefixY.start y x⟩, PrefixY.start x y,
    by simp [XYState.empty, paid_zero]⟩

theorem step (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) :
    PrefixXY x y c (k-1) (q.step (x k).val (y k).val k) := by
  obtain ⟨sx, hx⟩ := hs.px
  refine ⟨hs.bound, hs.order, hs.cap, ⟨sx.yStep (x k).val k, hx.step hk⟩,
    hs.py.step hk, ?_⟩
  simp only [XYState.step, XYState.gain, hs.extra, hx.paid_step hk, hs.py.paid_step hk]
  omega

theorem extra_le (hs : PrefixXY x y c k q) :
    q.e ≤ (∑ u, slack x y u) + ∑ u, slack y x u := by
  obtain ⟨_,hx⟩ := hs.px
  rw [hs.extra]
  exact Nat.add_le_add hx.record.paid_le hs.py.record.paid_le

-- Use the same lower bound on Y before and after charging one more
-- excess. It is valid regardless of which endpoint gives the new cost.
private theorem budgetAux (hs : PrefixXY x y c k q) {g : ℕ}
    (hg : q.e + g ≤ (∑ u, slack x y u) + ∑ u, slack y x u) :
    q.cost c + g ≤ 938 := by
  have hcap := hs.cap
  rw [card_board x y, card_board y x] at hcap
  have hx := hs.bound
  have hy : max c (q.sy.b + bill 45 q.sy.u q.sy.e q.sy.n) ≤ ∑ u, high y u :=
    max_le (hx.trans hs.order) hs.py.lower
  unfold XYState.cost
  omega

theorem cost_le (hs : PrefixXY x y c k q) : q.cost c ≤ 938 := by
  simpa using hs.budgetAux (g := 0) (by simpa using hs.extra_le)

theorem budget_le (hs : PrefixXY x y c k q) :
    c + max c (q.sy.b + bill 45 q.sy.u q.sy.e q.sy.n) + paid q.rx + paid q.ry ≤ 938 := by
  rw [Nat.add_assoc _ (paid q.rx), ← hs.extra]
  exact hs.cost_le

theorem gain_le (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) :
    q.gain (x k).val (y k).val k ≤ q.budget c := by
  have h := hs.budgetAux (g := q.gain (x k).val (y k).val k) (hs.step hk).extra_le
  unfold XYState.budget
  omega

theorem endpointGain (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) {u : Site}
    (hu : u ∈ ({x k, x k + k} : Finset Site)) :
    rGain q.rx u.val (y k).val k ≤ q.budget c := by
  obtain ⟨_,hx⟩ := hs.px
  obtain ⟨hr,hp,_⟩ := hx.record.add hk hu (hx.firstHeight hk hu)
  have hpaid := hr.paid_le
  rw [hp] at hpaid
  have h := hs.budgetAux (g := rGain q.rx u.val (y k).val k) (by
    rw [hs.extra]
    have := hs.py.record.paid_le
    omega)
  unfold XYState.budget
  omega

theorem endpointWindow (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) {u : Site}
    (hu : u ∈ ({x k, x k + k} : Finset Site)) (hn : rH q.rx u.val ≠ 0)
    (hb : q.budget c + rE q.rx u.val < k) :
    ∃ j ≤ rH q.rx u.val - k + 2 * (q.budget c + rE q.rx u.val),
      (y k).val = (rT q.rx u.val + 144 - (q.budget c + rE q.rx u.val) + j) % 144 := by
  obtain ⟨_,hx⟩ := hs.px
  exact hx.record.window hn hk (hs.endpointGain hk hu) hb

theorem pivot_mem (q : XYState) (a : Site) {k : ℕ} (hk : k ∈ Icc 1 47) :
    ∃ u ∈ ({a, a + k} : Finset Site), q.pivot a.val k = u.val := by
  unfold XYState.pivot
  split
  · refine ⟨a+k, by simp, ?_⟩
    have := (mem_Icc.mp hk).2
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (show k < 144 by omega)]
  · exact ⟨a, by simp, rfl⟩

theorem window (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) :
    ∃ j ≤ q.windowMax (x k).val k (q.budget c),
      (y k).val = (q.windowLo (x k).val k (q.budget c) + j) % 144 := by
  obtain ⟨u,hu,eq⟩ := pivot_mem q (x k) hk
  have all : ∃ j ≤ 143, (y k).val = (0 + j) % 144 := by
    have hy := val144 (y k)
    exact ⟨(y k).val, by omega, by rw [zero_add, Nat.mod_eq_of_lt hy]⟩
  simp only [XYState.windowMax, XYState.windowLo, eq]
  by_cases hn : rH q.rx u.val = 0
  · simpa only [if_pos hn] using all
  rw [if_neg hn, if_neg hn]
  by_cases hb : q.budget c + rE q.rx u.val < k
  · rw [if_pos hb, if_pos hb]
    exact hs.endpointWindow hk hu hn hb
  · rw [if_neg hb, if_neg hb]
    exact all

end PrefixXY
end
end StickSearch

-- XYFast
namespace StickSearch
noncomputable section

-- Executable definitions on nine natural-number registers.
abbrev XYWalk := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def XYState.run (q : XYState) (f : XYWalk) : Bool :=
  f q.sy.p q.sy.r q.sy.u q.sy.e q.sy.n q.sy.b q.rx q.ry q.e

def xyT (s i : Nat) : Nat :=
  Nat.land (Nat.shiftRight s (Nat.mul 20 i)) 255

def xyH (s i : Nat) : Nat :=
  Nat.land (Nat.shiftRight s (Nat.add (Nat.mul 20 i) 8)) 63

def xyE (s i : Nat) : Nat :=
  Nat.land (Nat.shiftRight s (Nat.add (Nat.mul 20 i) 14)) 63

def xySpill (t h v k : Nat) : Nat :=
  let d := Nat.mod (Nat.sub (Nat.add v 144) t) 144
  let w := Bool.rec (motive := fun _ => Nat)
    (Nat.sub 144 d) (Nat.sub (Nat.add d k) h) (Nat.ble d 72)
  Bool.rec w k (Nat.ble k w)

def xyCharge (s i v k : Nat) : Nat :=
  let h := xyH s i
  Bool.rec (Nat.sub (xySpill (xyT s i) h v k) (xyE s i)) 0 (Nat.beq h 0)

def xyAdd (s i v k : Nat) : Nat :=
  let delta := Bool.rec (motive := fun _ => Nat)
    (Nat.mul 16384 (xyCharge s i v k)) (Nat.add v (Nat.mul 256 k)) (Nat.beq (xyH s i) 0)
  Nat.add s (Nat.shiftLeft delta (Nat.mul 20 i))

def xyRecord (s a v k : Nat) : Nat :=
  xyAdd (xyAdd s a v k) (Nat.mod (Nat.add a k) 144) v k

def xyPair (s a v k : Nat) : Nat :=
  Nat.add (xyCharge s a v k)
    (xyCharge (xyAdd s a v k) (Nat.mod (Nat.add a k) 144) v k)

def xyGain (rx ry a v k : Nat) : Nat :=
  Nat.add (xyPair rx a v k) (xyPair ry v a k)

def xyCost (u e n b extra c : Nat) : Nat :=
  let t := Nat.add b (bill 45 u e n)
  Nat.add (Nat.add c (Bool.rec c t (Nat.ble c t))) extra

def xyPivot (rx a k : Nat) : Nat :=
  Bool.rec a (Nat.mod (Nat.add a k) 144) (Nat.beq (xyH rx a) 0)

def xyLo (rx a k B : Nat) : Nat :=
  let i := xyPivot rx a k
  let w := Nat.add B (xyE rx i)
  Bool.rec
    (Bool.rec 0 (Nat.sub (Nat.add (xyT rx i) 144) w) (Nat.ble (Nat.add w 1) k))
    0 (Nat.beq (xyH rx i) 0)

def xyMax (rx a k B : Nat) : Nat :=
  let i := xyPivot rx a k
  let w := Nat.add B (xyE rx i)
  let h := xyH rx i
  Bool.rec
    (Bool.rec 143 (Nat.add (Nat.sub h k) (Nat.mul 2 w)) (Nat.ble (Nat.add w 1) k))
    143 (Nat.beq h 0)

-- Reuse the existing register-level insertion only for a fresh endpoint.
def xyPut (f : Walk) (i k : Nat) : Walk := fun p r u e n b =>
  Bool.rec (f p r u e n b) (put f i p r u e n (Nat.add b k))
    (Nat.beq (Nat.land 1 (Nat.shiftRight p i)) 0)

def xyMove (f : XYWalk) (a v k : Nat) : XYWalk := fun p r u e n b rx ry extra =>
  let x' := xyRecord rx a v k
  let y' := xyRecord ry v a k
  let z' := Nat.add extra (xyGain rx ry a v k)
  xyPut (xyPut (fun p' r' u' e' n' b' => f p' r' u' e' n' b' x' y' z')
    (Nat.mod (Nat.add v k) 144) k) v k p r u e n b

-- Connection to the specification. None of the equalities below need
-- bounds on a register or a proof of the prefix invariant.
private theorem xyBeq (p q i j : Nat) :
    Bool.rec (motive := fun _ => Nat) p q (Nat.beq i j) = if i = j then q else p := by
  cases h : Nat.beq i j with
  | false =>
    rw [if_neg (Nat.ne_of_beq_eq_false h)]
  | true =>
    rw [if_pos (Nat.eq_of_beq_eq_true h)]

private theorem xyBle (p q i j : Nat) :
    Bool.rec (motive := fun _ => Nat) p q (Nat.ble i j) = if i ≤ j then q else p := by
  cases h : Nat.ble i j with
  | false =>
    have hn : ¬ i ≤ j := fun he => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le he))
    rw [if_neg hn]
  | true =>
    rw [if_pos (Nat.le_of_ble_eq_true h)]

theorem xySpill_eq (t h v k : Nat) : xySpill t h v k = spill t h v k := by
  simp only [xySpill, xyBle, spill, Nat.min_def]
  rfl

theorem xyCharge_eq (s i v k : Nat) : xyCharge s i v k = rGain s i v k := by
  simp only [xyCharge, xyBeq, xySpill_eq, rGain]
  rfl

theorem xyAdd_eq (s i v k : Nat) : xyAdd s i v k = rAdd s i v k := by
  simp only [xyAdd, xyBeq, xyCharge_eq]
  rfl

theorem xyRecord_eq (s a v k : Nat) : xyRecord s a v k = yRecord s a v k := by
  simp only [xyRecord, xyAdd_eq]
  rfl

theorem xyPair_eq (s a v k : Nat) : xyPair s a v k = yGain s a v k := by
  simp only [xyPair, xyAdd_eq, xyCharge_eq]
  rfl

theorem xyGain_eq (q : XYState) (a v k : Nat) :
    xyGain q.rx q.ry a v k = q.gain a v k := by
  simp only [xyGain, xyPair_eq]
  rfl

theorem xyCost_eq (q : XYState) (c : Nat) :
    xyCost q.sy.u q.sy.e q.sy.n q.sy.b q.e c = q.cost c := by
  simp only [xyCost, xyBle, XYState.cost, Nat.max_def]
  rfl

theorem xyPivot_eq (q : XYState) (a k : Nat) :
    xyPivot q.rx a k = q.pivot a k := by
  simp only [xyPivot, xyBeq]
  rfl

theorem xyLo_eq (q : XYState) (a k B : Nat) :
    xyLo q.rx a k B = q.windowLo a k B := by
  simp only [xyLo, xyPivot_eq, xyBle, xyBeq, XYState.windowLo, Nat.lt_iff_add_one_le]
  rfl

theorem xyMax_eq (q : XYState) (a k B : Nat) :
    xyMax q.rx a k B = q.windowMax a k B := by
  simp only [xyMax, xyPivot_eq, xyBle, xyBeq, XYState.windowMax, Nat.lt_iff_add_one_le]
  rfl

theorem xyPut_eq (s : Frame) (f : Walk) (i k : Nat) :
    s.run (xyPut f i k) = (s.yTake i k).run f := by
  unfold Frame.run xyPut Frame.yTake
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight s.p i)) 0 with
  | false =>
    have hit : s.p.testBit i = true := by
      unfold Nat.testBit
      exact bne_iff_ne.mpr (Nat.ne_of_beq_eq_false h)
    rw [if_pos hit]
  | true =>
    have miss : s.p.testBit i ≠ true := by
      unfold Nat.testBit
      exact fun hz => bne_iff_ne.mp hz (Nat.eq_of_beq_eq_true h)
    rw [if_neg miss]
    rfl

theorem xyMove_eq (q : XYState) (f : XYWalk) (a v k : Nat) :
    q.run (xyMove f a v k) = (q.step a v k).run f := by
  let g : Walk := fun p r u e n b =>
    f p r u e n b (xyRecord q.rx a v k) (xyRecord q.ry v a k)
      (Nat.add q.e (xyGain q.rx q.ry a v k))
  change q.sy.run (xyPut (xyPut g ((v+k)%144) k) v k) = _
  rw [xyPut_eq, xyPut_eq]
  dsimp only [Frame.run, g]
  rw [xyRecord_eq, xyRecord_eq, xyGain_eq]
  rfl

end
end StickSearch

-- XYSearch
namespace StickSearch
noncomputable section
open Finset

def xMask (code k : Nat) : Nat :=
  Nat.land (Nat.shiftRight code (Nat.mul k 144)) allBits

def xAllowed (code lo k : Nat) (x : ℕ → Site) : Prop :=
  ∀ j, lo ≤ j → j ≤ k → (xMask code j).testBit (x j).val = true

-- The last level still has to rule out a completion at cost ≤ 938.
def xyBase (c : Nat) : XYWalk := fun _ _ u e n b _ _ extra =>
  Nat.ble 939 (xyCost u e n b extra c)

def newY (p j : Nat) : Nat :=
  Bool.rec 0 1 (Nat.beq (Nat.land 1 (Nat.shiftRight p j)) 0)

def inDays (u e n b extra c k r : Nat) : Nat :=
  Nat.add (Nat.add extra c)
    (Nat.add (Nat.add b (Nat.mul k r)) (bill 45 u e (Nat.add n r)))

def nowDue (p u e n b extra c v k : Nat) : Nat :=
  let r := Nat.add (newY p v) (newY p (Nat.mod (Nat.add v k) 144))
  Bool.rec (Bool.rec (inDays u e n b extra c k 2) (inDays u e n b extra c k 1)
    (Nat.beq r 1)) 0 (Nat.beq r 0)

def xyBranch (f : XYWalk) (a v k B c : Nat) : XYWalk := fun p r u e n b rx ry extra =>
  let fee := nowDue p u e n b extra c v k
  let g := xyGain rx ry a v k
  Bool.rec true (xyMove f a v k p r u e n b rx ry extra)
    (Bool.and (Nat.ble fee 938) (Bool.and (Nat.ble g B) (Nat.ble (Nat.add fee g) 938)))

-- Starting at an arbitrary integer allows a cyclic window to be split.
def xyLoop (f : Nat → Bool) (count : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ more t => Bool.rec false (more (Nat.add t 1)) (f (Nat.mod t 144))) count

def xySlice (f : XYWalk) (a k B c start count : Nat) : XYWalk :=
  fun p r u e n b rx ry extra =>
    xyLoop (fun v => xyBranch f a v k B c p r u e n b rx ry extra) count start

def xyWindow (f : XYWalk) (a k B c : Nat) : XYWalk := fun p r u e n b rx ry extra =>
  xySlice f a k B c (xyLo rx a k B) (Nat.add (xyMax rx a k B) 1) p r u e n b rx ry extra

def xyLayer (f : XYWalk) (mask c k : Nat) : XYWalk := fun p r u e n b rx ry extra =>
  let t := xyCost u e n b extra c
  Bool.rec true
    (visit (fun a => xyWindow f a k (Nat.sub 938 t) c p r u e n b rx ry extra) 144 mask)
    (Nat.ble t 938)

def xySearch (code c lo fuel : Nat) : XYWalk :=
  Nat.rec (motive := fun _ => XYWalk) (xyBase c)
    (fun i more =>
      let k := Nat.add lo i
      xyLayer more (xMask code k) c k) fuel

theorem xMask_fits (code k : ℕ) : Fits 144 (xMask code k) := by
  intro i hi
  rw [xMask, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact (bitAll i).mp hi.2

theorem xAllowed.down {code lo k : ℕ} {x : ℕ → Site} (h : xAllowed code lo k x) :
    xAllowed code lo (k-1) x := by
  exact fun j hl hk => h j hl (hk.trans (Nat.sub_le _ _))

theorem xySearch_zero (code c lo : ℕ) : xySearch code c lo 0 = xyBase c := rfl

theorem xySearch_succ (code c lo i : ℕ) :
    xySearch code c lo (i+1) =
      xyLayer (xySearch code c lo i) (xMask code (lo+i)) c (lo+i) := rfl

theorem xyBase_ok {q : XYState} {c : ℕ} (h : q.run (xyBase c) = true) :
    939 ≤ q.cost c := by
  rw [← xyCost_eq]
  exact Nat.le_of_ble_eq_true h

theorem newY_eq (s : Frame) (i : ℕ) : newY s.p i = s.yNew i := by
  unfold Frame.yNew newY
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight s.p i)) 0 with
  | false =>
    have hit : s.p.testBit i = true := by
      unfold Nat.testBit
      exact bne_iff_ne.mpr (Nat.ne_of_beq_eq_false h)
    rw [if_pos hit]
  | true =>
    have miss : s.p.testBit i ≠ true := by
      unfold Nat.testBit
      exact fun hz => bne_iff_ne.mp hz (Nat.eq_of_beq_eq_true h)
    rw [if_neg miss]

def XYState.due (q : XYState) (c v k : ℕ) : ℕ :=
  nowDue q.sy.p q.sy.u q.sy.e q.sy.n q.sy.b q.e c v k

theorem PrefixXY.new_charge {x y : ℕ → Site} {q : XYState} {k c : ℕ}
    (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47) :
    q.due c (y k).val k + q.gain (x k).val (y k).val k ≤ 938 := by
  have hc := hs.cap
  rw [card_board x y,card_board y x] at hc
  have hx := hs.bound
  have hy := hs.py.daysLower hk
  have he : q.e + q.gain (x k).val (y k).val k ≤
      (∑ u, slack x y u) + ∑ u, slack y x u := (hs.step hk).extra_le
  have n2 (i : ℕ) : q.sy.yNew i ≤ 1 := by unfold Frame.yNew; split <;> decide
  have le : q.sy.yDays (y k).val k ≤ 2 := Nat.add_le_add (n2 _) (n2 _)
  unfold XYState.due nowDue
  dsimp only
  have hn : Nat.add (newY q.sy.p (y k).val)
      (newY q.sy.p (Nat.mod (Nat.add (y k).val k) 144)) = q.sy.yDays (y k).val k := by
    rw [newY_eq,newY_eq]; rfl
  rw [hn]
  interval_cases h : q.sy.yDays (y k).val k
  · change 0 + _ ≤ 938
    omega
  · change q.e+c+(q.sy.b+k*1+bill 45 q.sy.u q.sy.e (q.sy.n+1)) + _ ≤ 938
    omega
  · change q.e+c+(q.sy.b+k*2+bill 45 q.sy.u q.sy.e (q.sy.n+2)) + _ ≤ 938
    omega

theorem xyBranch_ok {q : XYState} {f : XYWalk} {a v k B c : ℕ}
    (h : q.run (xyBranch f a v k B c) = true) (hg : q.gain a v k ≤ B)
    (hc : q.due c v k + q.gain a v k ≤ 938) :
    (q.step a v k).run f = true := by
  change Bool.rec (motive := fun _ => Bool) true (q.run (xyMove f a v k))
    (Nat.ble (q.due c v k) 938 && (Nat.ble (xyGain q.rx q.ry a v k) B &&
    Nat.ble (q.due c v k + xyGain q.rx q.ry a v k) 938)) = true at h
  have hd : q.due c v k ≤ 938 := by omega
  rw [xyGain_eq, Nat.ble_eq_true_of_le hg,Nat.ble_eq_true_of_le hd,
      Nat.ble_eq_true_of_le hc,xyMove_eq] at h
  exact h

theorem xyLoop_ok {f : Nat → Bool} {count start : ℕ} (h : xyLoop f count start = true) :
    ∀ j < count, f ((start + j) % 144) = true := by
  induction count generalizing start with
  | zero => exact fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  | succ count ih =>
    change Bool.rec (motive := fun _ => Bool) false (xyLoop f count (start+1))
      (f (start % 144)) = true at h
    cases he : f (start % 144) with
    | false => rw [he] at h; contradiction
    | true =>
      rw [he] at h
      intro j hj
      cases j with
      | zero => exact he
      | succ i =>
        rw [show start + i.succ = start + 1 + i by omega]
        exact ih h i (Nat.lt_of_succ_lt_succ hj)

theorem xySlice_ok {q : XYState} {f : XYWalk} {a k B c start count : ℕ}
    (h : q.run (xySlice f a k B c start count) = true) (j : ℕ) (hj : j < count) :
    q.run (xyBranch f a ((start+j)%144) k B c) = true := by
  change xyLoop (fun v => q.run (xyBranch f a v k B c)) count start = true at h
  exact xyLoop_ok h j hj

theorem xyWindow_ok {q : XYState} {f : XYWalk} {a k B c : ℕ}
    (h : q.run (xyWindow f a k B c) = true) (j : ℕ) (hj : j ≤ q.windowMax a k B) :
    q.run (xyBranch f a ((q.windowLo a k B + j)%144) k B c) = true := by
  change q.run (xySlice f a k B c (xyLo q.rx a k B) (xyMax q.rx a k B + 1)) = true at h
  rw [xyLo_eq, xyMax_eq] at h
  exact xySlice_ok h j (Nat.lt_succ_of_le hj)

theorem xyLayer_ok {q : XYState} {f : XYWalk} {mask c k : ℕ}
    (hm : Fits 144 mask) (h : q.run (xyLayer f mask c k) = true) (hc : q.cost c ≤ 938) :
    ∀ a, mask.testBit a = true → q.run (xyWindow f a k (q.budget c) c) = true := by
  let t := xyCost q.sy.u q.sy.e q.sy.n q.sy.b q.e c
  change Bool.rec (motive := fun _ => Bool) true
    (visit (fun a => q.run (xyWindow f a k (938-t) c)) 144 mask)
    (Nat.ble t 938) = true at h
  rw [show t = q.cost c from xyCost_eq q c, Nat.ble_eq_true_of_le hc] at h
  exact visit_ok (f := fun a => q.run (xyWindow f a k (q.budget c) c)) (l := 144) hm h

namespace PrefixXY

variable {x y : ℕ → Site} {c k : ℕ} {q : XYState} {f : XYWalk}

theorem passWindow (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47)
    (h : q.run (xyWindow f (x k).val k (q.budget c) c) = true) :
    (q.step (x k).val (y k).val k).run f = true := by
  obtain ⟨j,hj,hy⟩ := hs.window hk
  have hb := xyWindow_ok h j hj
  rw [← hy] at hb
  exact xyBranch_ok hb (hs.gain_le hk) (hs.new_charge hk)

theorem passLayer (hs : PrefixXY x y c k q) (hk : k ∈ Icc 1 47)
    {mask : ℕ} (hm : Fits 144 mask) (hx : mask.testBit (x k).val = true)
    (h : q.run (xyLayer f mask c k) = true) :
    PrefixXY x y c (k-1) (q.step (x k).val (y k).val k) ∧
      (q.step (x k).val (y k).val k).run f = true :=
  ⟨hs.step hk, hs.passWindow hk (xyLayer_ok hm h hs.cost_le _ hx)⟩

end PrefixXY

theorem xySearch_ok {x y : ℕ → Site} {code c lo fuel k : ℕ} {q : XYState}
    (he : k+1 = lo+fuel) (hk : k ≤ 46) (hl : 1 ≤ lo)
    (hs : PrefixXY x y c k q) (ha : xAllowed code lo k x)
    (h : q.run (xySearch code c lo fuel) = true) : False := by
  induction fuel generalizing k q with
  | zero =>
    rw [xySearch_zero] at h
    exact Nat.not_succ_le_self 938 ((xyBase_ok h).trans hs.cost_le)
  | succ i ih =>
    have heq : lo+i = k := by omega
    rw [xySearch_succ, heq] at h
    obtain ⟨hs',h'⟩ := hs.passLayer (mem_Icc.mpr (by omega)) (xMask_fits code k)
      (ha k (by omega) le_rfl) h
    exact ih (by omega) (by omega) hs' ha.down h'

theorem xySearch_root {x y : ℕ → Site} {code c : ℕ}
    (hx : x 47 = 0) (hy : y 47 = 0) (ha : xAllowed code 19 46 x)
    (hb : c ≤ ∑ u, high x u) (ho : (∑ u, high x u) ≤ ∑ u, high y u)
    (h : (XYState.empty.step 0 0 47).run (xySearch code c 19 28) = true) :
    939 ≤ (board x y).card + (board y x).card := by
  by_contra hn
  have hs := PrefixXY.start hb ho (by omega)
  have hs' := hs.step (mem_Icc.mpr (by omega))
  rw [hx, hy, ZMod.val_zero] at hs'
  exact xySearch_ok (code := code) (c := c) (lo := 19) (fuel := 28) (k := 46)
    (q := XYState.empty.step 0 0 47) rfl (by decide) (by decide) hs' ha h

end
end StickSearch

-- Codes
namespace StickSearch
noncomputable section
def codeXY0 : Nat := 0x4000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000041000000000000000000000000000000000041000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000c00000000000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY1 : Nat := 0x4000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000000400000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000400000000000000000000000000000000000400000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000001000001000000000000000000000000000001000000000000000000000000000000000000000004000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY3 : Nat := 0x4000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000400000000000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000400004000000000000000000000000000000c00010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY4 : Nat := 0x4000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000002000004000000000000000000000000000002000000000000000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY5 : Nat := 0x4000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000000000000000000100000000200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000800000000200000000000000000000000000000000000000000000000000000000000000001000000200000000000000000000000000000000000000000000000000000000000000004000000200000000000000000000000000000000000000000000000000000000000000010000000200000000000000000000000000000000000000000000000000000000000000040000000200000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000000801000000000000000000000000000000000004000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY6 : Nat := 0x8000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000010000000000000000000000000000000000008800000000000000000000000000000000010000000000000000000000000000000000008000000000000000000000000000000000010000000000000000000000000000000000008000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000002000000000000000000000000000000000004000008000000000000000000000000000002000008000000000000000000000000000004000000000000000000000000000000000002000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY7 : Nat := 0x8000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY8 : Nat := 0x8000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY9 : Nat := 0x8000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000001000000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000000100000000000000000000000000000000000800000000000000000000000000000000004000000000000000000000000000000000000800000000000000000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000200100000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000040000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY11 : Nat := 0x8000000000000000000000000000000000008000000000000000000000000000000000008000000000000000000000000000000000008000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000008000000000000000000000000000000000008000000000000000000000000000000000008000000000000000000000000000000000008000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000000001000000000000000000000000000002000000000000000000000000000000000002000000000000000000000000000000000002000008000000000000000000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def codeXY12 : Nat := 0x10000000000000000000000000000000000020000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000000010000000000000000000000000000000000020001000000000000000000000000000001000000000000000000000000000000000000000010000000000000000000000000000004000020000000000000000000000000000001000010000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def atXY (code c : Nat) : Bool := (XYState.empty.step 0 0 47).run (xySearch code c 19 28)
end
end StickSearch

-- PairHeavyBase
namespace StickSearch
noncomputable section
open Finset

-- A certificate for a half-open subinterval of Y at level k. The calls
-- below that level still use every X permitted by the original code.
def XYNo (code c k : ℕ) (q : XYState) (l r : ℕ) : Prop :=
  ∀ x y, PrefixXY x y c k q → xAllowed code 19 k x →
    l ≤ (y k).val → (y k).val < r → False

def xyPart (code c k : Nat) (q : XYState) (a l r : Nat) : Bool :=
  q.run (xySlice (xySearch code c 19 (Nat.sub k 19)) a k (q.budget c) c l (Nat.sub r l))

namespace XYNo

variable {code c k a l m r : ℕ} {q : XYState}

theorem join (h₁ : XYNo code c k q l m) (h₂ : XYNo code c k q m r) :
    XYNo code c k q l r := by
  intro x y hs ha hl hr
  exact (lt_or_ge (y k).val m).elim (h₁ x y hs ha hl) (fun ht => h₂ x y hs ha ht hr)

private theorem onlyX {x : ℕ → Site} (ha : xAllowed code 19 k x)
    (hk : 19 ≤ k) (hm : xMask code k = 2^a) : (x k).val = a := by
  have h := ha k hk le_rfl
  rw [hm, Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact h.symm

theorem part (hk : 19 ≤ k ∧ k ≤ 46) (hm : xMask code k = 2^a)
    (h : xyPart code c k q a l r = true) : XYNo code c k q l r := by
  intro x y hs ha hl hr
  have he := onlyX ha hk.1 hm
  have hk' : k ∈ Icc 1 47 := mem_Icc.mpr (by omega)
  unfold xyPart at h
  have ht := xySlice_ok h ((y k).val - l) (by change _ < r-l; omega)
  change q.run (xyBranch _ a ((l + ((y k).val - l)) % 144) k _ c) = true at ht
  rw [← he, Nat.add_sub_of_le hl, Nat.mod_eq_of_lt (val144 (y k))] at ht
  have hstep := xyBranch_ok ht (hs.gain_le hk') (hs.new_charge hk')
  exact xySearch_ok (fuel := k-19) (lo := 19) (k := k-1) (by omega) (by omega)
    (by decide) (hs.step hk') ha.down hstep

-- To split a singleton interval one level deeper, transfer the exact
-- prefix invariant to that child and require its entire Y interval.
theorem child (hk : 19 ≤ k ∧ k ≤ 46) (hm : xMask code k = 2^a)
    (h : XYNo code c (k-1) (q.step a l k) 0 144) : XYNo code c k q l (l+1) := by
  intro x y hs ha hl hr
  have hy : (y k).val = l := by omega
  have ht := hs.step (mem_Icc.mpr (by omega))
  rw [onlyX ha hk.1 hm, hy] at ht
  exact h x y ht ha.down (Nat.zero_le _) (val144 _)

theorem root {x y : ℕ → Site} (h : XYNo code c 46 (XYState.empty.step 0 0 47) 0 144)
    (hx : x 47 = 0) (hy : y 47 = 0) (ha : xAllowed code 19 46 x)
    (hb : c ≤ ∑ u, high x u) (ho : (∑ u, high x u) ≤ ∑ u, high y u) :
    939 ≤ (board x y).card + (board y x).card := by
  by_contra hn
  have hs := (PrefixXY.start hb ho (by omega)).step (mem_Icc.mpr (by omega))
  rw [hx, hy, ZMod.val_zero] at hs
  exact h x y hs ha (Nat.zero_le _) (val144 _)

end XYNo
end
end StickSearch

-- PairHeavy01
namespace StickSearch
noncomputable section
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_0_L0R2 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 0 46).step 2 0 45) 0 2 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_0_L2R3 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 0 46).step 2 0 45) 2 3 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_0_L3R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 0 46).step 2 0 45) 3 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_0_L0R1 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 0 46) 0 1 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_0_0_L0R2 (XYNo.join xyH0_0_0_L2R3 xyH0_0_0_L3R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_1_L0R1 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 0 46).step 2 1 45) 0 1 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_1_L1R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 0 46).step 2 1 45) 1 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_0_L1R2 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 0 46) 1 2 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_0_1_L0R1 xyH0_0_1_L1R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_0_L2R144 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 0 46) 2 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_L0R1 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 0 1 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_0_L0R1 (XYNo.join xyH0_0_L1R2 xyH0_0_L2R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_L0R1 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 1 46) 0 1 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_1_L0R3 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 1 46).step 2 1 45) 0 3 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_1_L3R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 1 46).step 2 1 45) 3 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_1_L1R2 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 1 46) 1 2 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_1_1_L0R3 xyH0_1_1_L3R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_2_L0R1 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 1 46).step 2 2 45) 0 1 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_2_L1R2 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 1 46).step 2 2 45) 1 2 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_2_L2R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 1 46).step 2 2 45) 2 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_1_L2R3 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 1 46) 2 3 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_1_2_L0R1 (XYNo.join xyH0_1_2_L1R2 xyH0_1_2_L2R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_1_L3R144 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 1 46) 3 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_L1R2 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 1 2 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join (XYNo.join xyH0_1_L0R1 xyH0_1_L1R2) (XYNo.join xyH0_1_L2R3 xyH0_1_L3R144))

theorem xyH0_L0R2 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 0 2 :=
  (XYNo.join xyH0_L0R1 xyH0_L1R2)

end
end StickSearch

-- PairHeavy23
namespace StickSearch
noncomputable section
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_L0R2 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 2 46) 0 2 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_L0R4 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45) 0 4 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_L0R4 : XYNo codeXY0 467 43 ((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44) 0 4 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_L0R6 : XYNo codeXY0 467 42 (((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43) 0 6 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_L0R6 : XYNo codeXY0 467 41 ((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42) 0 6 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_L0R2 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39) 0 2 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_L0R2 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38) 0 2 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_2_L0R4 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37) 0 4 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_2_4_L0R4 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37).step 4 4 36) 0 4 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_2_4_L4R5 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37).step 4 4 36) 4 5 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_2_4_L5R144 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37).step 4 4 36) 5 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_6_0_0_2_2_L4R5 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37) 4 5 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_2_4_L0R4 (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_2_4_L4R5 xyH0_2_2_4_4_6_6_0_0_2_2_4_L5R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_2_L5R144 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38).step 2 2 37) 5 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_6_0_0_2_L2R3 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38) 2 3 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_2_L0R4 (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_2_L4R5 xyH0_2_2_4_4_6_6_0_0_2_2_L5R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_2_L3R144 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39).step 2 2 38) 3 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_6_0_0_L2R3 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39) 2 3 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_L0R2 (XYNo.join xyH0_2_2_4_4_6_6_0_0_2_L2R3 xyH0_2_2_4_4_6_6_0_0_2_L3R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_0_L3R144 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40).step 0 0 39) 3 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_6_0_L0R1 : XYNo codeXY0 467 39 ((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40) 0 1 :=
  XYNo.child (a := 0) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_0_0_L0R2 (XYNo.join xyH0_2_2_4_4_6_6_0_0_L2R3 xyH0_2_2_4_4_6_6_0_0_L3R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_0_L1R144 : XYNo codeXY0 467 39 ((((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41).step 0 0 40) 1 144 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_6_L0R1 : XYNo codeXY0 467 40 (((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41) 0 1 :=
  XYNo.child (a := 0) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_0_L0R1 xyH0_2_2_4_4_6_6_0_L1R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_6_L1R144 : XYNo codeXY0 467 40 (((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42).step 6 6 41) 1 144 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_6_L6R7 : XYNo codeXY0 467 41 ((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42) 6 7 :=
  XYNo.child (a := 6) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_6_L0R1 xyH0_2_2_4_4_6_6_L1R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_6_L7R144 : XYNo codeXY0 467 41 ((((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43).step 6 6 42) 7 144 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_4_L6R7 : XYNo codeXY0 467 42 (((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43) 6 7 :=
  XYNo.child (a := 6) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_6_L0R6 (XYNo.join xyH0_2_2_4_4_6_L6R7 xyH0_2_2_4_4_6_L7R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_4_L7R144 : XYNo codeXY0 467 42 (((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44).step 4 4 43) 7 144 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_4_L4R5 : XYNo codeXY0 467 43 ((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44) 4 5 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_4_L0R6 (XYNo.join xyH0_2_2_4_4_L6R7 xyH0_2_2_4_4_L7R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_4_L5R144 : XYNo codeXY0 467 43 ((((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45).step 4 4 44) 5 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_2_L4R5 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45) 4 5 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_4_L0R4 (XYNo.join xyH0_2_2_4_L4R5 xyH0_2_2_4_L5R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_2_L5R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 2 46).step 2 2 45) 5 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_2_L2R3 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 2 46) 2 3 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_2_2_L0R4 (XYNo.join xyH0_2_2_L4R5 xyH0_2_2_L5R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_2_L3R144 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 2 46) 3 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_L2R3 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 2 3 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_2_L0R2 (XYNo.join xyH0_2_L2R3 xyH0_2_L3R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_L3R72 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 3 72 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_L72R143 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 72 143 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_L0R143 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45) 0 143 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_L0R143 : XYNo codeXY0 467 42 (((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43) 0 143 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_L0R7 : XYNo codeXY0 467 40 (((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41) 0 7 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_L0R8 : XYNo codeXY0 467 39 ((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40) 0 8 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_L0R7 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39) 0 7 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_L0R8 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38) 0 8 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_8_L0R7 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37) 0 7 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_8_7_L0R8 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37).step 4 7 36) 0 8 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_8_7_L8R9 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37).step 4 7 36) 8 9 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_8_7_L9R144 : XYNo codeXY0 467 35 ((((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37).step 4 7 36) 9 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_0_7_8_7_8_L7R8 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37) 7 8 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_8_7_L0R8 (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_8_7_L8R9 xyH0_143_0_143_0_143_0_7_8_7_8_7_L9R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_8_L8R144 : XYNo codeXY0 467 36 (((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38).step 2 8 37) 8 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_0_7_8_7_L8R9 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38) 8 9 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_8_L0R7 (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_8_L7R8 xyH0_143_0_143_0_143_0_7_8_7_8_L8R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_7_L9R144 : XYNo codeXY0 467 37 ((((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39).step 2 7 38) 9 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_0_7_8_L7R8 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39) 7 8 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_L0R8 (XYNo.join xyH0_143_0_143_0_143_0_7_8_7_L8R9 xyH0_143_0_143_0_143_0_7_8_7_L9R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_8_L8R144 : XYNo codeXY0 467 38 (((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40).step 0 8 39) 8 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_0_7_L8R9 : XYNo codeXY0 467 39 ((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40) 8 9 :=
  XYNo.child (a := 0) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_7_8_L0R7 (XYNo.join xyH0_143_0_143_0_143_0_7_8_L7R8 xyH0_143_0_143_0_143_0_7_8_L8R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_7_L9R144 : XYNo codeXY0 467 39 ((((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41).step 0 7 40) 9 144 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_0_L7R8 : XYNo codeXY0 467 40 (((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41) 7 8 :=
  XYNo.child (a := 0) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_7_L0R8 (XYNo.join xyH0_143_0_143_0_143_0_7_L8R9 xyH0_143_0_143_0_143_0_7_L9R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_0_L8R144 : XYNo codeXY0 467 40 (((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42).step 6 0 41) 8 144 :=
  XYNo.part (a := 0) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_143_L0R1 : XYNo codeXY0 467 41 ((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42) 0 1 :=
  XYNo.child (a := 6) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_0_L0R7 (XYNo.join xyH0_143_0_143_0_143_0_L7R8 xyH0_143_0_143_0_143_0_L8R144))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_0_143_L1R144 : XYNo codeXY0 467 41 ((((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43).step 6 143 42) 1 144 :=
  XYNo.part (a := 6) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_143_0_L143R144 : XYNo codeXY0 467 42 (((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44).step 4 0 43) 143 144 :=
  XYNo.child (a := 6) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_143_L0R1 xyH0_143_0_143_0_143_L1R144)

theorem xyH0_143_0_143_L0R1 : XYNo codeXY0 467 43 ((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44) 0 1 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_0_L0R143 xyH0_143_0_143_0_L143R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_0_143_L1R144 : XYNo codeXY0 467 43 ((((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45).step 4 143 44) 1 144 :=
  XYNo.part (a := 4) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_143_0_L143R144 : XYNo codeXY0 467 44 (((XYState.empty.step 0 0 47).step 2 143 46).step 2 0 45) 143 144 :=
  XYNo.child (a := 4) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_143_L0R1 xyH0_143_0_143_L1R144)

theorem xyH0_143_L0R1 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 143 46) 0 1 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_143_0_L0R143 xyH0_143_0_L143R144)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH0_143_L1R144 : XYNo codeXY0 467 45 ((XYState.empty.step 0 0 47).step 2 143 46) 1 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem xyH0_L143R144 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 143 144 :=
  XYNo.child (a := 2) (by decide) (by decide +kernel) (XYNo.join xyH0_143_L0R1 xyH0_143_L1R144)

theorem xyH0_L2R144 : XYNo codeXY0 467 46 (XYState.empty.step 0 0 47) 2 144 :=
  (XYNo.join (XYNo.join xyH0_L2R3 xyH0_L3R72) (XYNo.join xyH0_L72R143 xyH0_L143R144))

end
end StickSearch

-- PairHeavy567
namespace StickSearch
noncomputable section
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH5_L0R3 : XYNo codeXY5 469 46 (XYState.empty.step 0 0 47) 0 3 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH5_L3R144 : XYNo codeXY5 469 46 (XYState.empty.step 0 0 47) 3 144 :=
  XYNo.part (a := 2) (by decide) (by decide +kernel) (by decide +kernel)

theorem projectXY5 {x y : ℕ → Site} (hx : x 47 = 0) (hy : y 47 = 0)
    (ha : xAllowed codeXY5 19 46 x) (hb : 469 ≤ ∑ u, high x u)
    (ho : (∑ u, high x u) ≤ ∑ u, high y u) :
    939 ≤ (board x y).card + (board y x).card :=
  XYNo.root (XYNo.join xyH5_L0R3 xyH5_L3R144) hx hy ha hb ho

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L0R1 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 0 1 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L1R3 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 1 3 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L3R4 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 3 4 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L4R72 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 4 72 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L72R142 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 72 142 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L142R143 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 142 143 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH6_L143R144 : XYNo codeXY6 467 46 (XYState.empty.step 0 0 47) 143 144 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

theorem projectXY6 {x y : ℕ → Site} (hx : x 47 = 0) (hy : y 47 = 0)
    (ha : xAllowed codeXY6 19 46 x) (hb : 467 ≤ ∑ u, high x u)
    (ho : (∑ u, high x u) ≤ ∑ u, high y u) :
    939 ≤ (board x y).card + (board y x).card :=
  XYNo.root (XYNo.join (XYNo.join xyH6_L0R1 (XYNo.join xyH6_L1R3 xyH6_L3R4)) (XYNo.join (XYNo.join xyH6_L4R72 xyH6_L72R142) (XYNo.join xyH6_L142R143 xyH6_L143R144))) hx hy ha hb ho

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH7_L0R72 : XYNo codeXY7 468 46 (XYState.empty.step 0 0 47) 0 72 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem xyH7_L72R144 : XYNo codeXY7 468 46 (XYState.empty.step 0 0 47) 72 144 :=
  XYNo.part (a := 3) (by decide) (by decide +kernel) (by decide +kernel)

theorem projectXY7 {x y : ℕ → Site} (hx : x 47 = 0) (hy : y 47 = 0)
    (ha : xAllowed codeXY7 19 46 x) (hb : 468 ≤ ∑ u, high x u)
    (ho : (∑ u, high x u) ≤ ∑ u, high y u) :
    939 ≤ (board x y).card + (board y x).card :=
  XYNo.root (XYNo.join xyH7_L0R72 xyH7_L72R144) hx hy ha hb ho

end
end StickSearch

-- PairHeavy
namespace StickSearch
noncomputable section
open Finset

theorem projectXY0 {x y : ℕ → Site} (hx : x 47 = 0) (hy : y 47 = 0)
    (ha : xAllowed codeXY0 19 46 x) (hb : 467 ≤ ∑ u, high x u)
    (ho : (∑ u, high x u) ≤ ∑ u, high y u) :
    939 ≤ (board x y).card + (board y x).card :=
  XYNo.root (XYNo.join xyH0_L0R2 xyH0_L2R144) hx hy ha hb ho

end
end StickSearch

-- PairLight
namespace StickSearch
noncomputable section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY1 : atXY codeXY1 469 = true := by decide +kernel


set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY3 : atXY codeXY3 469 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY4 : atXY codeXY4 469 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY8 : atXY codeXY8 469 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY9 : atXY codeXY9 469 = true := by decide +kernel


set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY11 : atXY codeXY11 469 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem checkedXY12 : atXY codeXY12 469 = true := by decide +kernel

end
end StickSearch

-- FSharp
namespace StickSearch
noncomputable section
open Finset

namespace SharpDP

-- Price tables for n(14) ≤ 13 and n(7) ≤ 17 respectively. Each row
-- has thirteen 11-bit values indexed by 0..5, 6, 7, ..., 16, ≥17.
private def tableA : Nat := 0xb2f64ec9d9388305a0b40d81b02604c068075e2ba574ae90e20841081102202c0580700aacd55aab55617c0a81500e01c018030020053aa6d4da9b426809011ff3fe7faff5febfba3745e8bd1783aff9ff3f97f2fe5fcbf57e93f27c4f89f1051fc3f87e8fd1f83ef7dafaa6ecd99b336605bf27e4fa9f4be77c8f81f04be9752ea5d4027cef95f03dd7b2f65e9bd393f26e4dc9b7e8f71ec3d17a2f2de4bc678d2023e47c8f8f99e63cb784f01debb9772ee630c5d8bb175ec3bc772ecdd7baf752ea5d4c4287d0fa1f3c5758e9dd239e738e65ccb9984707e0fc1f764e71cab9071ae25c4b8971301200400800e7dc3b836f8df1bb3766ecdd9f2be17c2f85c63726e2da1b43636c6d8db1bc6784f09e13796bad69aa3536a0d41a835074ee8dd1ba36c2d21a1b4067acf59eb3d67ae21c2384708d2599b2c658c9d93b2764ec9db4b656cad9598b1e62ac5588b11622c4588b4a68cd19a3319608bf97f2fb5f6bed7dafb656c9d93b27602ba973ae55cab9572ae55cac3184308610ba5682d0598b31662cc598b3176ae95d2ba568ab656cacd59ab3566acd59ace594b29652b4538a714d29a534a694d29a55eaad55aab52ea0941281502a0540a81502a414628c5189e9342684d09a1342684d09a138a6d4da9b52ea4e4989312624c4989312625249c939272404688c1182304608c1182304668bd17a2f4468690a2144288510a21442885108210420819001f83f07e0fc1f83f07e0fa9f13e27c4f49e63b8770ee1dc3b8770ee1d63a4748e91cc398700e01c0380700e01c036e6ccd99b335e6bcd21a4348690d21a4348660ca194328648c9188310620c4188310620bc9752ea5d4ba9752d85b0b616c2d85b0b615c2b2564ac9592b2540a81502a0540a815027e4f49e93d27a4f49a1342684d09a13426848890921242484909182304608c1182304608290520a414829051f83f07e0fc1f83f07e0e81d03a0740e81d0380700e01c0380700e019632c658cb19632c620c4188310620c41882b8570ae15c2b8570a81502a0540a81502a048891122244488911182304608c118230460740e81d03a0740e81c0380700e01c0380700ae15c2b8570ae15c2a0540a81502a0540a80e81d03a0740e81d0380700e01c0380700e00e81d03a0740e81d0380700e01c0380700e000000000000000000000000000000000000
private def tableB : Nat := 0x8c10be17c2084105a0b40d81b02604c0680715613c278330660841081102202c0580700a2541f83f04a0940a81500e01c018030020043f82f05e05c0b809011ff3fe7faff5febfb86903e07c04808ff9ff3f97f2fe5fcbf57e90a603c077faff5fc3f87e8fd1f83ef7dafaa0f3ff7fefd9fb3f27e4fa9f4be77c8f81f04137eefd5f7bef7cef95f03dd7b2f65e9bd3810fbdf5be37c4f71ec3d17a2f2de4bc678cff5f13dc7aef51e63cb784f01debb9772ee5f6bd579af19e33bc772ecdd7baf752ea5d4bdd786ef9dabb3758e9dd239e738e65ccb9979aec5d53a4740e71cab9071ae25c4b89712ee1cfb96726e35c3b836f8df1bb3766ecdd9d1b8d704df5bd3726e2da1b43636c6d8db1b8e6ecdb9b3b676bad69aa3536a0d41a83506f2d7dad35169ed21a1b4067acf59eb3d67ad91a4341676cdd99b2c658c9d93b2764ec9da5331650c958fb1e62ac5588b11622c4588b30634c3d87b07608bf97f2fb5f6bed7dafb62cc0d7b2f55deba973ae55cab9572ae55cabf173add5b4b5d682d0598b31662cc598b31712cb588afd5fab656cacd59ab3566acd59ac855eaad522a4538a714d29a534a694d29a55ca4d46a89512a0941281502a0540a81502a513ba744dc9b9342684d09a1342684d09a13d25b4b694d29a4e4989312624c4989312626047e8fd1c2384688c1182304608c11823048288d11a1d43a8690a2144288510a21442888903a07404809001f83f07e0fc1f83f07e1019eb3d679cf39e63b8770ee1dc3b8770ee1e439e73ce61cc398700e01c0380700e01c038a6ccd99b13626c4d21a4348690d21a4348698cb99732c658cb188310620c4188310620c397b2f65ecbc9792d85b0b616c2d85b0b61682be57caf95c2b8540a81502a0540a815029250ca194327e4fc9a1342684d09a1342684a89392624c488911182304608c1182304608590b210420829051f83f07e0fc1f83f07e0ec1d83a8750e81d0380700e01c0380700e019a334660cc19632c620c4188310620c41882b8570ae15c2b8570a81502a0540a81502a048891122244488911182304608c118230460740e81d03a0740e81c0380700e01c0380700ae15c2b8570ae15c2a0540a81502a0540a80e81d03a0740e81d0380700e01c0380700e00e81d03a0740e81d0380700e01c0380700e000000000000000000000000000000000000
private def floors : Nat := 0x23445566677788889999aaaaa00000000000000000000000
private def energies : Nat := 0x5e883050127e8648e1ffe09c222e3d0d6543d099124c4c2994f125b5b18b926a591c6c478e59ffc086caa35be93da268169fee29640aae8abfd4b4b3ae48abd413043ac48b31edcca93b3488cf64b4576d310351fed5b035a98d766b5fdcd85db6282d8c736362d8dd36374

def start (m : Bool) : ℕ := Bool.rec 14 7 m
def limit (m : Bool) : ℕ := Bool.rec 13 17 m

private def allowed (m : Bool) (d n : ℕ) : Bool :=
  (Nat.ble 23 d || Nat.ble 11 n) &&
  (Nat.ble (d+1) (start m) || Nat.ble n (limit m))

private def raw (m : Bool) (d n : Nat) : Nat :=
  let values := Bool.rec tableA tableB m
  let j := min (n-5) 12
  Nat.land (Nat.shiftRight values (Nat.mul 11 (Nat.add (Nat.mul 13 d) j))) 2047

private def floorN (d : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight floors (Nat.mul 4 d)) 15

private def en (d : Nat) : Nat :=
  Nat.land (Nat.shiftRight energies (Nat.mul 18 d)) 262143

def price (m : Bool) (d n : ℕ) : ℕ := raw m d (min n 62)

private def allLT (N : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev => Bool.rec false prev (f i)) N

private theorem allLT_ok {N : ℕ} {f : ℕ → Bool} (h : allLT N f = true) :
    ∀ i < N, f i = true := by
  induction N with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ N ih =>
    change Bool.rec (motive := fun _ => Bool) false (allLT N f) (f N) = true at h
    cases he : f N with
    | false => rw [he] at h; contradiction
    | true =>
      rw [he] at h
      intro i hi
      by_cases e : i = N
      · exact e ▸ he
      · exact ih h i (by omega)

-- b = c-1. If the price inequality fails, b is at least the candidate
-- below. Replacing b by this candidate increases a = n-2b and hence
-- a(a-2), so it suffices to rule out the candidate at each (d,n).
private def candidate (m : Bool) (d n : ℕ) : ℕ :=
  (raw m (d-1) n + 3*n - raw m d n) / 5

private def possible (d n b : ℕ) : Bool :=
  let a := n - 2*b
  let r := a*(a-2)
  Nat.ble (2*(b+1)) n && Nat.ble (en d) (1947 * (2*n+r)) &&
    (Nat.ble d 23 || Nat.ble (4*(48-d)) (2*n+r)) &&
    Nat.ble (2*(48-d)) (n+r)

private def row (m : Bool) (d : ℕ) : Bool :=
  Nat.ble (en d) (weight d + en (d+1)) &&
    Nat.ble (raw m d 62) (raw m (d-1) 62 + 31) &&
    allLT 62 (fun n => Nat.ble (raw m d n) (raw m d (n+1)) &&
      !(allowed m d n && possible d n (candidate m d n)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked (m : Bool) : allLT 47 (fun i => row m (i+1)) = true := by
  cases m <;> decide +kernel

private theorem row_ok (m : Bool) {d : ℕ} (hd : d ∈ Icc 1 47) : row m d = true := by
  rw [mem_Icc] at hd
  have h := allLT_ok (checked m) (d-1) (by omega)
  rwa [Nat.sub_add_cancel hd.1] at h

private theorem cell (m : Bool) {d n : ℕ} (hd : d ∈ Icc 1 47) (hn : n < 62) :
    raw m d n ≤ raw m d (n+1) ∧
    (allowed m d n && possible d n (candidate m d n)) = false := by
  have h := row_ok m hd
  simp only [row, Bool.and_eq_true] at h
  have hh := allLT_ok h.2 n hn
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hh
  exact ⟨Nat.le_of_ble_eq_true hh.1, hh.2⟩

theorem zero (m : Bool) (n : ℕ) : price m 0 n = 0 := by
  have h : allLT 63 (fun t => Nat.beq (raw m 0 t) 0) = true := by cases m <;> decide +kernel
  exact Nat.eq_of_beq_eq_true (allLT_ok h (min n 62) (by omega))

theorem mono (m : Bool) {d : ℕ} (hd : d ∈ Icc 1 47) : Monotone (price m d) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold price
  by_cases hn : n < 62
  · rw [min_eq_left (by omega : n ≤ 62), min_eq_left (by omega : n+1 ≤ 62)]
    exact (cell m hd hn).1
  · rw [min_eq_right (by omega : 62 ≤ n), min_eq_right (by omega : 62 ≤ n+1)]

private theorem energy {d : ℕ} (hd : d ∈ Icc 1 47) :
    en d ≤ ∑ i ∈ Icc d 47, weight i := by
  suffices h : ∀ t j : ℕ, 1 ≤ j → j + t = 48 → en j ≤ ∑ i ∈ Icc j 47, weight i by
    rw [mem_Icc] at hd
    exact h (48-d) d hd.1 (by omega)
  intro t
  induction t with
  | zero =>
    intro j _ hj
    have : j = 48 := by omega
    subst j
    rw [show en 48 = 0 by decide +kernel]
    exact Nat.zero_le _
  | succ t ih =>
    intro j hj ej
    have hh := row_ok false (d := j) (mem_Icc.mpr (by omega))
    simp only [row, Bool.and_eq_true] at hh
    have he : en j ≤ weight j + en (j+1) :=
      Nat.le_of_ble_eq_true hh.1.1
    have heq : Icc j 47 = insert j (Icc (j+1) 47) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [heq, sum_insert (by simp)]
    exact he.trans (Nat.add_le_add_left (ih (j+1) (by omega) (by omega)) _)

private theorem feasible {d n c b : ℕ} (hd : d ∈ Icc 1 47) (hf : FNum d n c)
    (hb : b ≤ c-1) : possible d n b = true := by
  obtain ⟨hc, hn, hw, ht, hp⟩ := hf
  let a := n - 2*(c-1)
  let u := n - 2*b
  have ha : 2 ≤ a := by unfold a; omega
  have hu : a ≤ u := by unfold u a; omega
  have hmul : a*(a-2) ≤ u*(u-2) := Nat.mul_le_mul hu (Nat.sub_le_sub_right hu _)
  have h1 : a*(a-2) + a = a*(a-1) := by
    rw [← Nat.mul_succ, show (a-2).succ = a-1 by omega]
  have h2 : a*(a-1) + a = a*a := by
    rw [← Nat.mul_succ, show (a-1).succ = a by omega]
  have han : n = a + 2*(c-1) := by unfold a; omega
  have hs : a*a + 4*(c-1) ≤ 2*n + u*(u-2) := by omega
  have he : en d ≤ 1947 * (2*n + u*(u-2)) :=
    ((energy hd).trans hw).trans (Nat.mul_le_mul_left _ hs)
  have hi : Nat.ble d 23 = true ∨ Nat.ble (4*(48-d)) (2*n+u*(u-2)) = true := by
    by_cases hg : d ≤ 23
    · exact Or.inl (Nat.ble_eq_true_of_le hg)
    have hq : 48-d ≤ a*a/4 + (c-1) := ht (by omega)
    exact Or.inr (Nat.ble_eq_true_of_le (by omega))
  have hp' : 48-d ≤ a*(a-1)/2 + (c-1) := hp
  simp only [possible, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨Nat.ble_eq_true_of_le (show 2*(b+1) ≤ n by omega), Nat.ble_eq_true_of_le he⟩,
    hi⟩, Nat.ble_eq_true_of_le (show 2*(48-d) ≤ n+u*(u-2) by omega)⟩

private theorem step {m : Bool} {d n c : ℕ} (hd : d ∈ Icc 1 47) (hf : FNum d n c)
    (hg : allowed m d n = true) :
    price m d n + 5*c ≤ price m (d-1) n + 3*n := by
  have hc : 2*c ≤ n := hf.2.1
  unfold price
  by_cases hm : n < 62
  · rw [min_eq_left hm.le]
    by_contra hbad
    have hb : candidate m d n ≤ c-1 := by unfold candidate; omega
    have he := (cell m hd hm).2
    rw [hg, feasible hd hf hb] at he
    contradiction
  · rw [min_eq_right (by omega : 62 ≤ n)]
    have hh := row_ok m hd
    simp only [row, Bool.and_eq_true] at hh
    have hl : raw m d 62 ≤ raw m (d-1) 62 + 31 := Nat.le_of_ble_eq_true hh.1.2
    omega

variable {n c : ℕ → ℕ}

private theorem restrict {m : Bool} (ha : AntitoneOn n (Set.Icc 1 47))
    (h22 : 11 ≤ n 22) (hm : n (start m) ≤ limit m)
    {d : ℕ} (hd : d ∈ Icc 1 47) : allowed m d (n d) = true := by
  have hs : start m ∈ Set.Icc 1 47 := by cases m <;> decide
  rw [mem_Icc] at hd
  simp only [allowed, Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · by_cases h : 23 ≤ d
    · exact Or.inl (Nat.ble_eq_true_of_le h)
    exact Or.inr (Nat.ble_eq_true_of_le (h22.trans (ha hd (by decide) (by omega))))
  · by_cases h : d+1 ≤ start m
    · exact Or.inl (Nat.ble_eq_true_of_le h)
    exact Or.inr (Nat.ble_eq_true_of_le ((ha hs hd (by omega)).trans hm))

theorem bound (m : Bool) (h : ∀ d ∈ Icc 1 47, FNum d (n d) (c d))
    (ha : AntitoneOn n (Set.Icc 1 47)) (h22 : 11 ≤ n 22) (hm : n (start m) ≤ limit m) :
    1027 + 5 * (∑ d ∈ Icc 1 47, c d) ≤ 3 * (∑ d ∈ Icc 1 47, n d) := by
  have aux : ∀ j : ℕ, j ≤ 47 →
      price m j (n j) + 5 * (∑ d ∈ Icc 1 j, c d) ≤ 3 * (∑ d ∈ Icc 1 j, n d) := by
    intro j
    induction j with
    | zero => intro _; simp [zero]
    | succ j ih =>
      intro hj
      have hd : j+1 ∈ Icc 1 47 := mem_Icc.mpr (by omega)
      have hs := step hd (h _ hd) (restrict ha h22 hm hd)
      rw [Nat.add_sub_cancel] at hs
      have hp : price m j (n (j+1)) ≤ price m j (n j) := by
        by_cases hz : j = 0
        · rw [hz, zero, zero]
        · exact mono m (mem_Icc.mpr (by omega))
            (ha (Set.mem_Icc.mpr (by omega)) (Set.mem_Icc.mpr (by omega)) (by omega))
      have hi : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
        ext x
        simp only [mem_insert, mem_Icc]
        omega
      rw [hi, sum_insert (by simp), sum_insert (by simp)]
      have := ih (by omega)
      omega
  have h0 : price m 47 0 = 1027 := by cases m <;> decide +kernel
  have h1 := mono m (d := 47) (by decide) (Nat.zero_le (n 47))
  rw [h0] at h1
  exact (Nat.add_le_add_right h1 _).trans (aux 47 le_rfl)

-- If neither cutoff holds, count a minimum of 18,14,11 sites on
-- the three initial ranges. For d ≥ 23 the independent floor is
-- certified by testing b = 0 at every smaller n.
private def low (d : ℕ) : ℕ :=
  if d ≤ 7 then 18 else if d ≤ 14 then 14 else if d ≤ 22 then 11 else floorN d

private theorem floor_le {d : ℕ} (hd : d ∈ Icc 1 47) (hf : FNum d (n d) (c d)) :
    floorN d ≤ n d := by
  have h : allLT 47 (fun i => allLT (floorN (i+1)) (fun t => !(possible (i+1) t 0))) =
      true := by decide +kernel
  have h1 := (mem_Icc.mp hd).1
  have h2 := (mem_Icc.mp hd).2
  have hh := allLT_ok h (d-1) (by omega)
  rw [Nat.sub_add_cancel h1] at hh
  by_contra! hn
  have hu := allLT_ok hh (n d) hn
  rw [feasible hd hf (Nat.zero_le _)] at hu
  contradiction

theorem excess (h : ∀ d ∈ Icc 1 47, FNum d (n d) (c d))
    (ha : AntitoneOn n (Set.Icc 1 47)) (h22 : 11 ≤ n 22)
    (h14 : 14 ≤ n 14) (h7 : 18 ≤ n 7) : 492 ≤ ∑ d ∈ Icc 1 47, n d := by
  have hs : (∑ d ∈ Icc 1 47, low d) = 492 := by decide +kernel
  rw [← hs]
  apply sum_le_sum
  intro d hd
  have hit : d ∈ Set.Icc 1 47 := mem_Icc.mp hd
  unfold low
  split_ifs with hd7 hd14 hd22
  · exact h7.trans (ha hit (by decide) hd7)
  · exact h14.trans (ha hit (by decide) hd14)
  · exact h22.trans (ha hit (by decide) hd22)
  · exact floor_le hd (h d hd)

end SharpDP

theorem sharpPrice (n c : ℕ → ℕ) (h : ∀ d ∈ Icc 1 47, FNum d (n d) (c d))
    (ha : AntitoneOn n (Set.Icc 1 47)) (h22 : 11 ≤ n 22)
    (h490 : (∑ d ∈ Icc 1 47, n d) ≤ 490) :
    1027 + 5 * (∑ d ∈ Icc 1 47, c d) ≤ 3 * (∑ d ∈ Icc 1 47, n d) := by
  by_cases h14 : n 14 ≤ 13
  · exact SharpDP.bound false h ha h22 h14
  by_cases h7 : n 7 ≤ 17
  · exact SharpDP.bound true h ha h22 h7
  have := SharpDP.excess h ha h22 (by omega) (by omega)
  omega

end
end StickSearch

-- FTenGraph
namespace StickSearch.Ten
noncomputable section
open Finset

def labels : Finset ℕ := Icc 22 47
def tip (y : ℕ → Site) (k : ℕ) := y k + k
def vertices (y : ℕ → Site) := endsY y labels
private def arcs (y : ℕ → Site) (k : ℕ) : Finset (Site × Site) :=
  {(y k, tip y k), (tip y k, y k)}
private def neighbors (y : ℕ → Site) (p : Site) : Finset Site :=
  (vertices y).filter fun q => (p,q) ∈ labels.biUnion (arcs y)
def deg (y : ℕ → Site) (p : Site) := (neighbors y p).card

variable (y : ℕ → Site) {k : ℕ}

theorem endpoints (hk : k ∈ labels) : y k ∈ vertices y ∧ tip y k ∈ vertices y := by
  exact ⟨mem_biUnion.mpr ⟨k, hk, by simp⟩, mem_biUnion.mpr ⟨k, hk, by simp [tip]⟩⟩

private theorem dist (hk : k ∈ labels) : (tip y k - y k).val = k := by
  have := mem_Icc.mp hk
  unfold tip
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]

theorem separate (hk : k ∈ labels) : y k ≠ tip y k := by
  intro e
  have h := dist y hk
  rw [← e, sub_self, ZMod.val_zero] at h
  have := mem_Icc.mp hk
  omega

private theorem directed {p q : Site} (hk : k ∈ labels) (h : (p,q) ∈ arcs y k) :
    (q-p).val = k ∨ (q-p).val = 144-k := by
  simp only [arcs, mem_insert, mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (dist y hk)
  · right
    rw [← neg_sub, ZMod.neg_val, if_neg (sub_ne_zero.mpr (separate y hk).symm), dist y hk]

-- Count one chosen edge per length, in both orientations.
theorem incidence (f : Site → ℕ) :
    (∑ k ∈ labels, (f (y k) + f (tip y k))) = ∑ p ∈ vertices y, deg y p * f p := by
  let E := labels.biUnion (arcs y)
  have dis : (labels : Set ℕ).PairwiseDisjoint (arcs y) := by
    intro i hi j hj ne
    rw [Function.onFun, disjoint_left]
    rintro ⟨p,q⟩ hp hq
    have h₁ := directed y hi hp
    have h₂ := directed y hj hq
    have h₃ := mem_Icc.mp hi
    have h₄ := mem_Icc.mp hj
    omega
  have he : E = (vertices y ×ˢ vertices y).filter (fun z => z ∈ E) := by
    ext z
    rw [mem_filter, iff_comm, and_iff_right_iff_imp]
    intro hz
    obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_product.mpr (endpoints y hi)
    · obtain rfl := mem_singleton.mp hz
      exact mem_product.mpr (endpoints y hi).symm
  calc
    _ = ∑ e ∈ E, f e.1 := by
      rw [sum_biUnion dis]
      refine sum_congr rfl fun i hi => ?_
      simp [arcs, separate y hi]
    _ = _ := by
      rw [he, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      change (∑ v ∈ vertices y, if (u,v) ∈ E then f u else 0) = _
      rw [← sum_filter (fun v => (u,v) ∈ E) (fun _ => f u), sum_const, smul_eq_mul]
      rfl

-- If a common neighbor completes a triangle, assign it the shorter
-- of the other two labels. That edge recovers the neighbor uniquely.
def slots (k : ℕ) := labels.filter fun j => j ≠ k ∧ (k+j ≤ 47 ∨ 2*j < k)

private def opposite (k j : ℕ) :=
  if y j = y k ∨ y j = tip y k then tip y j else y j

private theorem common (hk : k ∈ labels) :
    neighbors y (y k) ∩ neighbors y (tip y k) ⊆ (slots k).image (opposite y k) := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
  obtain ⟨i, hi, hu⟩ := mem_biUnion.mp (mem_filter.mp h₁).2
  obtain ⟨j, hj, hv⟩ := mem_biUnion.mp (mem_filter.mp h₂).2
  have step₁ := directed y hi hu
  have step₂ := directed y hj hv
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hk' := mem_Icc.mp hk
  have hadd : (w - y k).val = ((w - tip y k).val + k) % 144 := by
    simpa only [ZMod.val_add, dist y hk] using
      congrArg ZMod.val (sub_add_sub_cancel w (tip y k) (y k)).symm
  have tri : i + j = k ∨ k + i = j ∨ k + j = i := by omega
  have hne := separate y hk
  simp only [arcs, mem_insert, mem_singleton, Prod.mk.injEq] at hu hv
  clear step₁ step₂ hadd
  have hwi : w ≠ y k := by have := separate y hi; grind only
  have hwj : w ≠ tip y k := by have := separate y hj; grind only
  have ik : i ≠ k := by grind only
  have jk : j ≠ k := by grind only
  have ij : i ≠ j := by grind only
  by_cases h : i < j
  · refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ik, by omega⟩, ?_⟩
    unfold opposite
    split <;> grind only
  · refine mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, jk, by omega⟩, ?_⟩
    unfold opposite
    split <;> grind only

theorem edgeBound (hk : k ∈ labels) :
    deg y (y k) + deg y (tip y k) ≤ (vertices y).card + (slots k).card := by
  have hu : neighbors y (y k) ∪ neighbors y (tip y k) ⊆ vertices y :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  unfold deg
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) ((card_le_card (common y hk)).trans card_image_le)

end
end StickSearch.Ten

-- FTen
namespace StickSearch
noncomputable section
open Finset Ten

-- Apply the stronger quadratic inequality at the two endpoints of 22.
-- It cancels that edge on the other side of the double count.
private theorem degreeCost (d : ℕ) (b : Prop) [Decidable b] :
    11 * d + (if b then d else 0) ≤ d * d + 30 + (if b then 6 else 0) := by
  split <;> rcases Nat.lt_or_ge d 6 with h|h <;> nlinarith

private theorem slotCost :
    (∑ k ∈ labels.erase 22, (10 + (slots k).card)) = 259 := by decide +kernel

theorem tenBarrier (y : ℕ → Site) : 11 ≤ (endsY y (Icc 22 47)).card := by
  change 11 ≤ (vertices y).card
  by_contra! hn
  have hk : 22 ∈ labels := by decide
  have all : (∑ p ∈ vertices y, deg y p) = 52 := by
    have h := incidence y (fun _ => 1)
    simpa [labels, Nat.card_Icc] using h.symm
  have rest : (∑ k ∈ labels.erase 22, (deg y (y k) + deg y (tip y k))) ≤ 259 := by
    rw [← slotCost]
    exact sum_le_sum fun k h => (edgeBound y (mem_of_mem_erase h)).trans
      (Nat.add_le_add_right (by omega) _)
  let B : Finset Site := {y 22, tip y 22}
  have eq : (vertices y).filter (fun p => p ∈ B) = B := by
    ext p
    simp only [mem_filter, and_iff_right_iff_imp]
    intro hp
    rcases mem_insert.mp hp with rfl|hp
    · exact (endpoints y hk).1
    · obtain rfl := mem_singleton.mp hp
      exact (endpoints y hk).2
  have cost := sum_le_sum (s := vertices y) fun p _ => degreeCost (deg y p) (p ∈ B)
  rw [sum_add_distrib, ← mul_sum, all, ← sum_filter, sum_add_distrib, sum_add_distrib,
    ← sum_filter, eq, ← incidence y (deg y), sum_const, smul_eq_mul,
    ← add_sum_erase _ _ hk] at cost
  have hd : y 22 ∉ ({tip y 22} : Finset Site) := by simp [separate y hk]
  unfold B at cost
  rw [sum_insert hd, sum_singleton, sum_insert hd, sum_singleton] at cost
  omega

end
end StickSearch

-- ForestPick
namespace StickSearch
noncomputable section
open Finset

namespace ForestPick

-- Keep isolated vertices in the partition until a threshold is reported.
-- For any test set V, count the selected edges internal to V, together
-- with one unit for each component meeting V.
private def inside (y : ℕ → Site) (F : Finset ℕ) (V : Finset Site) : ℕ :=
  ∑ k ∈ F, if y k ∈ V ∧ y k + k ∈ V then 1 else 0

private def hits (G : Finset (Finset Site)) (V : Finset Site) : ℕ :=
  ∑ A ∈ G, if ∃ u ∈ A, u ∈ V then 1 else 0

private structure State (y : ℕ → Site) (E F : Finset ℕ)
    (G : Finset (Finset Site)) : Prop where
  subset : F ⊆ E
  cover : ∀ u : Site, ∃ A ∈ G, u ∈ A
  nonempty : ∀ A ∈ G, A.Nonempty
  apart : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B
  connected : ∀ k ∈ E, ∃ A ∈ G, y k ∈ A ∧ y k + k ∈ A
  active : ∀ A ∈ G, 2 ≤ A.card → A ⊆ endsY y E
  rank : F.card + G.card = (univ : Finset Site).card
  sparse : ∀ V : Finset Site, inside y F V + hits G V ≤ V.card

private theorem initial (y : ℕ → Site) :
    State y ∅ ∅ (univ.image fun u : Site => ({u} : Finset Site)) := by
  have inj : Set.InjOn (fun u : Site => ({u} : Finset Site)) ↑(univ : Finset Site) := by
    intro u _ v _ h
    simpa using h
  refine ⟨Subset.rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun u => ⟨{u},mem_image.mpr ⟨u,mem_univ _,rfl⟩,mem_singleton_self _⟩
  · intro A ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact singleton_nonempty _
  · intro A ha B hb h
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    simpa using h
  · simp
  · intro A ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    simp
  · rw [card_image_of_injOn inj,card_empty,zero_add]
  · intro V
    have he : (univ.filter fun u => u ∈ V) = V := by ext; simp
    unfold inside hits
    rw [sum_empty,zero_add,sum_image inj]
    simp only [mem_singleton,exists_eq_left]
    rw [← card_filter,he]

private theorem end_mem {y : ℕ → Site} {k : ℕ} {D : Finset ℕ} (hk : k ∈ D) :
    y k ∈ endsY y D ∧ y k + k ∈ endsY y D :=
  ⟨mem_biUnion.mpr ⟨k,hk,by simp⟩,mem_biUnion.mpr ⟨k,hk,by simp⟩⟩

private theorem two_mem {a b : Site} {A : Finset Site}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : 2 ≤ A.card := by
  have sub : ({a,b} : Finset Site) ⊆ A :=
    insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  rw [← card_pair hne]
  exact card_le_card sub

-- Replacing disjoint components A, B by their union can only decrease
-- the number of components meeting V. If both endpoints lie in V, it
-- decreases that count by one, exactly paying for the new internal edge.
private theorem merge_bound {y : ℕ → Site} {k : ℕ} {F : Finset ℕ}
    {A B : Finset Site} {L : Finset (Finset Site)}
    (nk : k ∉ F) (nA : A ∉ insert B L) (nB : B ∉ L) (nU : A ∪ B ∉ L)
    (ha : y k ∈ A) (hb : y k + k ∈ B) (V : Finset Site) :
    inside y (insert k F) V + hits (insert (A ∪ B) L) V ≤
      inside y F V + hits (insert A (insert B L)) V := by
  have eq : (∃ u ∈ A ∪ B, u ∈ V) ↔ (∃ u ∈ A, u ∈ V) ∨ (∃ u ∈ B, u ∈ V) := by
    simp only [mem_union,or_and_right,exists_or]
  unfold inside hits
  rw [sum_insert nk, sum_insert nU, sum_insert nA, sum_insert nB]
  simp only [eq]
  by_cases h : y k ∈ V ∧ y k + k ∈ V
  · have h₁ : ∃ u ∈ A, u ∈ V := ⟨_,ha,h.1⟩
    have h₂ : ∃ u ∈ B, u ∈ V := ⟨_,hb,h.2⟩
    rw [if_pos h]
    simp only [h₁,h₂,if_true,true_or]
    omega
  · rw [if_neg h]
    by_cases ha' : ∃ u ∈ A, u ∈ V
    · simp only [ha',true_or,if_true]
      omega
    · simp only [ha',false_or,if_false]
      omega

private theorem extend {y : ℕ → Site} {E F : Finset ℕ} {G : Finset (Finset Site)}
    (s : State y E F G) (k : ℕ) (hk : k ∉ E) :
    ∃ F' G', State y (insert k E) F' G' ∧ (F' = F ∨ F' = insert k F) := by
  obtain ⟨A,hA,ha⟩ := s.cover (y k)
  obtain ⟨B,hB,hb⟩ := s.cover (y k + k)
  have sub : endsY y E ⊆ endsY y (insert k E) := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,hx⟩
  by_cases same : A = B
  · subst B
    refine ⟨F,G,⟨s.subset.trans (subset_insert _ _),s.cover,s.nonempty,s.apart,
      ?_,fun C hC ht => (s.active C hC ht).trans sub,s.rank,s.sparse⟩,Or.inl rfl⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨A,hA,ha,hb⟩
    · exact s.connected _ hj
  let L := (G.erase A).erase B
  have hL : L ⊆ G := (erase_subset _ _).trans (erase_subset _ _)
  have nA : A ∉ insert B L := by simp [L,same]
  have nB : B ∉ L := by simp [L]
  have dec : G = insert A (insert B L) := by
    have hb' : B ∈ G.erase A := mem_erase.mpr ⟨Ne.symm same,hB⟩
    unfold L
    rw [insert_erase hb',insert_erase hA]
  have sep (C : Finset Site) (hC : C ∈ L) : Disjoint (A ∪ B) C := by
    obtain ⟨cb,hc⟩ := mem_erase.mp hC
    obtain ⟨ca,hg⟩ := mem_erase.mp hc
    exact disjoint_union_left.mpr ⟨s.apart _ hA _ hg ca.symm,s.apart _ hB _ hg cb.symm⟩
  have nU : A ∪ B ∉ L := by
    intro h
    exact disjoint_left.mp (sep _ h) (mem_union_left B ha) (mem_union_left B ha)
  have lift (C : Finset Site) (hC : C ∈ G) :
      ∃ C' ∈ insert (A ∪ B) L, C ⊆ C' := by
    rw [dec] at hC
    rcases mem_insert.mp hC with rfl|hC
    · exact ⟨_,mem_insert_self _ _,subset_union_left⟩
    rcases mem_insert.mp hC with rfl|hC
    · exact ⟨_,mem_insert_self _ _,subset_union_right⟩
    · exact ⟨C,mem_insert_of_mem hC,Subset.rfl⟩
  have nk : k ∉ F := fun h => hk (s.subset h)
  refine ⟨insert k F,insert (A ∪ B) L,⟨insert_subset_insert k s.subset,?_,?_,?_,?_,?_,?_,?_⟩,
    Or.inr rfl⟩
  · intro u
    obtain ⟨C,hC,hu⟩ := s.cover u
    obtain ⟨J,hJ,hs⟩ := lift C hC
    exact ⟨J,hJ,hs hu⟩
  · intro C hC
    rcases mem_insert.mp hC with rfl|hC
    · exact ⟨_,mem_union_left B ha⟩
    · exact s.nonempty C (hL hC)
  · intro C hC J hJ ne
    rcases mem_insert.mp hC with rfl|hC <;> rcases mem_insert.mp hJ with rfl|hJ
    · exact (ne rfl).elim
    · exact sep J hJ
    · exact (sep C hC).symm
    · exact s.apart _ (hL hC) _ (hL hJ) ne
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨_,mem_insert_self _ _,mem_union_left B ha,mem_union_right A hb⟩
    obtain ⟨C,hC,h₁,h₂⟩ := s.connected j hj
    obtain ⟨J,hJ,hs⟩ := lift C hC
    exact ⟨J,hJ,hs h₁,hs h₂⟩
  · intro C hC ht
    rcases mem_insert.mp hC with rfl|hC
    · have grow (T : Finset Site) (hT : T ∈ G) (u : Site) (hu : u ∈ T)
          (hu' : u ∈ endsY y (insert k E)) : T ⊆ endsY y (insert k E) := by
        intro v hv
        by_cases h : u = v
        · exact h ▸ hu'
        · exact sub (s.active T hT (two_mem hu hv h) hv)
      have he := end_mem (y := y) (mem_insert_self k E)
      exact union_subset (grow A hA _ ha he.1) (grow B hB _ hb he.2)
    · exact (s.active C (hL hC) ht).trans sub
  · have hr := s.rank
    rw [dec,card_insert_of_notMem nA,card_insert_of_notMem nB] at hr
    rw [card_insert_of_notMem nk,card_insert_of_notMem nU]
    omega
  · intro V
    have old := s.sparse V
    rw [dec] at old
    exact (merge_bound nk nA nB nU ha hb V).trans old

private theorem sparse_edges {y : ℕ → Site} {E F : Finset ℕ} {G : Finset (Finset Site)}
    (s : State y E F G) (D : Finset ℕ) (hD : D ⊆ F) (hne : D.Nonempty) :
    D.card < (endsY y D).card := by
  let V := endsY y D
  have sub : D ⊆ F.filter (fun k => y k ∈ V ∧ y k + k ∈ V) := by
    intro k hk
    exact mem_filter.mpr ⟨hD hk,end_mem hk⟩
  have pos : (G.filter (fun A => ∃ u ∈ A, u ∈ V)).Nonempty := by
    obtain ⟨k,hk⟩ := hne
    obtain ⟨A,hA,ha⟩ := s.cover (y k)
    exact ⟨A,mem_filter.mpr ⟨hA,_,ha,(end_mem hk).1⟩⟩
  have hs := s.sparse V
  unfold inside hits at hs
  rw [← card_filter, ← card_filter] at hs
  exact lt_of_lt_of_le ((card_le_card sub).trans_lt
    (Nat.lt_add_of_pos_right (card_pos.mpr pos))) hs

private theorem blocks {y : ℕ → Site} {d : ℕ} {F : Finset ℕ}
    {G : Finset (Finset Site)} (s : State y (Icc d 47) F G) (hd : 1 ≤ d) :
    ∃ T : Finset (Finset Site), FBlocks y d T ∧
      F.card + T.card = (endsY y (Icc d 47)).card := by
  let T := G.filter (fun A => 2 ≤ A.card)
  have sub : T ⊆ G := filter_subset _ _
  have edge (k : ℕ) (hk : k ∈ Icc d 47) :
      ∃ A ∈ T, y k ∈ A ∧ y k + k ∈ A := by
    obtain ⟨A,hA,h₁,h₂⟩ := s.connected k hk
    have ne : y k ≠ y k + k := by
      intro e
      have hz : (k : Site) = 0 := add_left_cancel (show y k + k = y k + 0 by rw [← e, add_zero])
      have hval := congrArg ZMod.val hz
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    exact ⟨A,mem_filter.mpr ⟨hA,two_mem h₁ h₂ ne⟩,h₁,h₂⟩
  have active : T.biUnion id = endsY y (Icc d 47) := by
    ext u
    constructor
    · intro hu
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hu
      exact s.active A (sub hA) (mem_filter.mp hA).2 ha
    · intro hu
      obtain ⟨k,hk,hu⟩ := mem_biUnion.mp hu
      obtain ⟨A,hA,h₁,h₂⟩ := edge k hk
      refine mem_biUnion.mpr ⟨A,hA,?_⟩
      rcases mem_insert.mp hu with rfl|hu
      · exact h₁
      · exact (mem_singleton.mp hu).symm ▸ h₂
  refine ⟨T,⟨fun _ hA => (mem_filter.mp hA).2,
    fun _ hA _ hB => s.apart _ (sub hA) _ (sub hB),active,edge⟩,?_⟩
  have count (Q : Finset (Finset Site)) (hQ : Q ⊆ G) :
      (Q.biUnion id).card = ∑ A ∈ Q, A.card := by
    rw [card_biUnion]
    · rfl
    · exact fun _ hA _ hB => s.apart _ (hQ hA) _ (hQ hB)
  have full : G.biUnion id = univ := by
    ext u
    exact iff_of_true (mem_biUnion.mpr (s.cover u)) (mem_univ _)
  -- A singleton contributes one to each of the two global counts.
  have balance : (∑ A ∈ G, A.card) + T.card = (∑ A ∈ T, A.card) + G.card := by
    have one : (∑ _A ∈ G, (1 : ℕ)) = G.card := by simp
    unfold T
    rw [card_filter, sum_filter, ← one, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have hh := card_pos.mpr (s.nonempty A hA)
    split_ifs <;> omega
  rw [← count G (Subset.rfl),full,← count T sub,active] at balance
  have hr := s.rank
  omega

private theorem descend (y : ℕ → Site) (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 48) :
    ∃ F G, State y (Icc d 47) F G ∧
      ∀ i ∈ Icc d 47, ∃ T : Finset (Finset Site), FBlocks y i T ∧
        (F ∩ Icc i 47).card + T.card = (endsY y (Icc i 47)).card := by
  by_cases h : d = 48
  · have empty : Icc d 47 = ∅ := Icc_eq_empty_of_lt (by omega)
    rw [empty]
    exact ⟨_,_,initial y,by simp⟩
  obtain ⟨F,G,s,all⟩ := descend y (d+1) (by omega) (by omega)
  obtain ⟨F',G',s',hf⟩ := extend s d (by simp)
  have decomp : Icc d 47 = insert d (Icc (d+1) 47) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [← decomp] at s'
  refine ⟨F',G',s',?_⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  by_cases he : i = d
  · subst i
    rw [inter_eq_left.mpr s'.subset]
    exact blocks s' hd
  have eq : F' ∩ Icc i 47 = F ∩ Icc i 47 := by
    rcases hf with rfl|rfl
    · rfl
    ext k
    by_cases hkd : k = d
    · subst k
      simp [show ¬i ≤ d by omega]
    · simp [hkd]
  rw [eq]
  exact all i (mem_Icc.mpr ⟨by omega,up⟩)
termination_by 48 - d

end ForestPick

/-- Descending greedy selection realizes the full graph rank at all thresholds. -/
theorem pickForest (y : ℕ → Site) :
    ∃ F : Finset ℕ, F ⊆ Icc 1 47 ∧
      (∀ D ⊆ F, D.Nonempty → D.card < (endsY y D).card) ∧
      ∀ d ∈ Icc 1 47, ∃ G : Finset (Finset Site), FBlocks y d G ∧
        (F ∩ Icc d 47).card + G.card = (endsY y (Icc d 47)).card := by
  obtain ⟨F,_,s,h⟩ := ForestPick.descend y 1 le_rfl (by decide)
  exact ⟨F,s.subset,ForestPick.sparse_edges s,h⟩

end
end StickSearch

-- FBlockCapEdges
namespace StickSearch.Forest
noncomputable section

open Finset

-- Each label supplies opposite directed edges. Count their contributions
-- both to the size of the graph and to the total wave energy.
private theorem oriented (y : ℕ → Site) (A : Finset Site) (D : Finset ℕ)
    (E : Finset (Site × Site)) (sub : E ⊆ A ×ˢ A)
    (bounds : ∀ k ∈ D, 1 ≤ k ∧ k ≤ 47)
    (hedge : ∀ k ∈ D, (y k + k, y k) ∈ E ∧ (y k, y k + k) ∈ E) :
    (∑ j ∈ D, weight j) ≤ 1947 * (A.card * A.card) ∧ 2 * D.card ≤ E.card := by
  let p := fun k : ℕ => (y k + (k : Site), y k)
  let S := D.image p
  let K := fun z : Site × Site => weight (z.1 - z.2).val
  have restore (k : ℕ) (hk : k ∈ D) : ((p k).1 - (p k).2).val = k := by
    have h := bounds k hk
    dsimp only [p]
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
  have ip : Set.InjOn p ↑D := by
    intro d hd e he eq
    have h := congrArg (fun z : Site × Site => (z.1 - z.2).val) eq
    change ((p d).1 - (p d).2).val = ((p e).1 - (p e).2).val at h
    rw [restore d hd, restore e he] at h
    exact h
  have both : S ∪ S.image Prod.swap ⊆ E := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
      exact (hedge k hk).1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      exact (hedge k hk).2
  have inj : Set.InjOn (Prod.swap : Site × Site → Site × Site) (S : Set (Site × Site)) := by
    intro a _ b _ he
    simpa only [Prod.swap_swap] using congrArg Prod.swap he
  have dis : Disjoint S (S.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, eq⟩ := mem_image.mp hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have h₁ : y e = y d + (d : Site) := congrArg Prod.fst eq
    have h₂ : y e + (e : Site) = y d := congrArg Prod.snd eq
    have hzmod : ((d+e : ℕ) : Site) = 0 := by
      push_cast
      linear_combination h₂ - h₁
    have hval := congrArg ZMod.val hzmod
    have hd' := bounds d hd
    have he' := bounds e he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have paid : (∑ z ∈ A ×ˢ A, K z) = pairCost A := by
    rw [sum_product]
    rfl
  have rev : (∑ z ∈ S.image Prod.swap, K z) = ∑ z ∈ S, K z := by
    rw [sum_image inj]
    exact sum_congr rfl fun z _ => weightFlip z.2 z.1
  have tagged : (∑ z ∈ S, K z) = (∑ j ∈ D, weight j) := by
    dsimp only [S]
    rw [sum_image ip]
    exact sum_congr rfl fun d hd => congrArg weight (restore d hd)
  have bound : (∑ z ∈ S ∪ S.image Prod.swap, K z) ≤ ∑ z ∈ A ×ˢ A, K z :=
    sum_le_sum_of_subset_of_nonneg (Subset.trans both sub) fun _ _ _ => Nat.zero_le _
  rw [sum_union dis, rev, tagged, paid, ← two_mul] at bound
  have h : 2 * (∑ j ∈ D, weight j) ≤ 2 * (1947 * (A.card * A.card)) := bound.trans (pairUpper A)
  have count := card_le_card both
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at count
  unfold S at count
  rw [card_image_of_injOn ip] at count
  exact ⟨Nat.le_of_mul_le_mul_left h (by decide), by omega⟩

-- Adapted from @justinehler's mantel_level_ge_24 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/a477e4f74600d919d4686561cd1d0b33c9c436df/reductions/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.lean#L332-L522
-- For a narrow band, no three signed steps sum to zero mod 144:
-- three forward steps are below 144, and two outweigh a single reverse step.
private theorem noTriangle {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 47)
    (hshort : k < 2*d) (a b c : ℕ)
    (ha : (d ≤ a ∧ a ≤ k) ∨ (144 - k ≤ a ∧ a ≤ 144 - d))
    (hb : (d ≤ b ∧ b ≤ k) ∨ (144 - k ≤ b ∧ b ≤ 144 - d))
    (hc : (d ≤ c ∧ c ≤ k) ∨ (144 - k ≤ c ∧ c ≤ 144 - d))
    (hz : (a + b + c) % 144 = 0) : False := by
  have hsum : a + b + c = 144 ∨ a + b + c = 288 := by
    have h₁ : 0 < a ∧ a < 144 := by omega
    have h₂ : 0 < b ∧ b < 144 := by omega
    have h₃ : 0 < c ∧ c < 144 := by omega
    have hdiv := Nat.mod_add_div (a + b + c) 144
    rw [hz, zero_add] at hdiv
    have cases : (a + b + c) / 144 = 1 ∨ (a + b + c) / 144 = 2 := by omega
    rcases cases with h|h <;> rw [h] at hdiv <;> omega
  clear hz
  omega

theorem blockCap (y : ℕ → Site) (A : Finset Site) (D : Finset ℕ) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ 47) (hD : D ⊆ Icc d k)
    (hc : ∀ j ∈ D, y j ∈ A ∧ y j + j ∈ A) :
    (∑ j ∈ D, weight j) ≤ 1947 * (A.card * A.card) ∧
    2 * D.card + A.card ≤ A.card * A.card ∧ (24 ≤ d → 4 * D.card ≤ A.card * A.card) := by
  have hb : ∀ j ∈ D, d ≤ j ∧ j ≤ k := fun j hj => mem_Icc.mp (hD hj)
  let isEdge (u v : Site) : Prop := (v - u).val ∈ D ∨ (u - v).val ∈ D
  let E := (A ×ˢ A).filter fun p => isEdge p.1 p.2
  let N (u : Site) := A.filter fun v => isEdge u v
  have hsymm (u v : Site) : isEdge u v ↔ isEdge v u := by
    exact or_comm
  have hneg (u v : Site) (h : (v - u).val ∈ D) :
      (u - v).val = 144 - (v - u).val := by
    have hp := hb _ h
    have hn : v - u ≠ 0 := ZMod.val_pos.mp (by omega)
    rw [← neg_sub v u, ZMod.neg_val, if_neg hn]
  have incl : E ⊆ A ×ˢ A := filter_subset _ _
  have bounds : ∀ j ∈ D, 1 ≤ j ∧ j ≤ 47 := fun j hj =>
    ⟨hd.trans (hb j hj).1, (hb j hj).2.trans hk⟩
  have contain (j : ℕ) (hj : j ∈ D) : (y j + j, y j) ∈ E ∧ (y j, y j + j) ∈ E := by
    have hr : (y j + j - y j).val ∈ D := by
      have := bounds j hj
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
      exact hj
    exact ⟨mem_filter.mpr ⟨mem_product.mpr (hc j hj).symm, Or.inr hr⟩,
      mem_filter.mpr ⟨mem_product.mpr (hc j hj), Or.inl hr⟩⟩
  obtain ⟨he, hE_lb⟩ := oriented y A D E incl bounds contain
  refine ⟨he, ?_, ?_⟩
  · have hzero : 0 ∉ D := by
      intro h
      have := hb 0 h
      omega
    have hsub : E ⊆ A.offDiag := by
      rintro ⟨u,v⟩ hp
      obtain ⟨hA,h⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp hA
      refine mem_offDiag.mpr ⟨hu,hv,?_⟩
      change u ≠ v
      rintro rfl
      simp [isEdge, hzero] at h
    have hbound := card_le_card hsub
    rw [offDiag_card] at hbound
    have := Nat.le_mul_self A.card
    omega
  intro h24
  have hshort : k < 2*d := by omega
  by_cases hD0 : D.card = 0
  · simp [hD0]
  have hrange (u v : Site) (h : isEdge u v) :
      (d ≤ (v - u).val ∧ (v - u).val ≤ k) ∨
      (144 - k ≤ (v - u).val ∧ (v - u).val ≤ 144 - d) := by
    rcases h with h | h
    · exact Or.inl (hb _ h)
    · right
      rw [hneg v u h]
      have := hb _ h
      omega
  have hno_tri (u v : Site) (huv : isEdge u v) : Disjoint (N u) (N v) := by
    rw [disjoint_left]
    intro w hwu hwv
    have huw : isEdge u w := (mem_filter.mp hwu).2
    have hvw : isEdge v w := (mem_filter.mp hwv).2
    apply noTriangle hd hk hshort _ _ _ (hrange u v huv) (hrange v w hvw) (hrange w u ((hsymm u w).mp huw))
    have hz : (((v - u).val + (w - v).val + (u - w).val : ℕ) : Site) = 0 := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    rw [← ZMod.val_natCast, hz, ZMod.val_zero]
  have hdeg_sum (p : Site × Site) (hp : p ∈ E) :
      (N p.1).card + (N p.2).card ≤ A.card := by
    have huv : isEdge p.1 p.2 := (mem_filter.mp hp).2
    rw [← card_union_of_disjoint (hno_tri p.1 p.2 huv)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Count each vertex once for each directed edge starting there.
  have hsum (f : Site → ℕ) :
      ∑ p ∈ E, f p.1 = ∑ u ∈ A, (N u).card * f u := by
    unfold E
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (∑ v ∈ A, if isEdge u v then f u else 0) = _
    rw [← Finset.sum_filter (fun v => isEdge u v) (fun _ => f u), Finset.sum_const, smul_eq_mul]
  have hE_card : E.card = ∑ u ∈ A, (N u).card := by
    simpa using hsum (fun _ => 1)
  have hsum1 : ∑ p ∈ E, (N p.1).card = ∑ u ∈ A, (N u).card ^ 2 := by
    simpa only [sq] using hsum (fun u => (N u).card)
  have hsum2 : ∑ p ∈ E, (N p.2).card = ∑ u ∈ A, (N u).card ^ 2 := by
    rw [← hsum1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · intro p _
      rfl
  have h2sum_sq : 2 * ∑ u ∈ A, (N u).card ^ 2 ≤ E.card * A.card := by
    have h := Finset.sum_le_sum hdeg_sum
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, smul_eq_mul] at h
    omega
  have hcs : E.card ^ 2 ≤ A.card * ∑ u ∈ A, (N u).card ^ 2 := by
    rw [hE_card]
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => ((N u).card : ℤ))
    exact_mod_cast h
  have hE_pos : 0 < E.card := by omega
  have h2E_le : 2 * E.card ≤ A.card ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    calc
      _ = 2 * E.card ^ 2 := by ring
      _ ≤ 2 * (A.card * ∑ u ∈ A, (N u).card ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = A.card * (2 * ∑ u ∈ A, (N u).card ^ 2) := by ring
      _ ≤ A.card * (E.card * A.card) := Nat.mul_le_mul_left A.card h2sum_sq
      _ = A.card ^ 2 * E.card := by ring
  rw [sq] at h2E_le
  omega

end
end StickSearch.Forest

-- FBlockCap
namespace StickSearch
noncomputable section
open Finset

-- After reserving two sites per block there are S extra sites. Each
-- individual excess is at most S, so its square costs at most S times itself.
private theorem blockSquares {G : Finset (Finset Site)} {n : ℕ}
    (hG : 1 ≤ G.card) (hm : ∀ A ∈ G, 2 ≤ A.card) (hn : ∑ A ∈ G, A.card = n) :
    2 * G.card ≤ n ∧
    (∑ A ∈ G, A.card * A.card) ≤
      (n - 2 * (G.card - 1)) * (n - 2 * (G.card - 1)) + 4 * (G.card - 1) := by
  let f (A : Finset Site) := A.card - 2
  let S := ∑ A ∈ G, f A
  have hf (A) (hA : A ∈ G) : f A + 2 = A.card := Nat.sub_add_cancel (hm A hA)
  have ht : S + G.card * 2 = n := by
    have hh : (∑ A ∈ G, (f A + 2)) = ∑ A ∈ G, A.card := sum_congr rfl hf
    rw [sum_add_distrib, sum_const, smul_eq_mul, hn] at hh
    exact hh
  have hs : n - 2 * (G.card - 1) = S + 2 := by omega
  refine ⟨by omega, ?_⟩
  have bound (A) (hA : A ∈ G) : A.card * A.card ≤ f A * (S + 4) + 4 := by
    have he : f A ≤ S := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hA
    calc
      _ = f A * (f A + 4) + 4 := by rw [← hf A hA]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right he _)) _
  have total := sum_le_sum bound
  rw [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul] at total
  change (∑ A ∈ G, A.card * A.card) ≤ S * (S + 4) + G.card * 4 at total
  rw [hs, show (S + 2) * (S + 2) = S * (S + 4) + 4 by ring]
  omega

theorem forestCap {y : ℕ → Site} {d : ℕ} {G : Finset (Finset Site)}
    (hd : d ∈ Icc 1 47) (h : FBlocks y d G) :
    FNum d (endsY y (Icc d 47)).card G.card := by
  obtain ⟨hmin, hdis, hends, hcover⟩ := h
  obtain ⟨hd1, hd47⟩ := mem_Icc.mp hd
  obtain ⟨A, hA, _⟩ := hcover d (mem_Icc.mpr ⟨le_rfl, hd47⟩)
  have hG : 1 ≤ G.card := card_pos.mpr ⟨A, hA⟩
  have hn : (∑ A ∈ G, A.card) = (endsY y (Icc d 47)).card := by
    rw [← hends, card_biUnion]
    · rfl
    · exact fun A hA B hB hne => hdis A hA B hB hne
  obtain ⟨hsize, hsquare⟩ := blockSquares hG hmin hn
  let D (A : Finset Site) := (Icc d 47).filter fun j => y j ∈ A ∧ y j + j ∈ A
  have hdj : (G : Set (Finset Site)).PairwiseDisjoint D := by
    intro A hA B hB hne
    exact disjoint_left.mpr fun j hj hj' => disjoint_left.mp (hdis A hA B hB hne)
      (mem_filter.mp hj).2.1 (mem_filter.mp hj').2.1
  have hall : G.biUnion D = Icc d 47 := by
    ext j
    constructor
    · intro hj
      obtain ⟨B, _, hb⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hb).1
    · intro hj
      obtain ⟨B, hb, hp⟩ := hcover j hj
      exact mem_biUnion.mpr ⟨B, hb, mem_filter.mpr ⟨hj, hp⟩⟩
  have hcard : (∑ A ∈ G, (D A).card) = 48 - d := by
    rw [← card_biUnion hdj, hall, Nat.card_Icc]
  have cap (A : Finset Site) := Forest.blockCap y A (D A) hd1 le_rfl
    (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
  refine ⟨hG, hsize, ?_, ?_, ?_⟩
  · have ht := sum_le_sum (s := G) fun A _ => (cap A).1
    rw [← mul_sum, ← sum_biUnion hdj, hall] at ht
    exact ht.trans (Nat.mul_le_mul_left _ hsquare)
  · intro h24
    have ht := (sum_le_sum (s := G) fun A _ => (cap A).2.2 h24).trans hsquare
    rw [← mul_sum, hcard] at ht
    omega
  · have ht := (sum_le_sum (s := G) fun A _ => (cap A).2.1).trans hsquare
    rw [sum_add_distrib, ← mul_sum, hcard, hn] at ht
    rw [Nat.mul_sub _ _ 1, Nat.mul_one]
    omega

end
end StickSearch

-- Forest3663
namespace StickSearch
noncomputable section
open Finset

theorem forest3663 (x y : ℕ → Site)
    (hxy : (∑ u, high x u) ≤ ∑ u, high y u)
    (h490 : (∑ u, high y u) ≤ 490) (hs : (board x y).card + (board y x).card ≤ 938) :
    7 * (∑ u, high x u) + 5 * (ribbon x).card ≤ 3663 := by
  obtain ⟨F,hF,hD,hG⟩ := pickForest y
  let n := fun d => (endsY y (Icc d 47)).card
  have attain (d : ℕ) : ∃ c, d ∈ Icc 1 47 →
      FNum d (n d) c ∧ (F ∩ Icc d 47).card + c = n d := by
    by_cases hd : d ∈ Icc 1 47
    · obtain ⟨G,hg,he⟩ := hG d hd
      exact ⟨G.card,fun _ => ⟨forestCap hd hg,he⟩⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose c hc using attain
  have ha : AntitoneOn n (Set.Icc 1 47) := by
    intro d _ e _ hle
    apply card_le_card
    intro u hu
    obtain ⟨k,hk,hu⟩ := mem_biUnion.mp hu
    have ⟨hl,hh⟩ := mem_Icc.mp hk
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hle.trans hl,hh⟩,hu⟩
  have hn : ∑ d ∈ Icc 1 47, n d = ∑ u, high y u := countVertices y
  have hp := sharpPrice n c (fun d hd => (hc d hd).1) ha (tenBarrier y) (hn.trans_le h490)
  have he := sum_congr (s₁ := Icc (1 : ℕ) 47) rfl fun d hd => (hc d hd).2
  rw [sum_add_distrib,countForest hF,hn] at he
  rw [hn] at hp
  have H := forestWidth x y hF hD
  rw [card_board x y] at hs
  omega

end
end StickSearch

-- ShareHarbor
namespace StickSearch
noncomputable section
open Finset

def initialCode (z b : Nat) (fuel : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i v =>
      let k := Nat.add i 19
      Nat.lor v (Nat.shiftLeft (options z k b) (Nat.mul k 144))) fuel

def fullCode (a z b : Nat) : Nat :=
  Nat.lor (initialCode z b 27) (Nat.shiftLeft 1 (Nat.add 6624 a))

def chooseCode (code b : Nat) : Bool :=
  (Nat.beq code codeXY0 && Nat.ble b 2) ||
  (Nat.beq code codeXY1 && Nat.ble b 0) ||
  (Nat.beq code codeXY3 && Nat.ble b 0) ||
  (Nat.beq code codeXY4 && Nat.ble b 0) ||
  (Nat.beq code codeXY5 && Nat.ble b 0) ||
  (Nat.beq code codeXY6 && Nat.ble b 2) ||
  (Nat.beq code codeXY7 && Nat.ble b 1) ||
  (Nat.beq code codeXY8 && Nat.ble b 0) ||
  (Nat.beq code codeXY9 && Nat.ble b 0) ||
  (Nat.beq code codeXY11 && Nat.ble b 0) ||
  (Nat.beq code codeXY12 && Nat.ble b 0)

variable {x y : ℕ → Site} {s : Frame} {z : Nat}

theorem Profile.marked (p : Profile (high x) s z) (hb : s.b ≤ 3)
    {k : ℕ} (hk : k ∈ Icc 1 47) :
    (options z k s.b).testBit (x k).val = true := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  exact p.choice hb h1 h2 (le_high hk (by simp)) (le_high hk (by simp))

theorem initialCode_succ (z b m : Nat) :
    initialCode z b (m+1) =
      Nat.lor (initialCode z b m) (Nat.shiftLeft (options z (m+19) b) ((m+19)*144)) := rfl

theorem initial_member {z b m k i : Nat} (hl : 19 ≤ k) (hu : k < m+19)
    (h : (options z k b).testBit i = true) :
    (initialCode z b m).testBit (k*144+i) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [initialCode_succ,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true]
    by_cases he : k = m+19
    · right
      subst k
      rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega,h⟩
    · exact .inl (ih (by omega))

theorem allowed_full (p : Profile (high x) s z) (hb : s.b ≤ 3) :
    xAllowed (fullCode (x 46).val z s.b) 19 46 x := by
  intro k hl hu
  rw [xMask,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,bitAll,Nat.shiftRight_eq,
    Nat.testBit_shiftRight,fullCode,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨?_,val144 _⟩
  rcases hu.eq_or_lt with rfl|hlt
  · right
    rw [Nat.shiftLeft_eq',Nat.shiftLeft_eq,one_mul]
    exact Nat.testBit_two_pow_self
  · left
    exact initial_member hl (by omega) (p.marked hb (mem_Icc.mpr (by omega)))


theorem small_ok {x y : ℕ → Site} {code b : ℕ}
    (hx : x 47 = 0) (hy : y 47 = 0) (ha : xAllowed code 19 46 x)
    (hb : 469 - b ≤ ∑ u, high x u) (ho : (∑ u, high x u) ≤ ∑ u, high y u)
    (h : chooseCode code b = true) :
    939 ≤ (board x y).card + (board y x).card := by
  simp only [chooseCode, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · rw [h.1] at ha
    have low : 467 ≤ 469 - b := by have := h.2; omega
    exact projectXY0 hx hy ha (low.trans hb) ho
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY1
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY3
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY4
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact projectXY5 hx hy ha (low.trans hb) ho
  · rw [h.1] at ha
    have low : 467 ≤ 469 - b := by have := h.2; omega
    exact projectXY6 hx hy ha (low.trans hb) ho
  · rw [h.1] at ha
    have low : 468 ≤ 469 - b := by have := h.2; omega
    exact projectXY7 hx hy ha (low.trans hb) ho
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY8
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY9
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY11
  · rw [h.1] at ha
    have low : 469 ≤ 469 - b := by have := h.2; omega
    exact xySearch_root hx hy ha (low.trans hb) ho checkedXY12

def gate (a z b : Nat) := Nat.ble b 3 && chooseCode (fullCode a z b) b
def passGate (a : Nat) : GoalSet := fun z b => gate a z b = true

def RootOK (a : Nat) : Prop :=
  Mountain (passGate a) (axisRoot a) (axisZ a) 93 0 (min 93 (a+46))

open Finset OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1

/-- Only the first axis is reflected. In particular no condition on y 46 is needed. -/
def NormalGoal : Prop :=
  ∀ x y : ℕ → Site, x 47 = 0 → y 47 = 0 →
    2 ≤ (x 46).val → (x 46).val ≤ 72 →
    (∑ u, high x u) ≤ (∑ u, high y u) → (∑ u, high x u) ≤ 469 → (∑ u, high y u) ≤ 490 →
    939 ≤ (board x y).card + (board y x).card

private theorem root_two (a : Site)
    (h : a = 47 ∨ a ∉ ({0,1,47,98} : Finset Site)) : 2 ≤ a.val := by
  rcases h with rfl|h
  · decide
  by_contra small
  have hc : a.val = 0 ∨ a.val = 1 := by omega
  have ha := ZMod.natCast_zmod_val a
  apply h
  rcases hc with hc|hc
  · rw [hc, Nat.cast_zero] at ha
    simp [← ha]
  · rw [hc, Nat.cast_one] at ha
    simp [← ha]

-- The reflection sends 73 to 72 and 143 to 2, including 98 to 47.
private theorem root_reflected (a : Site) (h : 72 < a.val) :
    2 ≤ (47 - (a + ((46 : ℕ) : Site))).val ∧
    (47 - (a + ((46 : ℕ) : Site))).val ≤ 72 := by
  have ht := val144 a
  have he : 47 - (a + ((46 : ℕ) : Site)) = 1 - a := by
    norm_num
    ring
  rw [he, vdiff, show (1 : Site).val = 1 by decide,
    Nat.mod_eq_of_lt (show 1 + (144 - a.val) < 144 by omega)]
  omega

theorem normalized (h : NormalGoal) :
    OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1.H3 := by
  unfold H3
  intro D x y hx hy h46 _ hxy h469 h490 _ _
  have step (w : ℕ → Site) (hw : w 47 = 0) (hl : 2 ≤ (w 46).val)
      (hr : (w 46).val ≤ 72) (hp : (D w 0).card = (D x 0).card) :
      939 ≤ (D w y).card + (D y w).card := by
    have hwM : (D w 0).card = ∑ u, high w u := card_D_eq_sum_M w
    have hyM : (D y 0).card = ∑ u, high y u := card_D_eq_sum_M y
    exact h w y hw hy hl hr (by rw [← hwM, ← hyM, hp]; exact hxy)
      (by rw [← hwM, hp]; exact h469) (by rw [← hyM];exact h490)
  by_cases hs : (x 46).val ≤ 72
  · exact step x hx (root_two _ h46) hs rfl
  let w : ℕ → Site := fun k => 47 - (x k + k)
  have hw : w 47 = 0 := by dsimp only [w]; rw [hx]; decide
  have ⟨hl,hr⟩ := root_reflected (x 46) (Nat.lt_of_not_ge hs)
  have left : (D w y).card = (D x y).card := card_D_reflect_left x y
  have right : (D y w).card = (D y x).card := card_D_reflect_right y x
  rw [← left, ← right]
  exact step w hw hl hr (card_D_reflect_left x 0)


theorem fromRoots (hr : ∀ a, 2 ≤ a → a ≤ 72 → RootOK a) : H3 := by
  apply normalized
  intro x y hx hy ha hb ho hcost hyc
  by_contra hbad
  have he := forest3663 x y ho hyc (by omega)
  obtain ⟨s,z,p,h⟩ := hr _ ha hb x (axis_start x hx ha hb hcost) (FitSpan.start hx ha hb) he
  change gate (x 46).val z s.b = true at h
  rw [gate, Bool.and_eq_true, Nat.ble_eq] at h
  exact hbad (small_ok hx hy (allowed_full p h.1) p.total ho h.2)

end
end StickSearch

-- Dock
namespace StickSearch
noncomputable section

structure Dock where
  s : Frame
  z : Nat
  q : Nat
  l : Nat
  r : Nat

def Dock.start (a : Nat) : Dock := ⟨axisRoot a,axisZ a,93,0,min 93 (a+46)⟩

def Dock.next (t : Dock) (w : Nat) : Dock :=
  let i := w % 256
  let k := t.s.k
  let j := (i+k)%144
  let q := qNext t.q t.l t.r k
  let l := lNext t.l i
  let r := rNext t.r i
  if w < 256 then ⟨t.s.single i,t.s.zOne t.z i,q,l,r⟩
  else ⟨t.s.double i,t.s.zTwo t.z i,q,lNext l j,rNext r j⟩

def course (a : Nat) : Nat → Nat → Dock
  | 0, _ => Dock.start a
  | d+1, w => if w = 0 then Dock.start a else
      (course a d (w/512)).next ((w-1)%512)

def stopAt (a w : Nat) := course a 12 w

def AtDock (a w : Nat) : Prop :=
  let t := stopAt a w
  Mountain (passGate a) t.s t.z t.q t.l t.r

def SectionOK (a w m : Nat) : Prop :=
  let t := stopAt a w
  Trail (passGate a) t.s t.z t.q t.l t.r m

def dockTest (t : Dock) : Navigator := fun q l r z p rev u e n b =>
   Nat.beq z t.z && Nat.beq q t.q && Nat.beq l t.l && Nat.beq r t.r &&
   Nat.beq p t.s.p && Nat.beq rev t.s.r && Nat.beq u t.s.u &&
   Nat.beq e t.s.e && Nat.beq n t.s.n && Nat.beq b t.s.b

variable {a w w' m i j : ℕ}

theorem dockOK (h : AtDock a w) : Ready (passGate a) (dockTest (stopAt a w)) := by
  intro s z q l r he
  let t := stopAt a w
  have eq : (⟨s,z,q,l,r⟩ : Dock) = t := by
    have h₁ : z=t.z ∧ q=t.q ∧ l=t.l ∧ r=t.r ∧ s.p=t.s.p ∧ s.r=t.s.r ∧ s.u=t.s.u ∧
        s.e=t.s.e ∧ s.n=t.s.n ∧ s.b=t.s.b := by
      simpa only [Frame.run,dockTest,Bool.and_eq_true,Nat.beq_eq,and_assoc] using he
    obtain ⟨rfl,rfl,rfl,rfl,hp,hr,hu,hE,hn,hb⟩ := h₁
    have hf : s = t.s := by
      have aux : ∀ v v' : Frame, v.p=v'.p → v.r=v'.r → v.u=v'.u → v.e=v'.e →
          v.n=v'.n → v.b=v'.b → v=v' := by
        rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
        simp only [Frame.mk.injEq]
        exact fun h₁ h₂ h₃ h₄ h₅ h₆ => ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
      exact aux s t.s hp hr hu hE hn hb
    rw [hf]
  change Mountain (passGate a) t.s t.z t.q t.l t.r at h
  rw [← eq] at h
  exact h

def trip (a w m : Nat) (f : Navigator) : Bool :=
  let t := stopAt a w
  t.s.run (steer (Nat.land allBits m) (fun _ _ => false) f t.q t.l t.r t.z)

theorem tripOK {f : Navigator} (hf : Ready (passGate a) f)
    (h : trip a w m f = true) : SectionOK a w m := by
  let t := stopAt a w
  intro x hx
  apply driveTrail (s:=t.s) (z:=t.z) (q:=t.q) (l:=t.l) (r:=t.r)
    (mask:=Nat.land allBits m) (done:=fun _ _ => false) hf allFits.mask h x
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,bitAll]
  exact ⟨val144 x,hx⟩

theorem skipDock (h : AtDock a w') (he : trip a w m (dockTest (stopAt a w')) = true) :
    SectionOK a w m := tripOK (dockOK h) he

theorem testDock (h : trip a w m (sail (gate a) 14) = true) :
    SectionOK a w m := tripOK (sailing (fun _ _ hi => hi) 14) h

theorem mergeDock (h : SectionOK a w i) (h' : SectionOK a w j) :
    SectionOK a w (Nat.lor i j) := Trail.join h h'

theorem endDock (h : SectionOK a w m) (hm : m = allBits)
    (hu : (stopAt a w).s.u ≠ 0) : AtDock a w :=
  Trail.complete (hm ▸ h : SectionOK a w allBits) hu

def inspectRoot (a : Nat) : Bool :=
  (axisRoot a).run (sail (gate a) 15 93 0 (min 93 (a+46)) (axisZ a))

theorem passRoot (h : inspectRoot a = true) : RootOK a :=
  sailing (P:=passGate a) (done:=gate a) (fun _ _ hi => hi) 15 _ _ _ _ _ h

theorem dockRoot (h : AtDock a 0) : RootOK a := h

end
end StickSearch

-- Port2
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d1p0 : SectionOK 2 4 0x80000fffe940f4000c0008006d7ff8000032 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d1p1 : SectionOK 2 4 0x7ffff00016bf0bfff3fff7ff928007ffffcd := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d1 : AtDock 2 4 :=
  endDock (mergeDock i2d1p0 i2d1p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d3p0 : SectionOK 2 2567 0x5000000000000000050000000100 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d3p1 : SectionOK 2 2567 0xffffffffaffffffffffffffffafffffffeff := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d3 : AtDock 2 2567 :=
  endDock (mergeDock i2d3p0 i2d3p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d2p0 : SectionOK 2 5 0x6000000000000000040000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d2p1 : SectionOK 2 5 0x54002000000000e100000000020 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d2p2 : SectionOK 2 5 0xffffffff9abffdfffffffff1ebffffffff9f := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d2 : AtDock 2 5 :=
  endDock (mergeDock (mergeDock (skipDock (m:=64) q2d3 (by decide +kernel)) i2d2p0) (mergeDock i2d2p1 i2d2p2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d5p0 : SectionOK 2 23084 0x19ffe2700029ffff8000067ff24801fb8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d5p1 : SectionOK 2 23084 0xfffe6001d8fffd600007ffff9800db7fe047 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d5 : AtDock 2 23084 :=
  endDock (mergeDock i2d5p0 i2d5p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d4p0 : SectionOK 2 45 0x80008000000000201000080030 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d4p1 : SectionOK 2 45 0xffffffffff7fff7fffffffffd7effff7ffcf := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d4 : AtDock 2 45 :=
  endDock (mergeDock (skipDock (m:=8796093022208) q2d5 (by decide +kernel)) (mergeDock i2d4p0 i2d4p1)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d6p0 : SectionOK 2 47 0x4000000020000000000280000000030 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d6p1 : SectionOK 2 47 0xfffffbfffffffdffffffffffd7ffffffffcf := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q2d6 : AtDock 2 47 :=
  endDock (mergeDock i2d6p0 i2d6p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d0p0 : SectionOK 2 0 0x8000000432400800000000060a8800008020 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d0p1 : SectionOK 2 0 0x440003fb44040000000000080537b0000040 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d0p2 : SectionOK 2 0 0x3bfffc008838103e0dfffa0020404fff7f82 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i2d0p3 : SectionOK 2 0 0x183e7c1f20005f1800000000005 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag2 : RootOK 2 :=
  dockRoot (endDock (mergeDock (mergeDock (mergeDock (skipDock (m:=8) q2d1 (by decide +kernel)) (skipDock (m:=16) q2d2 (by decide +kernel))) (mergeDock (skipDock (m:=17592186044416) q2d4 (by decide +kernel)) (skipDock (m:=70368744177664) q2d6 (by decide +kernel)))) (mergeDock (mergeDock i2d0p0 i2d0p1) (mergeDock i2d0p2 i2d0p3))) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Port18
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i18d0p0 : SectionOK 18 0 0x30000000000880000000019000c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i18d0p1 : SectionOK 18 0 0xfffffffffcffffffffff77ffffffffe6fff3 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag18 : RootOK 18 :=
  dockRoot (endDock (mergeDock i18d0p0 i18d0p1) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Port55
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag55 : RootOK 55 := passRoot (by decide +kernel)

end
end StickSearch

-- Port3
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d1p0 : SectionOK 3 5 0x40000e00000000000000000000a0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d1p1 : SectionOK 3 5 0x800000000440000000000004240000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d1p2 : SectionOK 3 5 0x7fffffffbbbff1fffffffffbdbffffffff5f := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q3d1 : AtDock 3 5 :=
  endDock (mergeDock i3d1p0 (mergeDock i3d1p1 i3d1p2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d2p0 : SectionOK 3 46 0x120000000000001080000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d2p1 : SectionOK 3 46 0x200000000000000000000000000044 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d2p2 : SectionOK 3 46 0x4076000050000000008436f58000310 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d2p3 : SectionOK 3 46 0xfffffbd89edffafffffffff6b490a7fffcab := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q3d2 : AtDock 3 46 :=
  endDock (mergeDock (mergeDock i3d2p0 i3d2p1) (mergeDock i3d2p2 i3d2p3)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d3p0 : SectionOK 3 49 0x803f0ffff1000c03e38000006ffef0800ff0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d3p1 : SectionOK 3 49 0x7fc0f0000efff3fc1c7fffff90010f7ff00f := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q3d3 : AtDock 3 49 :=
  endDock (mergeDock i3d3p0 i3d3p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d0p0 : SectionOK 3 0 0x20040000000000c440000000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d0p1 : SectionOK 3 0 0x600482ffd45fb800000005b008fff00000c0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i3d0p2 : SectionOK 3 0 0x9ffb7d0029a007fffffffa4293000fffff2b := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag3 : RootOK 3 :=
  dockRoot (endDock (mergeDock (mergeDock (skipDock (m:=16) q3d1 (by decide +kernel)) (mergeDock (skipDock (m:=35184372088832) q3d2 (by decide +kernel)) (skipDock (m:=281474976710656) q3d3 (by decide +kernel)))) (mergeDock i3d0p0 (mergeDock i3d0p1 i3d0p2))) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay4
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d1p0 : SectionOK 4 6 0x20000002000000000000003000000000048 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d1p1 : SectionOK 4 6 0xfdf1ee7fd310487fffff000013ff7dfefe02 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d1p2 : SectionOK 4 6 0xe11800cefb7800000fffcec00820101b5 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q4d1 : AtDock 4 6 :=
  endDock (mergeDock i4d1p0 (mergeDock i4d1p1 i4d1p2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d2p0 : SectionOK 4 46 0x20000000001100004000008 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d2p1 : SectionOK 4 46 0xfffffffffffffdfffffffffeeffffbfffff7 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q4d2 : AtDock 4 46 :=
  endDock (mergeDock i4d2p0 i4d2p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d0p0 : SectionOK 4 0 0x800000000000000000000008500000000044 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d0p1 : SectionOK 4 0 0x40c0881200000000132023640000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d0p2 : SectionOK 4 0 0x2fbf93f3f00610000000000005c9b9777b00 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i4d0p3 : SectionOK 4 0 0x504068000778cffffffffec588000688849b := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag4 : RootOK 4 :=
  dockRoot (endDock (mergeDock (mergeDock (skipDock (m:=32) q4d1 (by decide +kernel)) (mergeDock (skipDock (m:=35184372088832) q4d2 (by decide +kernel)) i4d0p0)) (mergeDock i4d0p1 (mergeDock i4d0p2 i4d0p3))) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d1p0 : SectionOK 5 7 0x100030800000000047100000000080 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d1p1 : SectionOK 5 7 0xffffffefffcf7fffffffffb8efffffffff7f := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q5d1 : AtDock 5 7 :=
  endDock (mergeDock i5d1p0 i5d1p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d2p0 : SectionOK 5 46 0x87ffffffd6526a07f7f0008213fff0fff7de := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d2p1 : SectionOK 5 46 0x7800000029ad95f8080fff7dec000f000821 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q5d2 : AtDock 5 46 :=
  endDock (mergeDock i5d2p0 i5d2p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d0p0 : SectionOK 5 0 0x6c05001000000000b4008800000018 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d0p1 : SectionOK 5 0 0x43400793c0000000000000000877c0008884 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i5d0p2 : SectionOK 5 0 0xbcbff8003affefffffffff4bd7003fff7723 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag5 : RootOK 5 :=
  dockRoot (endDock (mergeDock (mergeDock (skipDock (m:=64) q5d1 (by decide +kernel)) (skipDock (m:=35184372088832) q5d2 (by decide +kernel))) (mergeDock i5d0p0 (mergeDock i5d0p1 i5d0p2))) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay6
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i6d0p0 : SectionOK 6 0 0x2000000000000a8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i6d0p1 : SectionOK 6 0 0xc0a00100000000000244000000100 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i6d0p2 : SectionOK 6 0 0xc00000420000000000000008003080800004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i6d0p3 : SectionOK 6 0 0x3fffffb1f5ffeffffffffdf7db8f7f7ffe53 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag6 : RootOK 6 :=
  dockRoot (endDock (mergeDock (mergeDock i6d0p0 i6d0p1) (mergeDock i6d0p2 i6d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i7d0p0 : SectionOK 7 0 0x4400100000000000020000000330 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i7d0p1 : SectionOK 7 0 0x100010000000000000200400000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i7d0p2 : SectionOK 7 0 0xf51d8fee100004000000079500f98260dc48 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i7d0p3 : SectionOK 7 0 0xae27001abefebfffffff86add027d9f2083 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag7 : RootOK 7 :=
  dockRoot (endDock (mergeDock (mergeDock i7d0p0 i7d0p1) (mergeDock i7d0p2 i7d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i8d0p0 : SectionOK 8 0 0xb00000118810100000000381055000000ed2 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i8d0p1 : SectionOK 8 0 0x40000040000000000000000020008000100c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i8d0p2 : SectionOK 8 0 0xfffffae77efeffffffffc7edaaf7fffe121 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag8 : RootOK 8 :=
  dockRoot (endDock (mergeDock i8d0p0 (mergeDock i8d0p1 i8d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i9d0p0 : SectionOK 9 0 0xe00000051000100000000709048000047d88 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i9d0p1 : SectionOK 9 0 0x100000024010000000000040220000000040 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i9d0p2 : SectionOK 9 0 0xffffff8afefeffffffff8b6d97ffffb8237 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag9 : RootOK 9 :=
  dockRoot (endDock (mergeDock i9d0p0 (mergeDock i9d0p1 i9d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay10
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i10d0p0 : SectionOK 10 0 0xa2110000000000200000000000806 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i10d0p1 : SectionOK 10 0 0xc000000010401000000000be240040004100 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i10d0p2 : SectionOK 10 0 0x3ffffff5ceafeffffffffd41dbffbfffb6f9 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag10 : RootOK 10 :=
  dockRoot (endDock (mergeDock i10d0p0 (mergeDock i10d0p1 i10d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i11d0p0 : SectionOK 11 0 0x104000200000008500004000001000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i11d0p1 : SectionOK 11 0 0xa000002500001000000078112100000066de := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i11d0p2 : SectionOK 11 0 0x5fffffcabfffcfffffff02eedebfffff8921 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag11 : RootOK 11 :=
  dockRoot (endDock (mergeDock i11d0p0 (mergeDock i11d0p1 i11d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i12d0p0 : SectionOK 12 0 0x800060000003f801200000002400 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i12d0p1 : SectionOK 12 0 0xe00000aa221790000000020005800003cb7c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i12d0p2 : SectionOK 12 0 0x1fffff555de80ffffffc05feda7ffffc1083 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag12 : RootOK 12 :=
  dockRoot (endDock (mergeDock i12d0p0 (mergeDock i12d0p1 i12d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i13d0p0 : SectionOK 13 0 0x10018200000021001200000054808 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i13d0p1 : SectionOK 13 0 0xfc0003d4010010000000e4200400001a97f4 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i13d0p2 : SectionOK 13 0 0x3fffc2afee7cffffffd0bdedbffffe02003 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag13 : RootOK 13 :=
  dockRoot (endDock (mergeDock i13d0p0 (mergeDock i13d0p1 i13d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i14d0p0 : SectionOK 14 0 0xec00008200080000000028000000000690a0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i14d0p1 : SectionOK 14 0 0x13b0c76002001ffefde040006fcffff92f5e := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i14d0p2 : SectionOK 14 0 0x4f381dfdf7e001021f97ff903000004001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag14 : RootOK 14 :=
  dockRoot (endDock (mergeDock i14d0p0 (mergeDock i14d0p1 i14d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay15
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i15d0p0 : SectionOK 15 0 0xe000000004080000000050000000002f38a8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i15d0p1 : SectionOK 15 0 0x1fff2fd400101fc005c005806447ffd04756 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i15d0p2 : SectionOK 15 0 0xd02bfbe7e03ffa3faa7f9bb800008001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag15 : RootOK 15 :=
  dockRoot (endDock (mergeDock i15d0p0 (mergeDock i15d0p1 i15d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i16d0p0 : SectionOK 16 0 0xe200000409080000000020000000001e70b8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i16d0p1 : SectionOK 16 0 0x1dfffffbf6f7ffffffffdfffffffffe18f47 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag16 : RootOK 16 :=
  dockRoot (endDock (mergeDock i16d0p0 i16d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i17d0p0 : SectionOK 17 0 0x8000000004000200000040000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i17d0p1 : SectionOK 17 0 0xfffffffffff7ffffffffbfffdffffffbffff := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag17 : RootOK 17 :=
  dockRoot (endDock (mergeDock i17d0p0 i17d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i19d0p0 : SectionOK 19 0 0x1010000001080020000002000c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i19d0p1 : SectionOK 19 0 0xffffffffffefeffffffef7ffdffffffdfff3 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag19 : RootOK 19 :=
  dockRoot (endDock (mergeDock i19d0p0 i19d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i20d0p0 : SectionOK 20 0 0x610000000021000000000240004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i20d0p1 : SectionOK 20 0 0xfffffffff9effffffffdefffffffffdbfffb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag20 : RootOK 20 :=
  dockRoot (endDock (mergeDock i20d0p0 i20d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i21d0p0 : SectionOK 21 0 0x10000000040000200001008024 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i21d0p1 : SectionOK 21 0 0xffffffffffeffffffffbffffdffffeff7fdb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag21 : RootOK 21 :=
  dockRoot (endDock (mergeDock i21d0p0 i21d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i22d0p0 : SectionOK 22 0 0x80000000000b00014 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i22d0p1 : SectionOK 22 0 0xfffffffffffffffffff7ffffffffff4fffeb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag22 : RootOK 22 :=
  dockRoot (endDock (mergeDock i22d0p0 i22d0p1) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay23
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i23d0p0 : SectionOK 23 0 0xe4000000001000000010000020000138003e := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i23d0p1 : SectionOK 23 0 0x1bffffffffefffffffefffffdffffec7ffc1 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag23 : RootOK 23 :=
  dockRoot (endDock (mergeDock i23d0p0 i23d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i24d0p0 : SectionOK 24 0 0x4000000001000000020000020001a40000e := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i24d0p1 : SectionOK 24 0 0xfbffffffffefffffffdfffffdfffe5bffff1 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag24 : RootOK 24 :=
  dockRoot (endDock (mergeDock i24d0p0 i24d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i25d0p0 : SectionOK 25 0 0xd80000000010000000400000000018000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i25d0p1 : SectionOK 25 0 0x27ffffffffefffffffbfffffffffe7fffffb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag25 : RootOK 25 :=
  dockRoot (endDock (mergeDock i25d0p0 i25d0p1) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i26d0p0 : SectionOK 26 0 0xc00000000010000000800000000078000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i26d0p1 : SectionOK 26 0 0x3e280000000000000000000020c783c0002c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i26d0p2 : SectionOK 26 0 0x1d7ffffffefffffff7fffffdf38043fffd3 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag26 : RootOK 26 :=
  dockRoot (endDock (mergeDock i26d0p0 (mergeDock i26d0p1 i26d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i27d0p0 : SectionOK 27 0 0x400000000010000001000000210040000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i27d0p1 : SectionOK 27 0 0x910000000000000000000000000010000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i27d0p2 : SectionOK 27 0 0x2effffffffeffffffeffffffdeffaffffffb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag27 : RootOK 27 :=
  dockRoot (endDock (mergeDock i27d0p0 (mergeDock i27d0p1 i27d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i28d0p0 : SectionOK 28 0 0x10000002000000000028000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i28d0p1 : SectionOK 28 0 0xe02000000000000000000000200180000014 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i28d0p2 : SectionOK 28 0 0x1fdfffffffeffffffdffffffdffe57ffffeb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag28 : RootOK 28 :=
  dockRoot (endDock (mergeDock i28d0p0 (mergeDock i28d0p1 i28d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay29
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i29d0p0 : SectionOK 29 0 0xc00000000010000004000000600000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i29d0p1 : SectionOK 29 0 5385486340 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i29d0p2 : SectionOK 29 0 0x3fffffffffeffffffbffffff9ffebefffffb := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag29 : RootOK 29 :=
  dockRoot (endDock (mergeDock i29d0p0 (mergeDock i29d0p1 i29d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i30d0p0 : SectionOK 30 0 0xf88000000010000009000000401f38000038 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i30d0p1 : SectionOK 30 0 0x77a02c07fc81ee006fe07001fe087ffffc2 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i30d0p2 : SectionOK 30 0 0x5fd3f8027e11ff001f8ffa00040000005 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag30 : RootOK 30 :=
  dockRoot (endDock (mergeDock i30d0p0 (mergeDock i30d0p1 i30d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i31d0p0 : SectionOK 31 0 0xf10000000000000010000000011c3800007a := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i31d0p1 : SectionOK 31 0 0xef405e07fd81fc00ffc1f005ee3463cf380 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i31d0p2 : SectionOK 31 0 35184372089860 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i31d0p3 : SectionOK 31 0 0xbfa1f8027e03fe003e0ff800081c30801 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag31 : RootOK 31 :=
  dockRoot (endDock (mergeDock (mergeDock i31d0p0 i31d0p1) (mergeDock i31d0p2 i31d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i32d0p0 : SectionOK 32 0 0xf28000000800000120000000043870000078 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i32d0p1 : SectionOK 32 0 0xd680be077dfffbe1ff81e005bc68fffff82 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i32d0p2 : SectionOK 32 0 0x17f41f80200040c007e1ffa00100000005 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag32 : RootOK 32 :=
  dockRoot (endDock (mergeDock i32d0p0 (mergeDock i32d0p1 i32d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay33
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i33d0p0 : SectionOK 33 0 0xe150000000000000000000000434a000003a := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i33d0p1 : SectionOK 33 0 0x1e80104601487f7f7a02a2001bc95c3fcbc0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i33d0p2 : SectionOK 33 0 0x7b8fe97800005f15d00600003c03400 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i33d0p3 : SectionOK 33 0 0x2fe80100200080800c00ff800200000005 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag33 : RootOK 33 :=
  dockRoot (endDock (mergeDock (mergeDock i33d0p0 i33d0p1) (mergeDock i33d0p2 i33d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i34d0p0 : SectionOK 34 0 0x8220200000082042000000001469400000fa := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i34d0p1 : SectionOK 34 0 0x7d800114c1d7debcffe7ff004b92bce6f300 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i34d0p2 : SectionOK 34 0 0x6e83e00000000000000200000000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i34d0p3 : SectionOK 34 0 0x5fd80300200101001800ff800403190c01 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag34 : RootOK 34 :=
  dockRoot (endDock (mergeDock (mergeDock i34d0p0 i34d0p1) (mergeDock i34d0p2 i34d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i35d0p0 : SectionOK 35 0 0xc4404000000030840020000100d28000007a := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i35d0p1 : SectionOK 35 0 0x3b00043fffcbcd79ffdfff801f257b8c5780 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i35d0p2 : SectionOK 35 0 0x3000c00014000000000000600000000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i35d0p3 : SectionOK 35 0 0x8fbb00002002020000007e80080473a801 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag35 : RootOK 35 :=
  dockRoot (endDock (mergeDock (mergeDock i35d0p0 i35d0p1) (mergeDock i35d0p2 i35d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i36d0p0 : SectionOK 36 0 0x210800800001202400000002 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i36d0p1 : SectionOK 36 0 0x98008000000000320300000000010000002c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i36d0p2 : SectionOK 36 0 0x67ff7fffffffdec5fc7ffffedfdaffffffd1 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag36 : RootOK 36 :=
  dockRoot (endDock (mergeDock i36d0p0 (mergeDock i36d0p1 i36d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay37
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i37d0p0 : SectionOK 37 0 0xc10100000008220002000000054b000010ba := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i37d0p1 : SectionOK 37 0 0x3cfeffffffd7d5e7fdffffbf5a94ffffef40 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i37d0p2 : SectionOK 37 0 4 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i37d0p3 : SectionOK 37 0 0x20000000020081800000040a02000000001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag37 : RootOK 37 :=
  dockRoot (endDock (mergeDock (mergeDock i37d0p0 i37d0p1) (mergeDock i37d0p2 i37d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i38d0p0 : SectionOK 38 0 0x200000000000000000000108000000006 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i38d0p1 : SectionOK 38 0 0xfa00000001087fc758002001273f38003df8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i38d0p2 : SectionOK 38 0 0x5fdfffffef78038a7ffdffec840c7ffc201 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag38 : RootOK 38 :=
  dockRoot (endDock (mergeDock i38d0p0 (mergeDock i38d0p1 i38d0p2)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i39d0p0 : SectionOK 39 0 0x440400000000000000000000090000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i39d0p1 : SectionOK 39 0 0x900000000009df8040000001241c800014da := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i39d0p2 : SectionOK 39 0 0x23fbffffffd6000fbfffffbe52637fffeb24 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i39d0p3 : SectionOK 39 0 0x80000000020207000000040808000000001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag39 : RootOK 39 :=
  dockRoot (endDock (mergeDock (mergeDock i39d0p0 i39d0p1) (mergeDock i39d0p2 i39d0p3)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i40d0p0 : SectionOK 40 0 0x80000000000208200000000020000000006 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i40d0p1 : SectionOK 40 0 0xe00810981d899f0592ffe7813cffe8347ff8 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i40d0p2 : SectionOK 40 0 0x17f7ef67e27640786d00187ec10017cb8001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag40 : RootOK 40 :=
  dockRoot (endDock (mergeDock i40d0p0 (mergeDock i40d0p1 i40d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay41
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d1p0 : SectionOK 41 43 0x2200000000080000000008 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d1p1 : SectionOK 41 43 0xffffffffffffffddfffffffff7fffffffff7 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q41d1 : AtDock 41 43 :=
  endDock (mergeDock i41d1p0 i41d1p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d2p0 : SectionOK 41 46 0x200c7ffffd500a3fffffe20009fffe1fffde := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d2p1 : SectionOK 41 46 0xdff3800002aff5c000001dfff60001e00021 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q41d2 : AtDock 41 46 :=
  endDock (mergeDock i41d2p0 i41d2p1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d0p0 : SectionOK 41 0 0x90100000000047440000002110080000112a := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d0p1 : SectionOK 41 0 0x4c404070d05f1831fffff38009f7f868eed4 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i41d0p2 : SectionOK 41 0 0x23afbf8f2fa0a08a00000c5ec20007970001 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag41 : RootOK 41 :=
  dockRoot (endDock (mergeDock (mergeDock (skipDock (m:=4398046511104) q41d1 (by decide +kernel)) (skipDock (m:=35184372088832) q41d2 (by decide +kernel))) (mergeDock i41d0p0 (mergeDock i41d0p1 i41d0p2))) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i42d0p0 : SectionOK 42 0 0x60c100000001108000000000a := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i42d0p1 : SectionOK 42 0 0x200000000018100000000000202000000614 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i42d0p2 : SectionOK 42 0 0xdfffffffffe1e3efffffffeed7dffffff9e1 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag42 : RootOK 42 :=
  dockRoot (endDock (mergeDock i42d0p0 (mergeDock i42d0p1 i42d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay43
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d1p0 : SectionOK 43 45 0x400000000341000000001000000000060 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d1p1 : SectionOK 43 45 0xbfc899012ffca2800807ffe00fff1c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d1p2 : SectionOK 43 45 0xfffbff403766cac0035d7ff6f8001ff00083 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q43d1 : AtDock 43 45 :=
  endDock (mergeDock i43d1p0 (mergeDock i43d1p1 i43d1p2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d2p0 : SectionOK 43 46 0x297c1000000000000000000450 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d2p1 : SectionOK 43 46 0x44002409681400000000103a000004304 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d2p2 : SectionOK 43 46 0xfffbbffdbf4002affffffffefc5fffffb8ab := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem q43d2 : AtDock 43 46 :=
  endDock (mergeDock i43d2p0 (mergeDock i43d2p1 i43d2p2)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d0p0 : SectionOK 43 0 0x40000000000011000100000000000000000c := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i43d0p1 : SectionOK 43 0 0xbfffffffffffeefffeffffffcffffffffff3 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag43 : RootOK 43 :=
  dockRoot (endDock (mergeDock (mergeDock (skipDock (m:=17592186044416) q43d1 (by decide +kernel)) (skipDock (m:=35184372088832) q43d2 (by decide +kernel))) (mergeDock i43d0p0 i43d0p1)) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i44d0p0 : SectionOK 44 0 0xb00000000000130000000005404000000002 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i44d0p1 : SectionOK 44 0 0x8000000008004000000000039000001eac := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i44d0p2 : SectionOK 44 0 0x4f7ffffffff7ecbffffffffabc2fffffe151 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag44 : RootOK 44 :=
  dockRoot (endDock (mergeDock i44d0p0 (mergeDock i44d0p1 i44d0p2)) (by decide +kernel) (by decide +kernel))

end
end StickSearch

-- Bay45
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p0 : SectionOK 45 0 0x10000800000040000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p1 : SectionOK 45 0 0x220000000000000000000050 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p2 : SectionOK 45 0 0x9040000000001000000000106 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p3 : SectionOK 45 0 0x40000000205000000000000a0000000480 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p4 : SectionOK 45 0 0x803ffffffd1680ffff7ff80251fffffffa08 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i45d0p5 : SectionOK 45 0 0x7f80000002c00800000007fca00000000021 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag45 : RootOK 45 :=
  dockRoot (endDock (mergeDock (mergeDock i45d0p0 (mergeDock i45d0p1 i45d0p2)) (mergeDock i45d0p3 (mergeDock i45d0p4 i45d0p5))) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag46 : RootOK 46 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p0 : SectionOK 47 0 0x1a8000000000000800000010 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p1 : SectionOK 47 0 0x3840007000000001100000020042 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p2 : SectionOK 47 0 0x8000000000000000000000004 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p3 : SectionOK 47 0 0x40000000500000000040000200000000000 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p4 : SectionOK 47 0 0x2be0003c281050f8000ea000ff400047fa0 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem i47d0p5 : SectionOK 47 0 0xf941fffc0036e0007ffb15fec003fff98009 := testDock (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag47 : RootOK 47 :=
  dockRoot (endDock (mergeDock (mergeDock i47d0p0 (mergeDock i47d0p1 i47d0p2)) (mergeDock i47d0p3 (mergeDock i47d0p4 i47d0p5))) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag48 : RootOK 48 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag49 : RootOK 49 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag50 : RootOK 50 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag51 : RootOK 51 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag52 : RootOK 52 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag53 : RootOK 53 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag54 : RootOK 54 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag56 : RootOK 56 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag57 : RootOK 57 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag58 : RootOK 58 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag59 : RootOK 59 := passRoot (by decide +kernel)

end
end StickSearch

-- Bay60
namespace StickSearch
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag60 : RootOK 60 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag61 : RootOK 61 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag62 : RootOK 62 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag63 : RootOK 63 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag64 : RootOK 64 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag65 : RootOK 65 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag66 : RootOK 66 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag67 : RootOK 67 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag68 : RootOK 68 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag69 : RootOK 69 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag70 : RootOK 70 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag71 : RootOK 71 := passRoot (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem flag72 : RootOK 72 := passRoot (by decide +kernel)

end
end StickSearch

-- Homeward
namespace StickSearch
noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem allPorts (a : ℕ) (h2 : 2 ≤ a) (h72 : a ≤ 72) : RootOK a := by
  interval_cases a
  · exact flag2
  · exact flag3
  · exact flag4
  · exact flag5
  · exact flag6
  · exact flag7
  · exact flag8
  · exact flag9
  · exact flag10
  · exact flag11
  · exact flag12
  · exact flag13
  · exact flag14
  · exact flag15
  · exact flag16
  · exact flag17
  · exact flag18
  · exact flag19
  · exact flag20
  · exact flag21
  · exact flag22
  · exact flag23
  · exact flag24
  · exact flag25
  · exact flag26
  · exact flag27
  · exact flag28
  · exact flag29
  · exact flag30
  · exact flag31
  · exact flag32
  · exact flag33
  · exact flag34
  · exact flag35
  · exact flag36
  · exact flag37
  · exact flag38
  · exact flag39
  · exact flag40
  · exact flag41
  · exact flag42
  · exact flag43
  · exact flag44
  · exact flag45
  · exact flag46
  · exact flag47
  · exact flag48
  · exact flag49
  · exact flag50
  · exact flag51
  · exact flag52
  · exact flag53
  · exact flag54
  · exact flag55
  · exact flag56
  · exact flag57
  · exact flag58
  · exact flag59
  · exact flag60
  · exact flag61
  · exact flag62
  · exact flag63
  · exact flag64
  · exact flag65
  · exact flag66
  · exact flag67
  · exact flag68
  · exact flag69
  · exact flag70
  · exact flag71
  · exact flag72

end
end StickSearch

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1.H3 := by
  exact StickSearch.fromRoots StickSearch.allPorts
