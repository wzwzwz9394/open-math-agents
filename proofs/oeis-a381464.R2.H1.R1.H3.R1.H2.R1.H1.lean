import OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1_H2_R1

-- Credit: @damred

open OMA.S_oeis_a381464

namespace ForwardTrace

-- Each nine-bit entry records which earlier step assigns an index.
-- A value of 301 means the index was not assigned by step 300.
private def src (j : Nat) : Nat :=
  ((0x4b6592d954b6512d934b6492d914b6412d8f4b6392d8d4b6312d8b4b6292d894b6212d874b6192d854b6112d834b6092d814b6012d7f4b5f92d7d4b5f12d7b4b5e92d794b5de1096bb65aeb96ba65ae796b965ae396b865adf96b765adb96b665ad796b565ad396b465acf96b365acb96b265ac796b165ac396b065abf96af65abb96ae65ab796839692d594b5612d574b5592d554b5512d534b5492d514b5412d4f4b5392d4d4b5312d4b4b5292d494b5212d474b5192d454b5112d434b5060c96a065a7f969f65a7b969e65a77969d65a73969c65a6f969b65a12354b4d12d334b4c614969865a5f969765a5b96828b12d2b4b4a92d294b4a12d274b4992d254b4912d234b4892d214b4812d1f4b4792d1d4b46e08968d65a33968c65a2f968b65a2b968a65a27968965a23968865a1f968765a1b968665a17968565a050881a5a0f968365a0b968265a079680c092d014b65b2d : Nat) >>> (9*j)) % 512

private def pending (k j : Nat) : Nat :=
  if src j < k then src j * j else 0

private def val (k : Nat) : Nat :=
  if pending k k = 0 then
    if pending k (k+1) = 0 then k+1 else k+2
  else pending k k

private def Good (k : Nat) : Prop :=
  2 ≤ src k ∧ (src k ≤ 300 → val (src k) = k) ∧
  (k ≤ 300 → k < val k ∧ (val k ≤ 302 → src (val k) = k) ∧
    (pending k k = 0 → pending k (k+1) ≠ 0 → pending k (k+2) = 0))

private instance (i : Nat) : Decidable (Good i) := by
  unfold Good
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem good (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 302) : Good i := by
  have check : ((List.range 303).all fun k => decide (2 ≤ k → Good k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr (by omega))) lo

-- At a free index the least positive offset is one or two.
private theorem choose (k : Nat) (v : Nat → Nat) (lo : 2 ≤ k) (hi : k ≤ 300)
    (hv : ∀ j, k ≤ j → j ≤ 302 → v j = pending k j) :
    fill v k k = val k := by
  have eq := hv k (by omega) (by omega)
  unfold fill val
  by_cases h : pending k k = 0
  · rw [if_pos (eq.trans h), Function.update_self, if_pos h]
    let S := {t : Nat | 1 ≤ t ∧ v (k+t) = 0}
    by_cases h1 : pending k (k+1) = 0
    · have hmem : 1 ∈ S := ⟨by decide, (hv _ (by omega) (by omega)).trans h1⟩
      have inf : sInf S = 1 :=
        Nat.le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1
      rw [if_pos h1]
      exact congrArg (k + ·) inf
    · have h2 := ((good k lo (by omega)).2.2 hi).2.2 h h1
      have hmem : 2 ∈ S := ⟨by decide, (hv _ (by omega) (by omega)).trans h2⟩
      have le := Nat.sInf_le hmem
      have mem : 1 ≤ sInf S ∧ v (k+sInf S) = 0 := Nat.sInf_mem ⟨2, hmem⟩
      have ne : sInf S ≠ 1 := by
        intro e
        rw [e, hv (k+1) (by omega) (by omega)] at mem
        exact h1 mem.2
      rw [if_neg h1]
      exact congrArg (k + ·) (show sInf S = 2 by omega)
  · rw [if_neg (fun e => h (eq.symm.trans e)), if_neg h, eq]

private theorem transfer (v : Nat → Nat) (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 300)
    (hv : ∀ j, k ≤ j → j ≤ 302 → v j = pending k j) :
    ∀ j, k+1 ≤ j → j ≤ 302 → step v k j = pending (k+1) j := by
  intro j hj top
  have hiff : j = val k ↔ src j = k := by
    constructor
    · intro he
      subst j
      exact ((good k lo (by omega)).2.2 hi).2.1 top
    · intro he
      have hh := (good j (by omega) top).2.1 (by omega)
      rw [he] at hh
      exact hh.symm
  unfold step
  rw [choose k v lo hi hv]
  by_cases e : j = val k
  · have hs := hiff.mp e
    unfold pending
    rw [hs, if_pos (by omega : k < k+1), e, Function.update_self]
  · have ne := mt hiff.mpr e
    rw [Function.update_of_ne e]
    have same : fill v k j = v j := by
      unfold fill
      split
      · exact Function.update_of_ne (by omega) _ _
      · rfl
    rw [same, hv j (by omega) top]
    unfold pending
    by_cases earlier : src j < k
    · rw [if_pos earlier, if_pos (by omega : src j < k+1)]
    · rw [if_neg earlier, if_neg (by omega : ¬ src j < k+1)]

private theorem trace (n : Nat) (hn : n+2 ≤ 300) :
    ∀ j, n+2 ≤ j → j ≤ 302 → st n j = pending (n+2) j := by
  induction n with
  | zero =>
    intro j hj top
    have hh := (good j hj top).1
    simp only [st, if_neg (by omega : j ≠ 1), pending, if_neg (by omega : ¬ src j < 0+2)]
  | succ n ih =>
    rw [st]
    exact transfer (st n) (n+2) (by omega) (by omega) (ih (by omega))

theorem agrees (m : Nat) (lo : 2 ≤ m) (hi : m ≤ 300) : a m = val m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  have hv := trace n hi
  have lt := ((good (n+2) lo (by omega)).2.2 hi).1
  change st (n+1) (n+2) = _
  rw [st, step, choose (n+2) (st n) lo hi hv, Function.update_of_ne (Nat.ne_of_lt lt)]
  exact choose (n+2) (st n) lo hi hv

-- An integer bracketing the square root of the product at each index.
private def root (i : Nat) : Nat :=
  ((0x17e7b6768049d700017826d735bb8c5000171e2770474416c0016bae46d42b45e4001658a26a4dd28d80015f761676867f640015972064923e4b0001537dd61cb1f9d80014d9985f12d65fc00147c505c692d63c0014200559cdefdb80013c4b45740e959000136a5e54c1e5ce4001311025250b18d00012b89e4fed1947c001261324d96ea10400120abc4b4df15880011b53d4911fcf28001160b246e2db10400110d1b44c05a43c0010ba7742aa497f0001068c640a07813c001018053ea2b5b48000fc8353cb0d2730000f79553aca9ec14000f2b6238efeb714000ede5e372089b50000e9245355c4b1e8000e471933a3019fc000dfcd631a4a746003676bd7000369380be0a3d44000351cb4b7b8e984000340060b1903fb800032e7a8ab8f8fe600031d284a5b62b9700030c0f0a00365d40002fb2e89a7693230002ea86c950f098e0002da1748fcc209b0002c9dfc8aad31530002b9e0085b1963f0002aa18080d8ab6500029a8747c21ce4e00028b2dc778c5e0300027c0ac7317bb0a00026d1e86ec3476d00025e6886a8e66b200024fe8866787de20002419e46280f3860002338985ea72fa4000225aa05aea9bc5000217ffc574aa2f200020a8a053c6b1b10001fd488505e360c0001f03b84d109f890001e362449dd5f310001d6bc846c3e78d0001ca4a443c3aca30001be0b401652ece0fdc5de980006b02f0f2b7e82c0006812c0e8076c58000652f20ddb256440006257f0d3b6970c0005f8d30ca1225d00005cceb0c0c2ffb00005a1c80b7c727cc000577670af1ca74400054dc70a6c18d38000524e909eb3eec40004fcc9096f1e7100004d56808f7997380004aec308849265c000488db0815ec19c000463ac07ab89c1800043f3707454eef000041b7a06e31f9440003f8740684e00300003d624062a74edc0003b48805d3c36640003939f0580b0de800037368053123288000353e104e5007640003350a048ecc988007efa3d0000c438c10d3dfcd0000bab9c0fd018080000b39ac0ed83e650000aca640debf3ed0000a5dbc0d0adb2900009f3ac0c34981f000098c340b68d05800009274c0aa72add00008c4f009ef50340000865180940ea670000807bc089ba4fc00007ace0008d3ffa01ed092000001ca4a01c9121600001b51801a71c2fc0001a08001813a04800887a8f0000622200569ef5b00005be6004fbcd8600005743404945e53000052c5004335acb00004e6b40025143000eb51f4c0001209e00d6c93480001109b00c3a03a00001012300b1c6f740000f23500a12dbe00000e3d00091c540c0000d5f100837e9140000c89700764b2180000bbc0006a1cc380000af6b005ee5a940000a39500549864c0000983e004b27e8000008d6300428784c00008302003aaaed80000791a00338634000006fa9002d0dca4000066ac00262ad3000081a440000171d0007e28b400001489c006c5d19000012acc005c8550000010eb0004e7b6300000f43800421ad800000db5c003740b800000c418002dcb8c00000ae5c00259b5a000009a28001e91ab00000876c0018918800000762000137f77000006638000f41820000057ac000bbf2f000004a740008e187000003e80000693130000033c80004bfd9000002a40000355620000021d800004e2000006bb5c00004eea0000015fc0000e861000000f0000008646000000aa0000047160000007240000215a00000047000000d18000000278000001ca0000006fc0000002c0000000b00000000a00000000000000000 : Nat) >>> (34*i)) % 17179869184

private def Gap (k : Nat) : Prop :=
  let r := root k
  let y := val k * (k * val k)^2
  r*r ≤ y ∧ y+1 < (r+1)*(r+1) ∧ r*(r+1) ≠ y

private instance (i : Nat) : Decidable (Gap i) := by
  unfold Gap
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem gap (m : Nat) (lo : 2 ≤ m) (hi : m ≤ 300) : Gap m := by
  have check : ((List.range 301).all fun k => decide (2 ≤ k → Gap k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check m (List.mem_range.mpr (by omega))) lo

theorem exclude (m t : Nat) (lo : 2 ≤ m) (hi : m ≤ 300) :
    t*(t+1) ≠ val m * (m * val m)^2 := by
  have ⟨hl,hu,ne⟩ := gap m lo hi
  by_cases lt : t < root m
  · have e := Nat.mul_lt_mul_of_pos_right lt (Nat.succ_pos t)
    have f := Nat.mul_le_mul_left (root m) (show t+1 ≤ root m by omega)
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le e (Nat.le_trans f hl))
  by_cases gt : root m < t
  · have f := Nat.mul_le_mul (show root m + 1 ≤ t by omega)
      (show root m + 1 ≤ t + 1 by omega)
    exact Ne.symm (Nat.ne_of_lt (Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hu f)))
  rw [show t = root m by omega]
  exact ne

end ForwardTrace

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro m q t hi _ lo h _
  rw [← h, ForwardTrace.agrees m lo hi]
  exact ForwardTrace.exclude m t lo hi
