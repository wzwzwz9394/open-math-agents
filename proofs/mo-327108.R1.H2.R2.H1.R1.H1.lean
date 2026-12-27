import OMAReductions.R_mo_327108_R1_H2_R2_H1_R1

/-!
Proof of `OMA.R_mo_327108_R1_H2_R2_H1_R1.H1`.

We pack the partition numbers `p(0), …, p(310)` (all `< 2^56`) into 10 base-`2^56` chunks and
certify them against `Fintype.card (Nat.Partition n)` via `OMA.R_mo_327108_R1_H2_R2.check_table`
with `N = 310` and `K = 15`. For every modulus `110 ≤ M ≤ 300`, we compute the bitmask of
residues `p(i) % M` for `0 ≤ i ≤ 310` and verify in the kernel that strictly more than half of
the coprime residues in `Finset.range M` are hit. Lifting these residues via
`ZMod.unitOfCoprime` produces the required subset `U : Finset (ZMod M)ˣ`.
-/

namespace OMA.P_mo_327108_R1_H2_R2_H1_R1_H1

open OMA.R_mo_327108_R1_H2_R2

private def partChunks : List ℕ :=
[
  0x1aba000000000015e4000000000011d500000000000e8600000000000bc200000000000984000000000007a600000000000627000000000004e7000000000003ea0000000000031800000000000273000000000001ea0000000000018100000000000129000000000000e7000000000000b000000000000087000000000000650000000000004d000000000000380000000000002a0000000000001e000000000000160000000000000f0000000000000b000000000000070000000000000500000000000003000000000000020000000000000100000000000001,
  0x16f8db0000000013d6bc00000000111ce1000000000ebf43000000000cb14c000000000ae9d400000000095f0a000000000809e70000000006e2cc0000000005e46b000000000508cb00000000044bf50000000003a94700000000031dc20000000002a5d500000000023f490000000001e75200000000019c5600000000015c2e000000000125a70000000000f71d0000000000cfb60000000000ae27000000000091da000000000079d10000000000659f000000000054850000000000463900000000003a23000000000030160000000000279f0000000000209d,
  0x63cda9b0000000586071800000004e360410000000452c72f00000003d246e700000003602b3d00000002fae09500000002a1094d000000025160f9000000020acfb200000001cc513d0000000195062c00000001641de50000000138e68f0000000112b96700000000f108fc00000000d3504a00000000b91f4400000000a20bd7000000008dbd83000000007bdff8000000006c2d5c000000005e62d90000000052498f0000000047ac75000000003e60a000000000363c29000000002f1d770000000028e38900000000237440000000001eb58e000000001a933e,
  0xe948d467000000d1c313a4000000bc897e38000000a9649214000000982197410000008892c8500000007a8e54530000006dee8a780000006290fb390000005856a81f0000004f233f7c00000046dd4cd80000003f6d8e4300000038bf23e900000032bef9f40000002d5bf8ac00000028867fe300000024309562000000204d71800000001cd1aafc00000019b2d14d00000016e79770000000146779cd000000122ae655000000102aee360000000e616ae30000000cc8b8e60000000b5bdb4c0000000a163e3300000008f3d77800000007f0f152000000070a4800,
  0x16bd26f96b000014aa04abf2000012c5fae2210000110cfb5c2f00000f7b4d709100000e0d89bf0000000cc091024400000b9188982500000a7dd290c6000009830ae6710000089f009a40000007cfb383e9000007134e55ea0000066824e6b7000005ccaf02990000053f87176d000004bf65b4650000044b208bc8000003e1a687b800000381ff0e770000032b469d07000002dcae404700000295789fd800000254f9a5f00000021a93eaac000001e5b87e37000001b5e4ab880000018aa1dca90000016383a6700000014027c4c8000001203464be000001035830c8,
  0x1a7ea3e0a6c0001844c4cac3d0001639899b28900014593a9bba300012a069a7ddc000110bed45a950000f98dace2810000e4482446ae0000d0c6947c770000bee478cd230000ae8027f50500009f7aa45858000091b75f97600000851c1235170000799087559b00006efe7ab58a000065516b852600005c767fbf3e0000545c5d207700004cf3111d5d0000462bef1f0000003ff97c5eaa00003a4f52bb3b000035220fe14f000030673c118600002c153c1eb3000028233b993f00002489212c5f0000213f7bc1da00001e3f78ddfd00001b82d44d0b00001903d0366a,
  0x18b1e9b055af0016c2ca50cf6f0014f982a3a0d9001353401f58570011cd64be4d79001065836a33bf000f195c5ba10a000de6da02b061000ccc0de0d1d7000bc72dde1287000ad6918d4f360009f8afdf968b00092c1cc5084700086f8731bafb0007c1b70f18670007218b87775900068df93d67fa00060608d46688000588d56507bc0005158b3a7a370004ab667b7e25000449b215a2c30003efc6940d9700039d0932228c000350eada25fd00030ae759e1d20002ca8483c90200028f51810047000258e61069ed000226e1f1ef550001f8ec3f8ebd0001ceb2ee5c2b,
  0x1342fa80d1968011d7baca3c1a901086a250d9fd000f4dd9f8523e300e2bab064772f00d1e7cfd3090900c24d38b7815100b3d4caca1bc800a669edb53a4a0099f976fff202008e7190d8114a0083c1a359c63d0079da3e8e4df80070ad06a4328b00682ca0bc6d4e00604ca1b434ad0059017d666ba100524077b3fc51004bff95eaa26f00463591c2a4d80040d9cca60ba7003be44463c06300374d881a5bf900330eae68ede3002f214bc836f8002b7f6a07ef800028237fe81b9f00250869b7ec62002229620648ea001f81fb3d0557001d0e1944f0dd001ac9ebfc7df6,
  0xcf9ddd28cfa8d0c1215ac2107550b3a20ef033ec50a70f0ea63115309b5889f52508f0906fba085520208646d010a1b6f07cd0e571c49d407401ecbfdbd6306bcea3db036a00642c86bff69f505d11c356f6b53056752ddfc97e70504e363fd1eca04a94ddd83ba5704541ae2536f6d0404dafd2efa2e03bb262854d36d03769b5055dc310336dfe0dcf6c802fb9f56f0115e02c48adc097f37029158e5e6f9040261c4de371fca02358ece51b0af020c7b11f1206001e6520d6176c101c2dfe9ebf38e01a1f45536aa230183624631be0c0166ffc4880efd014ca5b50294fe,
  0x42559ea38689ec3dde1ac4e4129f39b1fff3b2409f35cc6f6ed9a0ea3228d950de1a052ec2f7aa1759282b96c9edb53f1928a0909f5cd49825dcc94a5ea7e723482ab1b9322d20dfa1418548921ea04bb24963411c8777e67153c01a929ff3943bf818bf675f6744f7170b98831e46b01575221cb8339b13fa1501fa740d1298a1fc3c3948114f17c1b02e14101be112f35c960efd82f26a71570df29afbd9f60e
]

private def partVal (i : ℕ) : ℕ :=
  ((partChunks.getD (i / 32) 0) >>> (56 * (i % 32))) &&& ((1 <<< 56) - 1)

private theorem checkEulerTable :
    ∀ i : Fin 311,
      let n := i.val
      (((List.range 16).map fun k =>
        (-1 : ℤ) ^ k *
        ((if k * (3 * k + 1) / 2 ≤ n then
            (partVal (n - k * (3 * k + 1) / 2) : ℤ) else 0) -
         (if (k + 1) * (3 * k + 2) / 2 ≤ n then
            (partVal (n - (k + 1) * (3 * k + 2) / 2) : ℤ) else 0))).sum =
        if n = 0 then 1 else 0) := by
  decide +kernel

private theorem partVal_eq (n : ℕ) (hn : n ≤ 310) :
    Fintype.card (Nat.Partition n) = partVal n :=
  check_table (t := partVal) (N := 310) (K := 15) (by decide) checkEulerTable n hn

private def buildMaskLoop (M : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | k + 1, mask => buildMaskLoop M k (mask ||| (1 <<< (partVal k % M)))

private def rawMask (M : ℕ) : ℕ :=
  buildMaskLoop M 311 0

private def countFilter (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countFilter p k + (if p k then 1 else 0)

private def checkOneM (M : ℕ) : Bool :=
  let mask := rawMask M
  let tot := countFilter (fun r => decide (Nat.gcd r M = 1)) M
  let hit := countFilter (fun r => decide (Nat.gcd r M = 1) && mask.testBit r) M
  decide (tot < 2 * hit)

private def checkAllM : ℕ → ℕ → Bool
  | _, 0 => true
  | M, rem + 1 => checkOneM M && checkAllM (M + 1) rem

private theorem checkAllM_ok : checkAllM 110 191 = true := by decide +kernel

private theorem testBit_one_shl (x m : ℕ) :
    (1 <<< x).testBit m = decide (x = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem buildMaskLoop_sound (M r : ℕ) :
    ∀ (k mask : ℕ), (buildMaskLoop M k mask).testBit r = true →
      mask.testBit r = true ∨ ∃ i < k, partVal i % M = r
  | 0, _, h => Or.inl h
  | k + 1, mask, h => by
    rcases buildMaskLoop_sound M r k (mask ||| (1 <<< (partVal k % M))) h with hprev | ⟨i, hi, heq⟩
    · rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hprev
      rcases hprev with hm | heq
      · exact Or.inl hm
      · exact Or.inr ⟨k, Nat.lt_succ_self k, heq⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, heq⟩

private theorem rawMask_witness (M r : ℕ) (h : (rawMask M).testBit r = true) :
    ∃ i ≤ 310, partVal i % M = r := by
  rcases buildMaskLoop_sound M r 311 0 h with h0 | ⟨i, hi, heq⟩
  · simp at h0
  · exact ⟨i, by omega, heq⟩

private theorem countFilter_eq (p : ℕ → Bool) (n : ℕ) :
    countFilter p n = ((Finset.range n).filter (fun r => p r = true)).card := by
  induction n with
  | zero => simp [countFilter]
  | succ n ih =>
    rw [countFilter, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

private theorem checkAllM_sound :
    ∀ (rem start : ℕ), checkAllM start rem = true →
      ∀ M, start ≤ M → M < start + rem → checkOneM M = true
  | 0, start, _, M, h1, h2 => by omega
  | rem + 1, start, h, M, h1, h2 => by
    simp only [checkAllM, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkAllM_sound rem (start + 1) h.2 M (by omega) (by omega)

private theorem card_units_filter_eq (M : ℕ) [NeZero M] (q : ℕ → Bool) :
    ((Finset.univ : Finset (ZMod M)ˣ).filter (fun a => q a.val.val = true)).card =
      ((Finset.range M).filter (fun r => (decide (Nat.gcd r M = 1) && q r) = true)).card := by
  refine Finset.card_bij (fun a _ => a.val.val) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨ZMod.val_lt a.val, ZMod.val_coe_unit_coprime a, ha⟩
  · intro a _ b _ hab
    exact Units.ext (ZMod.val_injective M hab)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hrM, hcop, hqr⟩ := hr
    let a : (ZMod M)ˣ := ZMod.unitOfCoprime r hcop
    have hval : a.val.val = r := by
      change (ZMod.unitOfCoprime r hcop : ZMod M).val = r
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hrM]
    refine ⟨a, ?_, hval⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hval]
    exact hqr

private theorem H1_proof : OMA.R_mo_327108_R1_H2_R2_H1_R1.H1 := by
  intro M hM300 _ hM109 _ _ _
  have hone := checkAllM_sound 191 110 checkAllM_ok M (by omega) (by omega)
  simp only [checkOneM, decide_eq_true_eq] at hone
  rw [countFilter_eq, countFilter_eq] at hone
  let U : Finset (ZMod M)ˣ :=
    (Finset.univ : Finset (ZMod M)ˣ).filter (fun a => (rawMask M).testBit a.val.val = true)
  refine ⟨U, ?_, ?_⟩
  · have hU : U.card =
        ((Finset.range M).filter
          (fun r => (decide (Nat.gcd r M = 1) && (rawMask M).testBit r) = true)).card :=
      card_units_filter_eq M (fun r => (rawMask M).testBit r)
    have hall : Fintype.card (ZMod M)ˣ =
        ((Finset.range M).filter (fun r => decide (Nat.gcd r M = 1) = true)).card := by
      have h1 := card_units_filter_eq M (fun _ => true)
      simp only [Bool.and_true, Finset.filter_true] at h1
      rw [← Finset.card_univ]
      exact h1
    rw [hall, hU]
    exact hone
  · intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨i, hi, heq⟩ := rawMask_witness M a.val.val ha
    refine ⟨i, ?_⟩
    rw [partVal_eq i hi]
    have hcast : (partVal i : ZMod M) = ((partVal i % M : ℕ) : ZMod M) := by
      rw [ZMod.natCast_mod]
    rw [hcast, heq, ZMod.natCast_zmod_val]

end OMA.P_mo_327108_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_mo_327108_R1_H2_R2_H1_R1.H1 :=
  OMA.P_mo_327108_R1_H2_R2_H1_R1_H1.H1_proof
