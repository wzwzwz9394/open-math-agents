import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Credit: @Alexispap for the classification table

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j)) →
    ¬(∃ A : Set (Fin 16), ∀ i j, P.Adj i j → (i ∈ A ↔ j ∉ A)) →
    ∀ v, (P.neighborSet v).ncard ≤ 7

def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j)) →
    (∀ v, (P.neighborSet v).ncard ≤ 5) →
    ∃ q ∈ ([0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xf8001c80a88d05c20f0082282315f8] : List ℕ),
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔
        (e i).val ≠ (e j).val ∧ q.testBit
          (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 +
            min (e i).val (e j).val) = true

def H3 : Prop :=
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j)) →
    (∀ v, (P.neighborSet v).ncard ≤ 6) →
    (∃ v, 5 < (P.neighborSet v).ncard) →
    ∃ q ∈ ([0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0x8ea1c5984d834f0b0060142852a04, 0xfc000f807c04e49cb8dc60012499b3] : List ℕ),
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔
        (e i).val ≠ (e j).val ∧ q.testBit
          (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 +
            min (e i).val (e j).val) = true

def H4 : Prop :=
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j)) →
    (∀ v, (P.neighborSet v).ncard ≤ 7) →
    (∃ v, 6 < (P.neighborSet v).ncard) →
    ∃ q ∈ ([0xfe0000781b024c3c164d1e41010500, 0xfe0004700e415431970d4e20241080, 0xfe0000d809c33039162d8e4040a100, 0xfe0006600cc2a84b0d255f00211200, 0xfe0000780d8154499d0e8f00810600, 0xfe0000f00b412c439e0f0f01020840, 0x99e19b909c61d23e2088486182200, 0x31c746e1c8dc7380180c0c000070de] : List ℕ),
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔
        (e i).val ≠ (e j).val ∧ q.testBit
          (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 +
            min (e i).val (e j).val) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hbound hfive hsix hseven P maximal nonbip avoids
  have safe : ¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    exact avoids (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1.Erdos1182OrderNine.copy_of_map
      (m := 2251801971660822) (fun _ _ h => h.2) f hf)
  suffices listed : ∃ q ∈ ([0xfe0000781b024c3c164d1e41010500, 0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xfe0004700e415431970d4e20241080, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0xfe0000d809c33039162d8e4040a100, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xfe0006600cc2a84b0d255f00211200, 0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0xfe0000780d8154499d0e8f00810600, 0xf8001c80a88d05c20f0082282315f8, 0xfe0000f00b412c439e0f0f01020840, 0x8ea1c5984d834f0b0060142852a04, 0x99e19b909c61d23e2088486182200, 0xfc000f807c04e49cb8dc60012499b3, 0x31c746e1c8dc7380180c0c000070de, 0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ),
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔
        (e i).val ≠ (e j).val ∧ q.testBit
          (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 +
            min (e i).val (e j).val) = true by
    obtain ⟨q, hq, e, he⟩ := listed
    exact ⟨q, hq, e, fun i j => by simpa only [Fin.val_inj] using he i j⟩
  by_cases five : ∀ v, (P.neighborSet v).ncard ≤ 5
  · obtain ⟨q, hq, he⟩ := hfive P maximal safe five
    refine ⟨q, ?_, he⟩
    have inclusion : ([0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xf8001c80a88d05c20f0082282315f8] : List ℕ).toFinset ⊆
      ([0xfe0000781b024c3c164d1e41010500, 0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xfe0004700e415431970d4e20241080, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0xfe0000d809c33039162d8e4040a100, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xfe0006600cc2a84b0d255f00211200, 0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0xfe0000780d8154499d0e8f00810600, 0xf8001c80a88d05c20f0082282315f8, 0xfe0000f00b412c439e0f0f01020840, 0x8ea1c5984d834f0b0060142852a04, 0x99e19b909c61d23e2088486182200, 0xfc000f807c04e49cb8dc60012499b3, 0x31c746e1c8dc7380180c0c000070de, 0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ).toFinset := by decide +kernel
    simpa only [List.mem_toFinset] using inclusion (List.mem_toFinset.mpr hq)
  by_cases six : ∀ v, (P.neighborSet v).ncard ≤ 6
  · push Not at five
    obtain ⟨q, hq, he⟩ := hsix P maximal safe six five
    refine ⟨q, ?_, he⟩
    have inclusion : ([0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0x8ea1c5984d834f0b0060142852a04, 0xfc000f807c04e49cb8dc60012499b3] : List ℕ).toFinset ⊆
      ([0xfe0000781b024c3c164d1e41010500, 0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xfe0004700e415431970d4e20241080, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0xfe0000d809c33039162d8e4040a100, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xfe0006600cc2a84b0d255f00211200, 0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0xfe0000780d8154499d0e8f00810600, 0xf8001c80a88d05c20f0082282315f8, 0xfe0000f00b412c439e0f0f01020840, 0x8ea1c5984d834f0b0060142852a04, 0x99e19b909c61d23e2088486182200, 0xfc000f807c04e49cb8dc60012499b3, 0x31c746e1c8dc7380180c0c000070de, 0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ).toFinset := by decide +kernel
    simpa only [List.mem_toFinset] using inclusion (List.mem_toFinset.mpr hq)
  · push Not at six
    obtain ⟨q, hq, he⟩ := hseven P maximal safe (hbound P maximal safe nonbip) six
    refine ⟨q, ?_, he⟩
    have inclusion : ([0xfe0000781b024c3c164d1e41010500, 0xfe0004700e415431970d4e20241080, 0xfe0000d809c33039162d8e4040a100, 0xfe0006600cc2a84b0d255f00211200, 0xfe0000780d8154499d0e8f00810600, 0xfe0000f00b412c439e0f0f01020840, 0x99e19b909c61d23e2088486182200, 0x31c746e1c8dc7380180c0c000070de] : List ℕ).toFinset ⊆
      ([0xfe0000781b024c3c164d1e41010500, 0xf80008d0894d21c21e01221163a960, 0xf8001380a48c85c239008124239978, 0xfe0004700e415431970d4e20241080, 0xf8001c08d08a51582d008148429cf8, 0x213504a81a81975021306508004021, 0xfe0000d809c33039162d8e4040a100, 0x22950c48918a15f07a00804040f0c0, 0xf8000c60a48c85e00f00c124239958, 0xf8001130864384a6325c0211896113, 0xfe0006600cc2a84b0d255f00211200, 0x614d8530164164c6d266c728000510, 0x1f2193b0780fcd0cc298580c30000, 0xfe0000780d8154499d0e8f00810600, 0xf8001c80a88d05c20f0082282315f8, 0xfe0000f00b412c439e0f0f01020840, 0x8ea1c5984d834f0b0060142852a04, 0x99e19b909c61d23e2088486182200, 0xfc000f807c04e49cb8dc60012499b3, 0x31c746e1c8dc7380180c0c000070de, 0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ).toFinset := by decide +kernel
    simpa only [List.mem_toFinset] using inclusion (List.mem_toFinset.mpr hq)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
