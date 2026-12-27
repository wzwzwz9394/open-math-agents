import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R2

open Erdos1 Finset

/-- The packing bound from fitting all subset sums into a single interval. -/
def H1 : Prop :=
  ∀ (B : Finset ℕ), IsSumDistinctSet B 160 → 2 ^ B.card ≤ B.sum id + 1

/-- Pairs whose sum lies in the original search interval. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (x y : ℕ),
    IsSumDistinctSet B 160 → B.card = 7 →
    0 < x → x < y → (∀ b ∈ B, y < b) →
    511 ≤ B.sum id + x + y → x + y ≤ 160 →
    let gap := fun d : ℕ => ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + d = T.sum id
    ¬ gap x → ¬ gap y → ¬ gap (y - x) → gap (x + y)

/-- Large pairs require all seven core elements to exceed 80. -/
def H3 : Prop :=
  ∀ (B : Finset ℕ) (x y : ℕ),
    IsSumDistinctSet B 160 → B.card = 7 →
    0 < x → x < y → (∀ b ∈ B, y < b) →
    511 ≤ B.sum id + x + y → 160 < x + y →
    let gap := fun d : ℕ => ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + d = T.sum id
    ¬ gap x → ¬ gap y → ¬ gap (y - x) → gap (x + y)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1.H2 := by
  intro pack low high N A hA hc
  by_contra! hn
  have ha : IsSumDistinctSet A 160 := by
    refine ⟨fun a ha => ?_, hA.2⟩
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hA.1 ha)
    exact mem_Icc.mpr ⟨hl, by omega⟩
  have bound := pack A ha
  rw [hc] at bound
  let x := A.min' (card_pos.mp (by omega))
  have hx : x ∈ A := min'_mem _ _
  let C := A.erase x
  have cc : C.card = 8 := by simp [C, card_erase_of_mem hx, hc]
  let y := C.min' (card_pos.mp (by omega))
  have hy : y ∈ C := min'_mem _ _
  obtain ⟨hyx, hya⟩ := mem_erase.mp hy
  have hxy : x < y := lt_of_le_of_ne (min'_le A y hya) (Ne.symm hyx)
  have xpos : 0 < x := (mem_Icc.mp (ha.1 hx)).1
  let B := C.erase y
  have bc : B.card = 7 := by simp [B, card_erase_of_mem hy, cc]
  have sub : B ⊆ A := (erase_subset y C).trans (erase_subset x A)
  have above : ∀ b ∈ B, y < b := by
    intro b hb
    obtain ⟨hne, hm⟩ := mem_erase.mp hb
    exact lt_of_le_of_ne (min'_le C b hm) (Ne.symm hne)
  have inj : ∀ {S T : Finset ℕ}, S ⊆ A → T ⊆ A → S.sum id = T.sum id → S = T := by
    intro S T hs ht he
    have h := @ha.2 ⟨S, mem_powerset.mpr hs⟩ ⟨T, mem_powerset.mpr ht⟩ he
    exact congrArg Subtype.val h
  have good : IsSumDistinctSet B 160 := by
    refine ⟨sub.trans ha.1, ?_⟩
    intro S T he
    exact Subtype.ext (inj ((mem_powerset.mp S.property).trans sub)
      ((mem_powerset.mp T.property).trans sub) he)
  have total : 511 ≤ B.sum id + x + y := by
    have e : C.sum id + x = A.sum id := sum_erase_add _ id hx
    have f : B.sum id + y = C.sum id := sum_erase_add _ id hy
    omega
  have nx : x ∉ B := fun h => (above x h).asymm hxy
  have ny : y ∉ B := fun h => (above y h).false
  let gap := fun d : ℕ => ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + d = T.sum id
  have single : ∀ z ∈ A, z ∉ B → ¬ gap z := by
    rintro z hz nz ⟨S, hs, T, ht, eq⟩
    have e : insert z S = T := inj (insert_subset hz (hs.trans sub)) (ht.trans sub)
      (by rw [sum_insert (fun h => nz (hs h)), add_comm]; exact eq)
    exact nz (ht (e ▸ mem_insert_self z S : z ∈ T))
  have diff : ¬ gap (y - x) := by
    rintro ⟨S, hs, T, ht, eq⟩
    have e : insert y S = insert x T := by
      apply inj (insert_subset hya (hs.trans sub)) (insert_subset hx (ht.trans sub))
      rw [sum_insert (fun h => ny (hs h)), sum_insert (fun h => nx (ht h))]
      simp only [id_eq] at eq ⊢
      omega
    exact ny (ht ((mem_insert.mp (e ▸ mem_insert_self y S : y ∈ insert x T)).resolve_left hyx))
  have test : gap (x + y) := by
    rcases le_or_gt (x + y) 160 with h | h
    · exact low B x y good bc xpos hxy above total h (single x hx nx) (single y hya ny) diff
    · exact high B x y good bc xpos hxy above total h (single x hx nx) (single y hya ny) diff
  obtain ⟨S, hs, T, ht, eq⟩ := test
  have e : insert x (insert y S) = T := by
    apply inj (insert_subset hx (insert_subset hya (hs.trans sub))) (ht.trans sub)
    rw [sum_insert (show x ∉ insert y S by simp [hxy.ne, show x ∉ S from fun h => nx (hs h)]),
      sum_insert (fun h => ny (hs h))]
    simp only [id_eq] at eq ⊢
    omega
  exact nx (ht (e ▸ mem_insert_self x (insert y S) : x ∈ T))

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R2
