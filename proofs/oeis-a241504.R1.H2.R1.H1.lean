import OMAReductions.R_oeis_a241504_R1_H2_R1

-- Step oeis-a241504.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- The bounded-part recurrence follows the idea in @vmancier's R1.
-- Count multisets directly by separating those containing the largest allowed part.

namespace A241504Small

open OMA.S_oeis_a241504

private def parts (n k : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ.image (fun p : Nat.Partition n => p.parts)).filter
    (fun s => ∀ a ∈ s, a ≤ k)

private lemma mem_parts {s : Multiset ℕ} {n k : ℕ} :
    s ∈ parts n k ↔ s.sum = n ∧ ∀ a ∈ s, 0 < a ∧ a ≤ k := by
  simp only [parts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩
    exact ⟨p.parts_sum, fun a ha => ⟨p.parts_pos ha, h a ha⟩⟩
  · rintro ⟨hs, ha⟩
    exact ⟨⟨⟨s, fun h => (ha _ h).1, hs⟩, rfl⟩, fun a h => (ha a h).2⟩

private lemma count (n : ℕ) : Fintype.card (Nat.Partition n) = (parts n n).card := by
  have h : parts n n = Finset.univ.image (fun p : Nat.Partition n => p.parts) := by
    apply Finset.filter_true_of_mem
    intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact fun _ hx => Nat.Partition.le_of_mem_parts hx
  rw [h, Finset.card_image_of_injective _ (fun _ _ he => Nat.Partition.ext he),
    Finset.card_univ]

private lemma zero_parts (k : ℕ) : (parts 0 k).card = 1 := by
  have h : parts 0 k = {0} := by
    ext s
    rw [mem_parts, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hb⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      have := Multiset.le_sum_of_mem ha
      have := (hb a ha).1
      omega
    · rintro rfl
      simp
  rw [h, Finset.card_singleton]

private lemma zero_bound (n : ℕ) : (parts (n+1) 0).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨ht,hb⟩ := mem_parts.mp hs
  have : s = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have := hb a ha
    omega
  simp [this] at ht

private lemma succ_parts (n k : ℕ) :
    (parts (n+1) (k+1)).card = (parts (n+1) k).card +
      if k+1 ≤ n+1 then (parts (n-k) (k+1)).card else 0 := by
  have inc : parts (n+1) k ⊆ parts (n+1) (k+1) := by
    intro s hs
    obtain ⟨h,b⟩ := mem_parts.mp hs
    exact mem_parts.mpr ⟨h, fun a ha => ⟨(b a ha).1, Nat.le.step (b a ha).2⟩⟩
  split_ifs with h
  · let add := fun t : Multiset ℕ => (k+1) ::ₘ t
    have eq : parts (n+1) (k+1) = parts (n+1) k ∪ (parts (n-k) (k+1)).image add := by
      ext s
      rw [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hs
        obtain ⟨ht,hb⟩ := mem_parts.mp hs
        by_cases hm : k+1 ∈ s
        · right
          refine ⟨s.erase (k+1), mem_parts.mpr ⟨?_, ?_⟩, Multiset.cons_erase hm⟩
          · have := Multiset.sum_erase hm
            omega
          · exact fun a ha => hb a (Multiset.mem_of_mem_erase ha)
        · left
          refine mem_parts.mpr ⟨ht, fun a ha => ?_⟩
          have := hb a ha
          have : a ≠ k+1 := fun e => hm (e ▸ ha)
          omega
      · rintro (hs | ⟨t,ht,rfl⟩)
        · exact inc hs
        obtain ⟨ht,hb⟩ := mem_parts.mp ht
        refine mem_parts.mpr ⟨?_, ?_⟩
        · simp only [add, Multiset.sum_cons, ht]
          omega
        · intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha
          · omega
          · exact hb a ha
    rw [eq, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
    · intro a b hab
      simpa [add] using hab
    · apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
      have := ((mem_parts.mp hs).2 (k+1) (by simp [add])).2
      omega
  · have eq : parts (n+1) (k+1) = parts (n+1) k := by
      apply Finset.Subset.antisymm _ inc
      intro s hs
      obtain ⟨ht, hb⟩ := mem_parts.mp hs
      refine mem_parts.mpr ⟨ht, fun a ha => ⟨(hb a ha).1, ?_⟩⟩
      have := Multiset.le_sum_of_mem ha
      omega
    simpa only [Nat.add_zero] using congrArg Finset.card eq

private lemma partition (g : ℕ) (hg : g = 7 ∨ g = 11 ∨ g = 15 ∨ g = 22) :
    IsPartitionNumber g := by
  rcases hg with rfl | rfl | rfl | rfl
  · refine ⟨5, ?_⟩
    simp [count, succ_parts, zero_parts, zero_bound]
  · refine ⟨6, ?_⟩
    simp [count, succ_parts, zero_parts, zero_bound]
  · refine ⟨7, ?_⟩
    simp [count, succ_parts, zero_parts, zero_bound]
  · refine ⟨8, ?_⟩
    simp [count, succ_parts, zero_parts, zero_bound]

-- Four consecutive partition numbers suffice, including the safe primes.
private def witness (p : ℕ) : ℕ :=
  if p = 103 ∨ p = 223 ∨ p = 251 then 11
  else if p = 131 ∨ p = 191 ∨ p = 283 then 22
  else if p = 139 ∨ p = 167 ∨ p = 199 ∨ p = 227 ∨ p = 271 then 15
  else 7

private theorem verified : ∀ i : Fin 301, 100 < i.val → i.val % 4 = 3 → i.val.Prime →
    let p := i.val
    let g := witness p
    g ^ (p-1) % p = 1 ∧ ∀ e : Fin (p-1), 0 < e.val → g ^ e.val % p ≠ 1 := by
  decide +kernel

private theorem root (p : ℕ) (hp : p.Prime) (h : p ≤ 300)
    (lo : 100 < p) (h4 : p % 4 = 3) :
    IsPrimitiveRoot ((witness p : ℕ) : ZMod p) (p-1) := by
  obtain ⟨hpow, hlt⟩ := verified ⟨p, by omega⟩ lo h4 hp
  let g := witness p
  have hmod (e : ℕ) : (g : ZMod p)^e = 1 ↔ g^e % p = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt]
      using ZMod.natCast_eq_natCast_iff' (g ^ e) 1 p
  have hf := (hmod (p-1)).mpr hpow
  have hd := orderOf_dvd_of_pow_eq_one hf
  rw [IsPrimitiveRoot.iff_orderOf]
  refine le_antisymm (Nat.le_of_dvd (by omega) hd) (le_of_not_gt ?_)
  intro he
  have hpos := Nat.pos_of_dvd_of_pos hd (show 0 < p-1 by omega)
  exact hlt ⟨_, he⟩ hpos ((hmod _).mp (pow_orderOf_eq_one (g : ZMod p)))

end A241504Small

open A241504Small in
theorem OMA.solution : OMA.R_oeis_a241504_R1_H2_R1.H1 := by
  intro p hp h lo h4 _
  have hw : witness p = 7 ∨ witness p = 11 ∨ witness p = 15 ∨ witness p = 22 := by
    unfold witness
    split_ifs <;> simp
  exact ⟨witness p, by omega, by omega, A241504Small.root p hp h lo h4, partition _ hw⟩
