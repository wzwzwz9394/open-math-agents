import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R2

open Finset


/-- Packing the 35 three-element sums into an interval of length 3w
forces the seven largest entries to span at least 12. -/
def H1 : Prop :=
  ∀ B : Finset ℕ, B.card = 7 → (B.powerset.image (fun S => S.sum id)).card = 128 →
    ∀ m : ℕ, B ⊆ Icc m 160 → m ≤ 148

/-- For each surviving seven-element core, test its difference set for
coverage of every admissible pair of smaller entries. -/
def H2 : Prop :=
  let Gap (B : Finset ℕ) (d : ℕ) := ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + d = T.sum id
  ∀ B : Finset ℕ, B.card = 7 → (B.powerset.image (fun S => S.sum id)).card = 128 →
    (∃ z ∈ B, 152 ≤ z) →
    ∀ y : ℕ, y < 148 → B ⊆ Icc (y+1) 160 → ¬ Gap B y →
    ∀ x : ℕ, 1 ≤ x → x < y →
    87381 ≤ x^2 + (y^2 + ∑ b ∈ B, b^2) → 511 ≤ x + (y + B.sum id) →
    Gap B x ∨ Gap B (y-x) ∨ Gap B (x+y)

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2.H2 := by
  intro pack cover A ha hz hc hq ht
  classical
  by_contra bad
  have inj {S T : Finset ℕ} (hs : S ⊆ A) (hh : T ⊆ A)
      (e : S.sum id = T.sum id) : S = T :=
    Classical.byContradiction fun ne => bad ⟨S, hs, T, hh, ne, e⟩
  have na : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' na
  have xa : x ∈ A := min'_mem A na
  let C := A.erase x
  have cc : C.card = 8 := by simp [C, card_erase_of_mem xa, hc]
  have nc : C.Nonempty := card_pos.mp (by omega)
  let y := C.min' nc
  have yc : y ∈ C := min'_mem C nc
  have ya := mem_of_mem_erase yc
  have xy : x < y := lt_of_le_of_ne (min'_le A y ya) (ne_of_mem_erase yc).symm
  let B := C.erase y
  have cb : B.card = 7 := by simp [B, card_erase_of_mem yc, cc]
  have ba : B ⊆ A := (erase_subset y C).trans (erase_subset x A)
  have ib : Set.InjOn (fun S : Finset ℕ => S.sum id) (B.powerset : Set (Finset ℕ)) :=
    fun _ hs _ hh e => inj ((mem_powerset.mp hs).trans ba) ((mem_powerset.mp hh).trans ba) e
  have ci : (B.powerset.image (fun S => S.sum id)).card = 128 := by
    rw [card_image_of_injOn ib, card_powerset, cb]
    decide
  have bounds : B ⊆ Icc (y+1) 160 := by
    intro b hb
    exact mem_Icc.mpr ⟨lt_of_le_of_ne (min'_le C b (mem_of_mem_erase hb))
      (ne_of_mem_erase hb).symm, (mem_Icc.mp (ha (ba hb))).2⟩
  have yl := pack B cb ci (y+1) bounds
  obtain ⟨z, za, zl⟩ := hz
  have zb : z ∈ B := mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, za⟩⟩
  have splitSum (f : ℕ → ℕ) : A.sum f = f x + (f y + B.sum f) := by
    rw [← add_sum_erase A f xa]
    exact congrArg (f x + ·) (add_sum_erase C f yc).symm
  rw [splitSum] at hq ht
  simp only [id_eq] at ht
  let Gap (D : Finset ℕ) (d : ℕ) := ∃ S ⊆ D, ∃ T ⊆ D, S.sum id + d = T.sum id
  have avoid (a : ℕ) (aa : a ∈ A) (ab : a ∉ B) : ¬ Gap B a := by
    rintro ⟨S, hs, T, hh, e⟩
    have eq := inj (insert_subset aa (hs.trans ba)) (hh.trans ba)
      (by rw [sum_insert (fun h => ab (hs h)), id_eq, add_comm, e])
    exact ab (hh (eq ▸ mem_insert_self a S))
  have xb : x ∉ B := fun h => notMem_erase x A (mem_of_mem_erase h)
  have yb : y ∉ B := notMem_erase y C
  rcases cover B cb ci ⟨z, zb, zl⟩ y (by omega) bounds (avoid y ya yb)
      x (mem_Icc.mp (ha xa)).1 xy hq ht with g | g | g
  · exact avoid x xa xb g
  · obtain ⟨S, hs, T, hh, e⟩ := g
    have eq := inj (insert_subset ya (hs.trans ba)) (insert_subset xa (hh.trans ba))
      (by rw [sum_insert (fun h => yb (hs h)), sum_insert (fun h => xb (hh h))]
          simp only [id_eq] at e ⊢
          omega)
    have hy : y ∈ insert x T := eq ▸ mem_insert_self y S
    exact yb (hh ((mem_insert.mp hy).resolve_left (ne_of_gt xy)))
  · obtain ⟨S, hs, T, hh, e⟩ := g
    have ns : x ∉ insert y S := fun h =>
      xb (hs ((mem_insert.mp h).resolve_left (ne_of_lt xy)))
    have eq := inj (insert_subset xa (insert_subset ya (hs.trans ba))) (hh.trans ba)
      (by rw [sum_insert ns, sum_insert (fun h => yb (hs h))]
          simp only [id_eq] at e ⊢
          omega)
    exact xb (hh (eq ▸ mem_insert_self x (insert y S)))

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R2
