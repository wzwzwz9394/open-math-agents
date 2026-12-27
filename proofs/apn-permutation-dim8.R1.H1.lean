-- Credit: @longvvy
import OMAReductions.R_apn_permutation_dim8_R1

open OMA.S_apn_permutation_dim8

private lemma add_self_V (a : V) : a + a = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (a i)

theorem OMA.solution : OMA.R_apn_permutation_dim8_R1.H1 := by
  intro F a ha
  set g : V → V := fun x => F x + F (x + a)
  have hg_inv : ∀ x : V, g (x + a) = g x := by
    intro x
    dsimp only [g]
    rw [add_assoc, add_self_V a, add_zero, add_comm]
  have hne : ∀ x : V, x + a ≠ x := by
    intro x h
    have h0 : a = 0 := by
      have := congrArg (fun v => x + v) h
      rw [← add_assoc, add_self_V x, zero_add] at this
      exact this
    exact ha h0
  have hge2 : ∀ b ∈ Finset.univ.image g,
      2 ≤ (Finset.univ.filter (fun x : V => g x = b)).card := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩
    have hsub : ({x, x + a} : Finset V) ⊆ Finset.univ.filter (fun y : V => g y = g x) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with rfl | rfl
      · rfl
      · exact hg_inv x
    have hpair : ({x, x + a} : Finset V).card = 2 :=
      Finset.card_pair (hne x).symm
    exact le_trans (le_of_eq hpair.symm) (Finset.card_le_card hsub)
  have hcardV : (Finset.univ : Finset V).card = 256 := by
    change Fintype.card (Fin 8 → ZMod 2) = 256
    simp [ZMod.card]
  have hsum : ∑ b ∈ Finset.univ.image g,
      (Finset.univ.filter (fun x : V => g x = b)).card = 256 := by
    rw [← hcardV]
    exact (Finset.card_eq_sum_card_image g Finset.univ).symm
  constructor
  · intro himg b
    change (Finset.univ.filter (fun x : V => g x = b)).card ≤ 2
    by_cases hb : b ∈ Finset.univ.image g
    · have hle : ∑ _c ∈ (Finset.univ.image g).erase b, 2 ≤
          ∑ c ∈ (Finset.univ.image g).erase b,
            (Finset.univ.filter (fun x : V => g x = c)).card :=
        Finset.sum_le_sum fun c hc => hge2 c (Finset.mem_of_mem_erase hc)
      have hsplit := Finset.add_sum_erase (Finset.univ.image g)
        (fun c => (Finset.univ.filter (fun x : V => g x = c)).card) hb
      have hconst : ∑ _c ∈ (Finset.univ.image g).erase b, (2 : ℕ) = 254 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hb, himg]
        norm_num
      omega
    · have hemp : Finset.univ.filter (fun x : V => g x = b) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        exact hb (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      rw [hemp]
      simp
  · intro hle2
    have heq2 : ∀ b ∈ Finset.univ.image g,
        (Finset.univ.filter (fun x : V => g x = b)).card = 2 :=
      fun b hb => le_antisymm (hle2 b) (hge2 b hb)
    have hsum2 : ∑ b ∈ Finset.univ.image g,
        (Finset.univ.filter (fun x : V => g x = b)).card =
        2 * (Finset.univ.image g).card := by
      rw [Finset.sum_congr rfl heq2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
