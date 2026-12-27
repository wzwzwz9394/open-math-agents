import OMAStatements.S_mo_177534
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hN _ _ _ ρ hirr ⟨v, hv0, hv⟩
  let W : Submodule k V :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      add_mem' := by
        intro a b ha hb n hn
        simp [ha n hn, hb n hn]
      zero_mem' := by
        intro n hn
        simp
      smul_mem' := by
        intro c a ha n hn
        simp [ha n hn] }
  have hinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have hn' : g⁻¹ * n * g ∈ N := by
      have := hN.conj_mem n hn g⁻¹
      simpa using this
    have key : n * g = g * (g⁻¹ * n * g) := by group
    have e1 : ρ n (ρ g w) = ρ (n * g) w := by rw [map_mul]; rfl
    rw [e1, key, map_mul, Module.End.mul_apply, hw _ hn']
  have hall : W = ⊤ := by
    rcases hirr W hinv with h | h
    · exfalso
      apply hv0
      have : v ∈ W := hv
      rw [h] at this
      simpa using this
    · exact h
  have h1 : ∀ n ∈ N, ∀ v : V, ρ n v = v := by
    intro n hn w
    have : w ∈ W := by rw [hall]; trivial
    exact this n hn
  refine ⟨h1, QuotientGroup.lift N ρ ?_, fun g => rfl⟩
  intro n hn
  rw [MonoidHom.mem_ker]
  ext w
  exact h1 n hn w
