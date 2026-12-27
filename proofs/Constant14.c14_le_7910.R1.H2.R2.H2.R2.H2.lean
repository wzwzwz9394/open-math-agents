import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2

/-! The backward search rules characterize provability in ZFC. -/
-- Credit: @bigdegenenergy

section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

private abbrev Ctx14 := Sequent ℒₛₑₜ

private def neg14 (a : SetTheorySentence) : Proposition ℒₛₑₜ := Rewriting.emb (∼a)

private theorem shiftQ14 {n : ℕ} : (Rew.shift : SyntacticRew ℒₛₑₜ n n).q = Rew.shift :=
  DFunLike.ext _ _ fun t => by
    cases t with
    | bvar i => cases i using Fin.cases <;> rfl
    | fvar => rfl
    | func f => cases f

private theorem embQ14 {n : ℕ} : (Rew.emb : Rew ℒₛₑₜ Empty n ℕ n).q = Rew.emb :=
  DFunLike.ext _ _ fun t => by
    cases t with
    | bvar i => cases i using Fin.cases <;> rfl
    | fvar i => cases i
    | func f => cases f

private theorem term14 {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    (Rew.shift : SyntacticRew ℒₛₑₜ n n) (Rew.emb t) = Rew.emb t := by
  cases t with
  | bvar => rfl
  | fvar i => cases i
  | func f => cases f

private theorem shiftEmb14 {n : ℕ} (φ : SetTheorySemisentence n) :
    Semiformula.rewAux Rew.shift (Semiformula.rewAux Rew.emb φ) = Semiformula.rewAux Rew.emb φ := by
  induction φ with
  | and _ _ a b => exact congrArg₂ Semiformula.and a b
  | or _ _ a b => exact congrArg₂ Semiformula.or a b
  | _ => simp [Semiformula.rewAux, shiftQ14, embQ14, term14, Function.comp_def, *]

private theorem shiftsPrem14 (Γ : Ctx14) (A : Multiset SetTheorySentence) :
    (Γ + A.map neg14)⁺ = Γ⁺ + A.map neg14 :=
  (Multiset.map_add _ _ _).trans (congrArg (_ + ·)
    ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun a _ => shiftEmb14 (∼a))))

private theorem seq14 (σ : SetTheorySentence) (A : Multiset SetTheorySentence) :
    (⦃σ⦄ + ∼A).map (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ) =
      (⦃Rewriting.emb σ⦄ : Ctx14) + A.map neg14 :=
  (Multiset.map_add _ _ _).trans (congrArg (_ + ·) (Multiset.map_map _ _ _))

private theorem mem14 {Γ : Ctx14} {x} : x ∈ Γ + ⦃x⦄ := by simp [Multiset.atom]

private theorem sub14 {Γ Δ X Y : Ctx14} (h : Γ + Y ⊆ Δ) :
    Γ + X ⊆ Δ + X ∧ Y + X ⊆ Δ + X ∧ Γ⁺ + X ⊆ Δ⁺ + X := by
  have g : Γ⁺ ⊆ Δ⁺ := Multiset.map_subset_map fun _ x => h (Multiset.subset_add_left x)
  refine ⟨?_, ?_, ?_⟩ <;> intro x <;> have := @h x <;> have := @g x <;>
    simp only [Multiset.mem_add] at * <;> tauto

private def wk14 {Γ X : Ctx14} {A B : Multiset SetTheorySentence}
    (d : Derivation (Γ + X + A.map neg14)) (h : A ⊆ B) : Derivation (Γ + B.map neg14 + X) :=
  d.contraction fun x => by
    have : x ∈ A.map neg14 → x ∈ B.map neg14 := fun g => Multiset.map_subset_map h g
    simp only [Multiset.mem_add] at *
    tauto

private def ab14 {Γ P : Ctx14} {x} (h : x ∈ Γ) (d : Derivation (Γ + P + ⦃x⦄)) :
    Derivation (Γ + P) :=
  d.contraction fun _ g => (Multiset.mem_add.1 g).elim id fun g =>
    Multiset.mem_add.2 (.inl (Multiset.mem_singleton.1 g ▸ h))

theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2.H2 := by
  intro σ
  constructor
  · intro h
    obtain ⟨A, hA, ⟨d⟩⟩ := h (fun Γ => ∃ A : Multiset SetTheorySentence, (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧
        Nonempty (Derivation (Γ + A.map neg14)))
      ⟨fun Γ h => ⟨0, by simp, ⟨Derivation.verum.contraction (by simpa [Multiset.atom] using h)⟩⟩,
      fun Γ k r v h₁ h₂ => ⟨0, by simp,
        ⟨(Derivation.identity r v).contraction (by simp [Multiset.atom, h₁, h₂])⟩⟩,
      fun Γ φ ψ h ⟨A, hA, ⟨d⟩⟩ => ⟨A, hA, ⟨ab14 h (.or (wk14 d fun _ => id))⟩⟩,
      fun Γ φ ψ h ⟨A, hA, ⟨d⟩⟩ ⟨B, hB, ⟨e⟩⟩ =>
        ⟨A + B, fun a g => (Multiset.mem_add.1 g).elim (hA a) (hB a),
          ⟨ab14 h (.and (wk14 d Multiset.subset_add_left) (wk14 e Multiset.subset_add_right))⟩⟩,
      fun Γ φ h ⟨A, hA, ⟨d⟩⟩ =>
        ⟨A, hA, ⟨ab14 h (.all (by rw [shiftsPrem14]; exact wk14 d fun _ => id))⟩⟩,
      fun Γ φ t h ⟨A, hA, ⟨d⟩⟩ => ⟨A, hA, ⟨ab14 h (.exs (wk14 d fun _ => id))⟩⟩,
      fun Γ φ ⟨A, hA, ⟨d⟩⟩ ⟨B, hB, ⟨e⟩⟩ =>
        ⟨A + B, fun a g => (Multiset.mem_add.1 g).elim (hA a) (hB a),
          ⟨(Derivation.cut (wk14 d Multiset.subset_add_left)
            (wk14 e Multiset.subset_add_right)).contraction fun _ g => (Multiset.mem_add.1 g).elim id id⟩⟩,
      fun Γ a ha ⟨A, hA, ⟨d⟩⟩ => ⟨a ::ₘ A, Multiset.forall_mem_cons.2 ⟨ha, hA⟩,
        ⟨by simpa [Multiset.atom, add_assoc] using show Derivation (Γ + ⦃neg14 a⦄ + _) from d⟩⟩⟩
    exact ⟨⟨A, hA, Eq.mpr (congrArg Derivation (seq14 σ A)) d⟩⟩
  · rintro ⟨⟨A, hA, d⟩⟩ C ⟨t, i, o, n, l, e, c, p⟩
    have k : ∀ {Γ : Ctx14}, Derivation Γ → ∀ Δ, Γ ⊆ Δ → C Δ := by
      intro Γ d
      induction d with
      | identity r v => exact fun Δ h => i Δ _ r v (h (by simp [Multiset.atom])) (h mem14)
      | cut _ _ a b => exact fun Δ h => c Δ _ (a _ (sub14 h).1) (b _ (sub14 h).2.1)
      | contraction _ g a => exact fun Δ h => a Δ fun _ x => h (g x)
      | verum => exact fun Δ h => t Δ (h (by simp [Multiset.atom]))
      | or _ a => exact fun Δ h => o Δ _ _ (h mem14) (a _ (sub14 h).1)
      | and _ _ a b => exact fun Δ h => n Δ _ _ (h mem14) (a _ (sub14 h).1) (b _ (sub14 h).1)
      | all _ a => exact fun Δ h => l Δ _ (h mem14) (a _ (sub14 h).2.2)
      | exs _ a => exact fun Δ h => e Δ _ _ (h mem14) (a _ (sub14 h).1)
    suffices ∀ A : Multiset SetTheorySentence, (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) → ∀ Γ, C (Γ + A.map neg14) → C Γ from
      this A hA _ (k d _ (Multiset.subset_of_le (seq14 σ A).le))
    intro A
    induction A using Multiset.induction with
    | empty => simp
    | @cons a A ih =>
      exact fun h Γ g => p Γ a (h a (by simp)) (ih (fun b hb => h b (by simp [hb])) _
        (by simpa [Multiset.atom, add_assoc] using g : C (Γ + ⦃neg14 a⦄ + _)))

end
