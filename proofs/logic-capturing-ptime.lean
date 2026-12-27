import OMAStatements.S_logic_capturing_ptime
import Mathlib

namespace OMA.S_logic_capturing_ptime

/-! ### Section 1: Finite Knaster–Tarski Fixed-Point Convergence (`lfpFin`) -/

/-- The Kleene chain `F^[t] ∅` of a monotone operator is constant from `|α|` steps on. -/
lemma iterate_ge {α : Type*} [Fintype α] (F : Finset α → Finset α) (hF : IsMonotoneOp F)
    (T : ℕ) (hT : Fintype.card α ≤ T) : F^[T] ∅ = lfpFin F := by
  have hc : ∀ t, F^[t] ∅ ⊆ F (F^[t] ∅) := fun t => by
    induction t with
    | zero => exact Finset.empty_subset _
    | succ t ih => rw [Function.iterate_succ_apply']; exact hF ih
  have key : ∀ t, F (F^[t] ∅) = F^[t] ∅ → ∀ s ≥ t, F^[s] ∅ = F^[t] ∅ := fun t h s hs => by
    rw [← Nat.sub_add_cancel hs, Function.iterate_add_apply, Function.iterate_fixed h]
  obtain ⟨t, ht, h⟩ : ∃ t ≤ Fintype.card α, F (F^[t] ∅) = F^[t] ∅ := by
    by_contra! hno
    have : ∀ t ≤ Fintype.card α + 1, t ≤ (F^[t] ∅).card := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        intro h
        rw [Function.iterate_succ_apply']
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hc t, (hno t (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have := (this _ le_rfl).trans (Finset.card_le_univ _)
    omega
  exact (key t h T (by omega)).trans (key t h _ ht).symm

/-- Part 1: `lfpFin F = F^[|α|] ∅` is the exact least fixed point of any monotone operator `F`. -/
theorem lfpFin_spec {α : Type*} [Fintype α] (F : Finset α → Finset α) (hF : IsMonotoneOp F) :
    F (lfpFin F) = lfpFin F ∧ ∀ S, F S ⊆ S → lfpFin F ⊆ S := by
  have hm : Monotone F := hF
  exact ⟨(Function.iterate_succ_apply' F _ ∅).symm.trans (iterate_ge F hF _ (Nat.le_succ _)),
    fun S hS => (hm.iterate _ (Finset.empty_subset S)).trans
      (hm.antitone_iterate_of_map_le hS (Nat.zero_le _))⟩

/-! ### Section 2: Monotonicity of `FOLFP` Evaluation -/

/-- Helper step operator for `lfp`. -/
noncomputable def lfpStep {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) (S : Finset (Fin k → Fin n)) : Finset (Fin k → Fin n) :=
  @Finset.filter _ (fun τ => eval E (Fin.cons S env) τ φ)
    (fun _ => Classical.propDecidable _) Finset.univ

lemma mem_lfpStep_iff {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) (S : Finset (Fin k → Fin n)) (τ : Fin k → Fin n) :
    τ ∈ lfpStep E env φ S ↔ eval E (Fin.cons S env) τ φ := by
  simp [lfpStep]

/-- Every `FOLFP` formula is monotone in all relation variables in `env`. -/
lemma eval_mono {k n : ℕ} (E : FinGraph n) :
    ∀ {m : ℕ} (φ : FOLFP k m) {env₁ env₂ : Fin m → Finset (Fin k → Fin n)} ρ,
      eval E env₁ ρ φ → (∀ r, env₁ r ⊆ env₂ r) → eval E env₂ ρ φ
  | _, .eq _ _, _, _, _, h, _ | _, .neq _ _, _, _, _, h, _ | _, .edge _ _, _, _, _, h, _
  | _, .nedge _ _, _, _, _, h, _ => h
  | _, .rvar r _, _, _, _, h, hs => hs r h
  | _, .conj φ ψ, _, _, ρ, h, hs => ⟨eval_mono E φ ρ h.1 hs, eval_mono E ψ ρ h.2 hs⟩
  | _, .disj φ ψ, _, _, ρ, h, hs => h.imp (eval_mono E φ ρ · hs) (eval_mono E ψ ρ · hs)
  | _, .ex _ φ, _, _, _, h, hs => h.imp fun _ h => eval_mono E φ _ h hs
  | _, .all _ φ, _, _, _, h, hs => fun a => eval_mono E φ _ (h a) hs
  | _, .lfp φ σ, env₁, env₂, ρ, h, hs => by
    have : ∀ t, (lfpStep E env₁ φ)^[t] ∅ ⊆ (lfpStep E env₂ φ)^[t] ∅ := fun t => by
      induction t with
      | zero => exact subset_rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        intro τ hτ
        rw [mem_lfpStep_iff] at hτ ⊢
        exact eval_mono E φ τ hτ (Fin.forall_fin_succ.2 ⟨ih, hs⟩)
    exact this _ h

lemma lfpStep_mono {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) : IsMonotoneOp (lfpStep E env φ) := fun _ _ hS τ hτ => by
  rw [mem_lfpStep_iff] at hτ ⊢
  exact eval_mono E φ τ hτ (Fin.forall_fin_succ.2 ⟨hS, fun _ => subset_rfl⟩)

/-! ### Section 3: Invariance of `FO(LFP)` under back-and-forth systems -/

/-- If a relation `R` between assignments on two structures respects atomic formulas and
substitutions and has the back-and-forth property, every formula takes the same value on
`R`-related assignments (for `R`-compatible relation environments). -/
lemma eval_sim {k n₁ n₂ : ℕ} {E₁ : FinGraph n₁} {E₂ : FinGraph n₂}
    (R : (Fin k → Fin n₁) → (Fin k → Fin n₂) → Prop)
    (hR : ∀ ρ₁ ρ₂, R ρ₁ ρ₂ →
      (∀ i j, (ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j) ∧ E₁ (ρ₁ i) (ρ₁ j) = E₂ (ρ₂ i) (ρ₂ j)) ∧
      (∀ σ, R (ρ₁ ∘ σ) (ρ₂ ∘ σ)) ∧
      ∀ x, (∀ a, ∃ b, R (Function.update ρ₁ x a) (Function.update ρ₂ x b)) ∧
        ∀ b, ∃ a, R (Function.update ρ₁ x a) (Function.update ρ₂ x b)) :
    ∀ {m} (φ : FOLFP k m) (env₁ : Fin m → Finset (Fin k → Fin n₁))
      (env₂ : Fin m → Finset (Fin k → Fin n₂)) ρ₁ ρ₂, R ρ₁ ρ₂ →
      (∀ r τ₁ τ₂, R τ₁ τ₂ → (τ₁ ∈ env₁ r ↔ τ₂ ∈ env₂ r)) →
      (eval E₁ env₁ ρ₁ φ ↔ eval E₂ env₂ ρ₂ φ)
  | _, .eq i j, _, _, _, _, h, _ | _, .neq i j, _, _, _, _, h, _
  | _, .edge i j, _, _, _, _, h, _ | _, .nedge i j, _, _, _, _, h, _ => by
    simp [eval, (hR _ _ h).1 i j]
  | _, .rvar r σ, _, _, _, _, h, hc => hc r _ _ ((hR _ _ h).2.1 σ)
  | _, .conj φ ψ, _, _, _, _, h, hc =>
    and_congr (eval_sim R hR φ _ _ _ _ h hc) (eval_sim R hR ψ _ _ _ _ h hc)
  | _, .disj φ ψ, _, _, _, _, h, hc =>
    or_congr (eval_sim R hR φ _ _ _ _ h hc) (eval_sim R hR ψ _ _ _ _ h hc)
  | _, .ex x φ, _, _, _, _, h, hc =>
    ⟨fun ⟨a, ha⟩ => let ⟨b, hb⟩ := ((hR _ _ h).2.2 x).1 a
      ⟨b, (eval_sim R hR φ _ _ _ _ hb hc).1 ha⟩,
     fun ⟨b, hb⟩ => let ⟨a, ha⟩ := ((hR _ _ h).2.2 x).2 b
      ⟨a, (eval_sim R hR φ _ _ _ _ ha hc).2 hb⟩⟩
  | _, .all x φ, _, _, _, _, h, hc =>
    ⟨fun H b => let ⟨a, ha⟩ := ((hR _ _ h).2.2 x).2 b
      (eval_sim R hR φ _ _ _ _ ha hc).1 (H a),
     fun H a => let ⟨b, hb⟩ := ((hR _ _ h).2.2 x).1 a
      (eval_sim R hR φ _ _ _ _ hb hc).2 (H b)⟩
  | _, .lfp φ σ, env₁, env₂, ρ₁, ρ₂, h, hc => by
    let F₁ := lfpStep E₁ env₁ φ
    let F₂ := lfpStep E₂ env₂ φ
    have H : ∀ t τ₁ τ₂, R τ₁ τ₂ → (τ₁ ∈ F₁^[t] ∅ ↔ τ₂ ∈ F₂^[t] ∅) := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        intro τ₁ τ₂ hτ
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          mem_lfpStep_iff, mem_lfpStep_iff]
        exact eval_sim R hR φ _ _ τ₁ τ₂ hτ (Fin.forall_fin_succ.2 ⟨ih, hc⟩)
    have := H (max (Fintype.card (Fin k → Fin n₁)) (Fintype.card (Fin k → Fin n₂))) _ _
      ((hR _ _ h).2.1 σ)
    rwa [iterate_ge F₁ (lfpStep_mono _ _ _) _ (le_max_left _ _),
      iterate_ge F₂ (lfpStep_mono _ _ _) _ (le_max_right _ _)] at this

/-! ### Section 4: `FO(LFP)` Expressive Power (`s-t` Reachability) -/

open Classical in
/-- Part 3: `reachFormula` defines exact directed graph reachability (`Relation.ReflTransGen`). -/
theorem reachFormula_spec (n : ℕ) (E : FinGraph n) (u v w : Fin n) :
    eval E Fin.elim0 ![u, v, w] reachFormula ↔
      Relation.ReflTransGen (fun a b => E a b = true) u v := by
  let F := lfpStep E Fin.elim0
    (.disj (.eq 0 1) (.ex 2 (.conj (.edge 0 2) (.rvar 0 ![2, 1, 2]))) : FOLFP 3 1)
  obtain ⟨h₁, h₂⟩ := lfpFin_spec F (lfpStep_mono _ _ _)
  have hF : ∀ S (τ : Fin 3 → Fin n),
      τ ∈ F S ↔ τ 0 = τ 1 ∨ ∃ z, E (τ 0) z = true ∧ ![z, τ 1, z] ∈ S := fun S τ => by
    have : ∀ z, Function.update τ 2 z ∘ ![2, 1, 2] = ![z, τ 1, z] := fun z => by
      ext i; fin_cases i <;> rfl
    simp [F, mem_lfpStep_iff, eval, this]
  show ![u, v, w] ∈ lfpFin F ↔ _
  refine ⟨fun h => (Finset.mem_filter.1 (h₂ (Finset.univ.filter fun τ =>
    Relation.ReflTransGen (fun a b => E a b = true) (τ 0) (τ 1)) (fun τ hτ => Finset.mem_filter.2
      ⟨Finset.mem_univ _, by
        rcases (hF _ τ).1 hτ with h | ⟨z, hz, h⟩
        · rw [h]
        · exact .head hz (Finset.mem_filter.1 h).2⟩) h)).2, fun h => ?_⟩
  induction h using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl => rw [← h₁, hF]; exact .inl rfl
  | head h _ ih => rw [← h₁, hF]; exact .inr ⟨_, h, ih _⟩

/-! ### Section 5: Chandra–Harel / Immerman Unordered Parity (`EVEN`) Inexpressibility -/

/-- Key back-and-forth extension lemma on unordered pure sets `Fin n₁, Fin n₂` (`n₂ ≥ k`):
every 1-variable update of `ρ₁` can be matched by a 1-variable update of `ρ₂` preserving
equality type. -/
lemma extend_sameEqType {k n₁ n₂ : ℕ} (hn₂ : k ≤ n₂)
    {ρ₁ : Fin k → Fin n₁} {ρ₂ : Fin k → Fin n₂} (hρ : SameEqType ρ₁ ρ₂)
    (x : Fin k) (a : Fin n₁) :
    ∃ b, SameEqType (Function.update ρ₁ x a) (Function.update ρ₂ x b) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ≠ x, (ρ₁ i = a ↔ ρ₂ i = b) := by
    by_cases h : ∃ i ≠ x, ρ₁ i = a
    · obtain ⟨i, -, rfl⟩ := h
      exact ⟨ρ₂ i, fun j _ => hρ j i⟩
    · obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
        ((Finset.card_image_le (f := ρ₂)).trans_lt
          ((Finset.card_erase_lt_of_mem (Finset.mem_univ x)).trans_le (by simpa using hn₂)))
      exact ⟨b, fun i hi => iff_of_false (fun e => h ⟨i, hi, e⟩)
        fun e => hb (Finset.mem_image.2 ⟨i, by simpa using hi, e⟩)⟩
  refine ⟨b, fun u v => ?_⟩
  by_cases hu : u = x <;> by_cases hv : v = x
  · simp [hu, hv]
  · simp only [hu, Function.update_self, Function.update_of_ne hv]
    exact eq_comm.trans ((hb v hv).trans eq_comm)
  · simp only [hv, Function.update_self, Function.update_of_ne hu]
    exact hb u hu
  · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
    exact hρ u v

/-- Part 4a: Unordered pure-set invariance of `FOLFP k 0` across all sizes `n₁, n₂ ≥ k`. -/
theorem emptyGraph_collapse {k n₁ n₂ : ℕ} (h₁ : k ≤ n₁) (h₂ : k ≤ n₂)
    (φ : FOLFP k 0) (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂) (hρ : SameEqType ρ₁ ρ₂) :
    eval (emptyGraph n₁) Fin.elim0 ρ₁ φ ↔ eval (emptyGraph n₂) Fin.elim0 ρ₂ φ :=
  eval_sim SameEqType (by
    exact fun _ _ h => ⟨fun i j => ⟨h i j, rfl⟩, fun σ i j => h (σ i) (σ j),
      fun x => ⟨extend_sameEqType h₂ h x, fun b =>
        (extend_sameEqType h₁ (fun i j => (h i j).symm) x b).imp fun _ ha i j => (ha i j).symm⟩⟩)
    φ _ _ ρ₁ ρ₂ hρ (·.elim0)

end OMA.S_logic_capturing_ptime

theorem OMA.solution :
    type_of% @OMA.S_logic_capturing_ptime.main :=
  ⟨fun _ _ _ => OMA.S_logic_capturing_ptime.lfpFin_spec,
    fun _ _ _ _ _ e he φ ρ => OMA.S_logic_capturing_ptime.eval_sim (fun ρ₁ ρ₂ => e ∘ ρ₁ = ρ₂)
      (by
        rintro ρ _ rfl
        exact ⟨fun i j => ⟨e.injective.eq_iff.symm, (he _ _).symm⟩, fun _ => rfl,
          fun x => ⟨fun a => ⟨e a, Function.comp_update _ _ _ _⟩,
            fun b => ⟨e.symm b, by simp [Function.comp_update]⟩⟩⟩)
      φ _ _ ρ _ rfl (·.elim0),
    OMA.S_logic_capturing_ptime.reachFormula_spec,
    fun _ _ _ => OMA.S_logic_capturing_ptime.emptyGraph_collapse,
    fun ⟨k, φ, h⟩ => by
      have := OMA.S_logic_capturing_ptime.emptyGraph_collapse le_rfl k.le_succ φ id
        Fin.castSucc fun _ _ => Fin.castSucc_inj.symm
      rw [h, h] at this
      exact iff_not_self (this.trans Nat.even_add_one)⟩
