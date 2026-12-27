import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_HasseWeil_MonoidAlgebra_Patching

private lemma card_quot_le_pow
    (p : ℕ) [Fact p.Prime] (n g d : ℕ) (_hn : 0 < n)
    (B L : Type) [CommRing B] [AddCommGroup L] [Module (ZMod (p ^ n)) L] [Finite L]
    (J K : Ideal B)
    (δ : (Fin g → Multiplicative (ZMod (p ^ n))) →* Module.End (ZMod (p ^ n)) L)
    (ρ : B →+* Module.End (ZMod (p ^ n)) L)
    (f : L →ₗ[ZMod (p ^ n)] (Fin d → ZMod (p ^ n)))
    (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ Submodule.span (ZMod (p ^ n)) {y | ∃ u x, y = δ u x - x})
    (hδ : ∀ u, ∃ b ∈ J, ρ b = δ u - 1)
    (hK : ∀ b ∈ K, ∀ x, f (ρ b x) = 0) :
    let A := ZMod (p ^ n)
    let G := Fin g → Multiplicative A
    let S := MonoidAlgebra A G
    let Y := Set.range (fun u : G => MonoidAlgebra.of A G u - 1)
    ∃ (_ : Module S L) (τ : B →+* Module.End S L),
      Nat.card (L ⧸ (Ideal.span (insert (p : S) Y) • ⊤ : Submodule S L)) ≤ p ^ d ∧
      (∀ a ∈ Y, ∃ b ∈ J, τ b = a • 1) ∧
      ∀ b ∈ K, ∀ x, τ b x ∈ Ideal.span Y • (⊤ : Submodule S L) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let A := ZMod (p ^ n)
  let G := Fin g → Multiplicative A
  let S := MonoidAlgebra A G
  let Y : Set S := Set.range (fun u : G => MonoidAlgebra.of A G u - 1)
  let φS : S →ₐ[A] Module.End A L := MonoidAlgebra.lift A (Module.End A L) G δ
  let modSL : Module S L := Module.compHom L φS.toRingHom
  have hsmul_def : ∀ (s : S) (x : L), s • x = φS s x := fun _ _ => rfl
  have hof_apply : ∀ (u : G), φS (MonoidAlgebra.of A G u) = δ u := fun u =>
    DFunLike.congr_fun ((MonoidAlgebra.lift A (Module.End A L) G).symm_apply_apply δ) u
  have hof_smul : ∀ (u : G) (x : L), MonoidAlgebra.of A G u • x = δ u x := by
    intro u x
    rw [hsmul_def, hof_apply]
  have halg_smul : ∀ (a : A) (x : L), (algebraMap A S a) • x = a • x := by
    intro a x
    rw [hsmul_def, AlgHom.commutes]
    rfl
  have hcomm_δ : ∀ (b : B) (u : G), ρ b * δ u = δ u * ρ b := by
    intro b u
    obtain ⟨b₀, _, hb₀⟩ := hδ u
    have hdu : δ u = ρ b₀ + 1 := by
      rw [hb₀]; abel
    rw [hdu, mul_add, add_mul, mul_one, one_mul, ← map_mul, ← map_mul, mul_comm b b₀]
  have hcomm_S : ∀ (b : B) (s : S), ρ b * φS s = φS s * ρ b := by
    intro b s
    refine MonoidAlgebra.induction_on (motive := fun s : S => ρ b * φS s = φS s * ρ b) s ?_ ?_ ?_
    · intro u
      rw [hof_apply]
      exact hcomm_δ b u
    · intro s₁ s₂ h₁ h₂
      simp only [map_add, mul_add, add_mul, h₁, h₂]
    · intro a s₁ h₁
      rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h₁]
  let τ : B →+* Module.End S L :=
    { toFun := fun b =>
        { toFun := fun x => ρ b x
          map_add' := fun x y => map_add (ρ b) x y
          map_smul' := fun s x => by
            simp only [RingHom.id_apply, hsmul_def]
            have hc := LinearMap.congr_fun (hcomm_S b s) x
            simpa [Module.End.mul_apply] using hc }
      map_one' := by
        ext x
        change ρ 1 x = x
        simp
      map_mul' := fun b₁ b₂ => by
        ext x
        change ρ (b₁ * b₂) x = ρ b₁ (ρ b₂ x)
        simp [map_mul, Module.End.mul_apply]
      map_zero' := by
        ext x
        change ρ 0 x = 0
        simp
      map_add' := fun b₁ b₂ => by
        ext x
        change ρ (b₁ + b₂) x = ρ b₁ x + ρ b₂ x
        simp }
  have hker_le_Y : ∀ y ∈ LinearMap.ker f, y ∈ (Ideal.span Y • ⊤ : Submodule S L) := by
    intro y hy
    have hy' : y ∈ Submodule.span A {z : L | ∃ u x, z = δ u x - x} := hker hy
    let N : Submodule A L :=
      { carrier := (Ideal.span Y • ⊤ : Submodule S L).carrier
        add_mem' := (Ideal.span Y • ⊤ : Submodule S L).add_mem'
        zero_mem' := (Ideal.span Y • ⊤ : Submodule S L).zero_mem'
        smul_mem' := fun a z hz => by
          change a • z ∈ (Ideal.span Y • ⊤ : Submodule S L)
          rw [← halg_smul a z]
          exact Submodule.smul_mem _ _ hz }
    have hsub : Submodule.span A {z : L | ∃ u x, z = δ u x - x} ≤ N := by
      refine Submodule.span_le.mpr ?_
      rintro z ⟨u, x, rfl⟩
      change δ u x - x ∈ (Ideal.span Y • ⊤ : Submodule S L)
      have heq : δ u x - x = (MonoidAlgebra.of A G u - 1) • x := by
        rw [sub_smul, one_smul, hof_smul]
      rw [heq]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨u, rfl⟩) Submodule.mem_top
    exact hsub hy'
  refine ⟨modSL, τ, ?_, ?_, ?_⟩
  · let M : Submodule S L := Ideal.span (insert (p : S) Y) • ⊤
    have hY_le_M : (Ideal.span Y • ⊤ : Submodule S L) ≤ M :=
      Submodule.smul_mono_left (Ideal.span_mono (Set.subset_insert _ _))
    let sec : (Fin d → A) → L := Function.surjInv hf
    have hsec : ∀ w, f (sec w) = w := Function.surjInv_eq hf
    let liftA : (Fin d → ZMod p) → (Fin d → A) := fun v i => ((v i).val : A)
    let ψ : (Fin d → ZMod p) → L ⧸ M := fun v => Submodule.Quotient.mk (sec (liftA v))
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
      let v : Fin d → ZMod p := fun i => ((f x i).val : ZMod p)
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk (sec (liftA v)) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      let w : Fin d → A := fun i => (((f x i).val / p : ℕ) : A)
      have hdiff_f : f (sec (liftA v) - x + (p : A) • sec w) = 0 := by
        rw [map_add, map_sub, map_smul, hsec, hsec]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          liftA, v, w]
        have hval : ((f x i).val : ZMod p).val = (f x i).val % p := ZMod.val_natCast (n := p) _
        rw [hval]
        have hdiv : (f x i).val % p + p * ((f x i).val / p) = (f x i).val :=
          Nat.mod_add_div (f x i).val p
        have hcast : (((f x i).val % p : ℕ) : A) + (p : A) * (((f x i).val / p : ℕ) : A) =
            ((f x i).val : A) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]
        rw [ZMod.natCast_zmod_val] at hcast
        linear_combination hcast
      have hmem_ker : sec (liftA v) - x + (p : A) • sec w ∈ LinearMap.ker f := hdiff_f
      have hmem1 : sec (liftA v) - x + (p : A) • sec w ∈ M := hY_le_M (hker_le_Y _ hmem_ker)
      have hmem2 : (p : A) • sec w ∈ M := by
        have hpS : (p : A) • sec w = (p : S) • sec w := by
          rw [← halg_smul (p : A) (sec w), map_natCast]
        rw [hpS]
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top
      have hsub : (sec (liftA v) - x + (p : A) • sec w) - (p : A) • sec w ∈ M :=
        M.sub_mem hmem1 hmem2
      simpa using hsub
    have hcard : Nat.card (L ⧸ M) ≤ Nat.card (Fin d → ZMod p) :=
      Nat.card_le_card_of_surjective ψ hψ_surj
    have hcard_rhs : Nat.card (Fin d → ZMod p) = p ^ d := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    exact hcard.trans_eq hcard_rhs
  · rintro a ⟨u, rfl⟩
    obtain ⟨b, hbJ, hb⟩ := hδ u
    refine ⟨b, hbJ, ?_⟩
    ext x
    change ρ b x = (MonoidAlgebra.of A G u - 1) • x
    rw [hb, sub_smul, one_smul, hof_smul]
    rfl
  · intro b hbK x
    exact hker_le_Y (ρ b x) (hK b hbK x)

end OMA.P_HasseWeil_MonoidAlgebra_Patching

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  fun p _ n g d hn B L _ _ _ _ J K δ ρ f hf hker hδ hK =>
    OMA.P_HasseWeil_MonoidAlgebra_Patching.card_quot_le_pow p n g d hn B L J K δ ρ f hf hker hδ hK
