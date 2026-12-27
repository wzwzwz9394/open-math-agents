import OMAReductions.R_minc_marcus_block_permanent_inequality_R1
import Mathlib

/-!
# Proof of `minc-marcus-block-permanent-inequality.R1.H1`

For a `2 × 2` block Hermitian PSD matrix `A = [[B, C], [Cᴴ, D]]` with `k × k` blocks (`k ≥ 3`),
partitioning permutations `σ ∈ S_{2k}` by the crossing count `r = |{i : σ(0, i).1 = 1}|` gives
`per A - per G = ∑_{r=1}^{k-1} P_r`, where
`P_r = ∑_{|S|=|T|=|U|=|V|=r} per(B[Sᶜ, Tᶜ]) · per(C[S, V]) · star(per(C[T, U])) · per(D[Uᶜ, Vᶜ])`.

Factoring `B = U_Bᴴ U_B` and `D = U_Dᴴ U_D` via the spectral theorem gives Gram representations
of `per(B[Sᶜ, Tᶜ])` and `per(D[Uᶜ, Vᶜ])` indexed by `f, g : Fin (k - r) → Fin k`, turning each
`P_r` directly into a nonnegative sum of squared norms:
`P_r = ((k - r)!)⁻² · ∑_{f, g} ‖∑_{S, V} star(α_{f, S}) · per(C[S, V]) · β_{g, V}‖² ≥ 0`.

When `B` and `D` are positive definite, `U_B` and `U_D` are invertible; at `r = 1` (`1 ≤ k - 1`
since `k ≥ 3`), `P_1 = 0` lets us contract with `conj(W_B^{⊗(k-1)})` and `W_D^{⊗(k-1)}` to isolate
every single entry `C s₀ v₀ = 0`, proving `C = 0` and `Cᴴ = 0`.
-/

namespace OMA.MMH1

open Matrix Finset OMA.S_minc_marcus_block_permanent_inequality
open scoped ComplexOrder Classical

/-- Permanent of a rectangular submatrix indexed by two finsets `S, T ⊆ Fin k`. -/
noncomputable def permBij {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (S T : Finset (Fin k)) : ℂ :=
  ∑ e : {x : Fin k // x ∈ S} ≃ {x : Fin k // x ∈ T}, ∏ i : {x : Fin k // x ∈ S}, X i.1 (e i).1

lemma permBij_univ {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) :
    permBij X univ univ = Matrix.permanent X := by
  unfold permBij Matrix.permanent
  let uEquiv : Fin k ≃ {x : Fin k // x ∈ (univ : Finset (Fin k))} :=
    { toFun := fun i => ⟨i, mem_univ i⟩
      invFun := fun i => i.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eEquiv : ({x : Fin k // x ∈ (univ : Finset (Fin k))} ≃ {x : Fin k // x ∈ (univ : Finset (Fin k))}) ≃
      Equiv.Perm (Fin k) :=
    { toFun := fun e => uEquiv.trans (e.trans uEquiv.symm)
      invFun := fun σ => uEquiv.symm.trans (σ.trans uEquiv)
      left_inv := fun e => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  have h1 : (∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, X (σ i) i) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, X i (σ i) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun σ =>
      Fintype.prod_equiv σ _ _ fun i => by simp
  rw [h1]
  refine Fintype.sum_equiv eEquiv _ _ fun e => ?_
  refine Fintype.prod_equiv uEquiv.symm _ _ fun i => ?_
  simp [eEquiv, uEquiv]

lemma permBij_empty {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) :
    permBij X ∅ ∅ = 1 := by
  unfold permBij
  have : Unique ({x : Fin k // x ∈ (∅ : Finset (Fin k))} ≃ {x : Fin k // x ∈ (∅ : Finset (Fin k))}) :=
    { default := Equiv.refl _
      uniq := fun e => by ext ⟨x, hx⟩; exact (notMem_empty x hx).elim }
  rw [Fintype.sum_unique]
  simp

lemma permBij_singleton {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (s v : Fin k) :
    permBij X {s} {v} = X s v := by
  unfold permBij
  let e0 : {x : Fin k // x ∈ ({s} : Finset (Fin k))} ≃ {x : Fin k // x ∈ ({v} : Finset (Fin k))} :=
    { toFun := fun _ => ⟨v, mem_singleton_self v⟩
      invFun := fun _ => ⟨s, mem_singleton_self s⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (mem_singleton.mp hx).symm
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (mem_singleton.mp hy).symm }
  rw [Finset.sum_eq_single e0]
  · rw [Finset.prod_eq_single ⟨s, mem_singleton_self s⟩]
    · rfl
    · rintro ⟨x, hx⟩ _ hne; exact (hne (Subtype.ext (mem_singleton.mp hx))).elim
    · intro h; exact (h (mem_univ _)).elim
  · intro e _ hne
    exfalso; apply hne
    apply Equiv.ext; rintro ⟨x, hx⟩
    exact Subtype.ext (mem_singleton.mp (e ⟨x, hx⟩).2)
  · intro h; exact (h (mem_univ e0)).elim

lemma permBij_conjTranspose {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (S T : Finset (Fin k)) :
    permBij Xᴴ T S = star (permBij X S T) := by
  unfold permBij
  rw [star_sum]
  let symmE : ({x : Fin k // x ∈ T} ≃ {x : Fin k // x ∈ S}) ≃
      ({x : Fin k // x ∈ S} ≃ {x : Fin k // x ∈ T}) :=
    { toFun := fun e => e.symm
      invFun := fun e => e.symm
      left_inv := fun e => e.symm_symm
      right_inv := fun e => e.symm_symm }
  refine Fintype.sum_equiv symmE _ _ fun e => ?_
  rw [star_prod]
  refine Fintype.prod_equiv e _ _ fun j => ?_
  simp [Matrix.conjTranspose_apply, symmE]

/-- `r`-element subsets of `Fin k`. -/
abbrev Sub (k r : ℕ) := {S : Finset (Fin k) // S.card = r}

private lemma sum2_mul {α β : Type*} [Fintype α] [Fintype β]
    (f1 : α → ℂ) (f2 : β → ℂ) :
    (∑ a : α, ∑ b : β, f1 a * f2 b) = (∑ a : α, f1 a) * (∑ b : β, f2 b) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum4_mul {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f1 : α → ℂ) (f2 : β → ℂ) (f3 : γ → ℂ) (f4 : δ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f1 a * f2 b * f3 c * f4 d) =
      (∑ a : α, f1 a) * (∑ b : β, f2 b) * (∑ c : γ, f3 c) * (∑ d : δ, f4 d) := by
  have h1 : ∀ a b c, (∑ d : δ, f1 a * f2 b * f3 c * f4 d) =
      (f1 a * f2 b * f3 c) * (∑ d : δ, f4 d) := fun a b c => (Finset.mul_sum ..).symm
  simp_rw [h1, ← Finset.sum_mul]
  congr 1
  have h2 : ∀ a b, (∑ c : γ, f1 a * f2 b * f3 c) =
      (f1 a * f2 b) * (∑ c : γ, f3 c) := fun a b => (Finset.mul_sum ..).symm
  simp_rw [h2, ← Finset.sum_mul]
  congr 1
  exact sum2_mul f1 f2

/-- Domain indexing the block-crossing decomposition of `Equiv.Perm (Fin 2 × Fin k)`. -/
private abbrev BlockDom (k : ℕ) :=
  Σ (r : Fin (k + 1)) (S : Sub k r.1) (T : Sub k r.1) (U : Sub k r.1) (V : Sub k r.1),
    ({i : Fin k // i ∈ S.1ᶜ} ≃ {j : Fin k // j ∈ T.1ᶜ}) ×
    ({i : Fin k // i ∈ S.1} ≃ {j : Fin k // j ∈ V.1}) ×
    ({i : Fin k // i ∈ U.1} ≃ {j : Fin k // j ∈ T.1}) ×
    ({i : Fin k // i ∈ U.1ᶜ} ≃ {j : Fin k // j ∈ V.1ᶜ})

/-- Assemble a permutation of `Fin 2 × Fin k` from its four block bijections. -/
private noncomputable def buildBlockPerm {k : ℕ} : BlockDom k → Equiv.Perm (Fin 2 × Fin k) :=
  fun ⟨_, S, T, U, V, e1, e2, e3, e4⟩ =>
    { toFun := fun ⟨b, i⟩ =>
        if b = 0 then
          if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1)
        else
          if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)
      invFun := fun ⟨b, j⟩ =>
        if b = 0 then
          if h : j ∈ T.1 then (1, (e3.symm ⟨j, h⟩).1) else (0, (e1.symm ⟨j, mem_compl.mpr h⟩).1)
        else
          if h : j ∈ V.1 then (0, (e2.symm ⟨j, h⟩).1) else (1, (e4.symm ⟨j, mem_compl.mpr h⟩).1)
      left_inv := fun ⟨b, i⟩ => by
        fin_cases b
        · by_cases h : i ∈ S.1
          · simp [h, (e2 ⟨i, h⟩).2]
          · have h' : (e1 ⟨i, mem_compl.mpr h⟩).1 ∉ T.1 := mem_compl.mp (e1 ⟨i, mem_compl.mpr h⟩).2
            simp [h, h']
        · by_cases h : i ∈ U.1
          · simp [h, (e3 ⟨i, h⟩).2]
          · have h' : (e4 ⟨i, mem_compl.mpr h⟩).1 ∉ V.1 := mem_compl.mp (e4 ⟨i, mem_compl.mpr h⟩).2
            simp [h, h']
      right_inv := fun ⟨b, j⟩ => by
        fin_cases b
        · by_cases h : j ∈ T.1
          · simp [h, (e3.symm ⟨j, h⟩).2]
          · have h' : (e1.symm ⟨j, mem_compl.mpr h⟩).1 ∉ S.1 := mem_compl.mp (e1.symm ⟨j, mem_compl.mpr h⟩).2
            simp [h, h']
        · by_cases h : j ∈ V.1
          · simp [h, (e2.symm ⟨j, h⟩).2]
          · have h' : (e4.symm ⟨j, mem_compl.mpr h⟩).1 ∉ U.1 := mem_compl.mp (e4.symm ⟨j, mem_compl.mpr h⟩).2
            simp [h, h'] }

private lemma buildBlockPerm_bijective {k : ℕ} : Function.Bijective (@buildBlockPerm k) := by
  let build := @buildBlockPerm k
  constructor
  · rintro ⟨r1, S1, T1, U1, V1, e11, e12, e13, e14⟩ ⟨r2, S2, T2, U2, V2, e21, e22, e23, e24⟩ heq
    have hS : S1.1 = S2.1 := by
      ext i
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (0, i)).1) heq
      dsimp [buildBlockPerm] at hf
      constructor <;> intro hi
      · by_contra h2; simp [hi, h2] at hf
      · by_contra h1; simp [h1, hi] at hf
    have hU : U1.1 = U2.1 := by
      ext j
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (1, j)).1) heq
      dsimp [buildBlockPerm] at hf
      constructor <;> intro hj
      · by_contra h2; simp [hj, h2] at hf
      · by_contra h1; simp [h1, hj] at hf
    have hT : T1.1 = T2.1 := by
      ext j
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ.symm (0, j)).1) heq
      dsimp [buildBlockPerm] at hf
      constructor <;> intro hj
      · by_contra h2; simp [hj, h2] at hf
      · by_contra h1; simp [h1, hj] at hf
    have hV : V1.1 = V2.1 := by
      ext j
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ.symm (1, j)).1) heq
      dsimp [buildBlockPerm] at hf
      constructor <;> intro hj
      · by_contra h2; simp [hj, h2] at hf
      · by_contra h1; simp [h1, hj] at hf
    have hr : r1 = r2 := Fin.ext (by rw [← S1.2, hS, S2.2])
    subst hr
    have hS' : S1 = S2 := Subtype.ext hS; subst hS'
    have hT' : T1 = T2 := Subtype.ext hT; subst hT'
    have hU' : U1 = U2 := Subtype.ext hU; subst hU'
    have hV' : V1 = V2 := Subtype.ext hV; subst hV'
    have he1 : e11 = e21 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (0, i)).2) heq
      dsimp [buildBlockPerm] at hf
      simpa [mem_compl.mp hi] using hf)
    have he2 : e12 = e22 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (0, i)).2) heq
      dsimp [buildBlockPerm] at hf
      simpa [hi] using hf)
    have he3 : e13 = e23 := Equiv.ext fun ⟨j, hj⟩ => Subtype.ext (by
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (1, j)).2) heq
      dsimp [buildBlockPerm] at hf
      simpa [hj] using hf)
    have he4 : e14 = e24 := Equiv.ext fun ⟨j, hj⟩ => Subtype.ext (by
      have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (1, j)).2) heq
      dsimp [buildBlockPerm] at hf
      simpa [mem_compl.mp hj] using hf)
    subst he1; subst he2; subst he3; subst he4; rfl
  · intro σ
    let Sset : Finset (Fin k) := univ.filter fun i => (σ (0, i)).1 = 1
    let Uset : Finset (Fin k) := univ.filter fun j => (σ (1, j)).1 = 0
    let Tset : Finset (Fin k) := univ.filter fun j => (σ.symm (0, j)).1 = 1
    let Vset : Finset (Fin k) := univ.filter fun j => (σ.symm (1, j)).1 = 0
    have hSV : Sset.card = Vset.card :=
      Finset.card_bij (fun i _ => (σ (0, i)).2)
        (fun i hi => by
          have hp : σ (0, i) = (1, (σ (0, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [← hp, σ.symm_apply_apply])
        (fun i1 hi1 i2 hi2 heq =>
          congrArg Prod.snd (σ.injective (Prod.ext ((mem_filter.mp hi1).2.trans (mem_filter.mp hi2).2.symm) heq)))
        (fun j hj => by
          have hp : σ.symm (1, j) = (0, (σ.symm (1, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          refine ⟨(σ.symm (1, j)).2, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [← hp, σ.apply_symm_apply]
          · rw [← hp, σ.apply_symm_apply])
    have hUT : Uset.card = Tset.card :=
      Finset.card_bij (fun i _ => (σ (1, i)).2)
        (fun i hi => by
          have hp : σ (1, i) = (0, (σ (1, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [← hp, σ.symm_apply_apply])
        (fun i1 hi1 i2 hi2 heq =>
          congrArg Prod.snd (σ.injective (Prod.ext ((mem_filter.mp hi1).2.trans (mem_filter.mp hi2).2.symm) heq)))
        (fun j hj => by
          have hp : σ.symm (0, j) = (1, (σ.symm (0, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          refine ⟨(σ.symm (0, j)).2, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [← hp, σ.apply_symm_apply]
          · rw [← hp, σ.apply_symm_apply])
    have hSU : Sset.card = Uset.card := by
      have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      have hcard0 : Ssetᶜ.card + Uset.card = k := by
        let A0 : Finset (Fin 2 × Fin k) := Ssetᶜ.image fun i => ((0 : Fin 2), i)
        let B0 : Finset (Fin 2 × Fin k) := Uset.image fun j => ((1 : Fin 2), j)
        have hd : Disjoint A0 B0 := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          obtain ⟨i, _, rfl⟩ := mem_image.mp h1
          obtain ⟨j, _, heq⟩ := mem_image.mp h2
          exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst heq)
        have hu : A0 ∪ B0 = univ.filter fun x : Fin 2 × Fin k => (σ x).1 = 0 := by
          ext ⟨b, i⟩
          simp only [A0, B0, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl, Sset, Uset]
          fin_cases b
          · constructor
            · rintro (⟨a, ha, heq⟩ | ⟨a, _, heq⟩)
              · have hai : a = i := congrArg Prod.snd heq; subst hai
                exact (hfin2 (σ (0, a)).1).resolve_right ha
              · exact ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst heq)).elim
            · intro h0; left; exact ⟨i, by dsimp at h0; rw [h0]; decide, rfl⟩
          · constructor
            · rintro (⟨a, _, heq⟩ | ⟨a, ha, heq⟩)
              · exact ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst heq)).elim
              · have hai : a = i := congrArg Prod.snd heq; subst hai; exact ha
            · intro h0; right; exact ⟨i, h0, rfl⟩
        have hsum_eq : Ssetᶜ.card + Uset.card = (univ.filter fun x : Fin 2 × Fin k => (σ x).1 = 0).card := by
          rw [← hu, Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        rw [hsum_eq]
        have hbij : (univ.filter fun x : Fin 2 × Fin k => (σ x).1 = 0).card =
            (univ.filter fun y : Fin 2 × Fin k => y.1 = 0).card :=
          Finset.card_bij (fun x _ => σ x)
            (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => σ.injective h)
            (fun y hy => ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hy).2⟩,
              σ.apply_symm_apply y⟩)
        rw [hbij]
        have heq0 : (univ.filter fun y : Fin 2 × Fin k => y.1 = 0) =
            univ.image (fun j : Fin k => ((0 : Fin 2), j)) := by
          ext ⟨b, j⟩; fin_cases b <;> simp
        rw [heq0, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_fin]
      have hcomp : Ssetᶜ.card + Sset.card = k := by
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_le_univ Sset; rw [Fintype.card_fin] at this; omega
      omega
    let r : Fin (k + 1) :=
      ⟨Sset.card, Nat.lt_succ_of_le (by have := Finset.card_le_univ Sset; rwa [Fintype.card_fin] at this)⟩
    let S : Sub k r.1 := ⟨Sset, rfl⟩
    let U : Sub k r.1 := ⟨Uset, hSU.symm⟩
    let T : Sub k r.1 := ⟨Tset, hUT.symm.trans hSU.symm⟩
    let V : Sub k r.1 := ⟨Vset, hSV.symm⟩
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    have h0_eq : ∀ {i : Fin k}, i ∉ Sset → (σ (0, i)).1 = 0 := fun hi =>
      (hfin2 (σ (0, _)).1).resolve_right fun h1 => hi (mem_filter.mpr ⟨mem_univ _, h1⟩)
    have h1_eq : ∀ {j : Fin k}, j ∉ Uset → (σ (1, j)).1 = 1 := fun hj =>
      (hfin2 (σ (1, _)).1).resolve_left fun h0 => hj (mem_filter.mpr ⟨mem_univ _, h0⟩)
    have hs0_eq : ∀ {j : Fin k}, j ∉ Tset → (σ.symm (0, j)).1 = 0 := fun hj =>
      (hfin2 (σ.symm (0, _)).1).resolve_right fun h1 => hj (mem_filter.mpr ⟨mem_univ _, h1⟩)
    have hs1_eq : ∀ {j : Fin k}, j ∉ Vset → (σ.symm (1, j)).1 = 1 := fun hj =>
      (hfin2 (σ.symm (1, _)).1).resolve_left fun h0 => hj (mem_filter.mpr ⟨mem_univ _, h0⟩)
    let e1 : {i : Fin k // i ∈ S.1ᶜ} ≃ {j : Fin k // j ∈ T.1ᶜ} :=
      { toFun := fun ⟨i, hi⟩ => ⟨(σ (0, i)).2, mem_compl.mpr fun ht => by
          have hp : σ (0, i) = (0, (σ (0, i)).2) := Prod.ext (h0_eq (mem_compl.mp hi)) rfl
          have h1 := (mem_filter.mp ht).2
          rw [← hp, σ.symm_apply_apply] at h1; exact (by decide : (0 : Fin 2) ≠ 1) h1⟩
        invFun := fun ⟨j, hj⟩ => ⟨(σ.symm (0, j)).2, mem_compl.mpr fun hs => by
          have hp : σ.symm (0, j) = (0, (σ.symm (0, j)).2) := Prod.ext (hs0_eq (mem_compl.mp hj)) rfl
          have h1 := (mem_filter.mp hs).2
          rw [← hp, σ.apply_symm_apply] at h1; exact (by decide : (0 : Fin 2) ≠ 1) h1⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
          have hp : σ (0, i) = (0, (σ (0, i)).2) := Prod.ext (h0_eq (mem_compl.mp hi)) rfl
          have := congrArg σ.symm hp; simpa using congrArg Prod.snd this.symm)
        right_inv := fun ⟨j, hj⟩ => Subtype.ext (by
          have hp : σ.symm (0, j) = (0, (σ.symm (0, j)).2) := Prod.ext (hs0_eq (mem_compl.mp hj)) rfl
          have := congrArg σ hp; simpa using congrArg Prod.snd this.symm) }
    let e2 : {i : Fin k // i ∈ S.1} ≃ {j : Fin k // j ∈ V.1} :=
      { toFun := fun ⟨i, hi⟩ => ⟨(σ (0, i)).2, mem_filter.mpr ⟨mem_univ _, by
          have hp : σ (0, i) = (1, (σ (0, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          rw [← hp, σ.symm_apply_apply]⟩⟩
        invFun := fun ⟨j, hj⟩ => ⟨(σ.symm (1, j)).2, mem_filter.mpr ⟨mem_univ _, by
          have hp : σ.symm (1, j) = (0, (σ.symm (1, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          rw [← hp, σ.apply_symm_apply]⟩⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
          have hp : σ (0, i) = (1, (σ (0, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          have := congrArg σ.symm hp; simpa using congrArg Prod.snd this.symm)
        right_inv := fun ⟨j, hj⟩ => Subtype.ext (by
          have hp : σ.symm (1, j) = (0, (σ.symm (1, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          have := congrArg σ hp; simpa using congrArg Prod.snd this.symm) }
    let e3 : {i : Fin k // i ∈ U.1} ≃ {j : Fin k // j ∈ T.1} :=
      { toFun := fun ⟨i, hi⟩ => ⟨(σ (1, i)).2, mem_filter.mpr ⟨mem_univ _, by
          have hp : σ (1, i) = (0, (σ (1, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          rw [← hp, σ.symm_apply_apply]⟩⟩
        invFun := fun ⟨j, hj⟩ => ⟨(σ.symm (0, j)).2, mem_filter.mpr ⟨mem_univ _, by
          have hp : σ.symm (0, j) = (1, (σ.symm (0, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          rw [← hp, σ.apply_symm_apply]⟩⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
          have hp : σ (1, i) = (0, (σ (1, i)).2) := Prod.ext (mem_filter.mp hi).2 rfl
          have := congrArg σ.symm hp; simpa using congrArg Prod.snd this.symm)
        right_inv := fun ⟨j, hj⟩ => Subtype.ext (by
          have hp : σ.symm (0, j) = (1, (σ.symm (0, j)).2) := Prod.ext (mem_filter.mp hj).2 rfl
          have := congrArg σ hp; simpa using congrArg Prod.snd this.symm) }
    let e4 : {i : Fin k // i ∈ U.1ᶜ} ≃ {j : Fin k // j ∈ V.1ᶜ} :=
      { toFun := fun ⟨i, hi⟩ => ⟨(σ (1, i)).2, mem_compl.mpr fun hv => by
          have hp : σ (1, i) = (1, (σ (1, i)).2) := Prod.ext (h1_eq (mem_compl.mp hi)) rfl
          have h1 := (mem_filter.mp hv).2
          rw [← hp, σ.symm_apply_apply] at h1; exact (by decide : (1 : Fin 2) ≠ 0) h1⟩
        invFun := fun ⟨j, hj⟩ => ⟨(σ.symm (1, j)).2, mem_compl.mpr fun hu => by
          have hp : σ.symm (1, j) = (1, (σ.symm (1, j)).2) := Prod.ext (hs1_eq (mem_compl.mp hj)) rfl
          have h1 := (mem_filter.mp hu).2
          rw [← hp, σ.apply_symm_apply] at h1; exact (by decide : (1 : Fin 2) ≠ 0) h1⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
          have hp : σ (1, i) = (1, (σ (1, i)).2) := Prod.ext (h1_eq (mem_compl.mp hi)) rfl
          have := congrArg σ.symm hp; simpa using congrArg Prod.snd this.symm)
        right_inv := fun ⟨j, hj⟩ => Subtype.ext (by
          have hp : σ.symm (1, j) = (1, (σ.symm (1, j)).2) := Prod.ext (hs1_eq (mem_compl.mp hj)) rfl
          have := congrArg σ hp; simpa using congrArg Prod.snd this.symm) }
    refine ⟨⟨r, S, T, U, V, e1, e2, e3, e4⟩, ?_⟩
    apply Equiv.ext
    rintro ⟨b, i⟩
    refine Prod.ext ?_ ?_
    · fin_cases b
      · by_cases hi : i ∈ Sset
        · change (if (0 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).1 = (σ (0, i)).1
          rw [if_pos rfl, dif_pos hi]; exact (mem_filter.mp hi).2.symm
        · change (if (0 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).1 = (σ (0, i)).1
          rw [if_pos rfl, dif_neg hi]; exact (h0_eq hi).symm
      · by_cases hi : i ∈ Uset
        · change (if (1 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).1 = (σ (1, i)).1
          rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_pos hi]; exact (mem_filter.mp hi).2.symm
        · change (if (1 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).1 = (σ (1, i)).1
          rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_neg hi]; exact (h1_eq hi).symm
    · fin_cases b
      · by_cases hi : i ∈ Sset
        · change (if (0 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).2 = (σ (0, i)).2
          rw [if_pos rfl, dif_pos hi]; rfl
        · change (if (0 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).2 = (σ (0, i)).2
          rw [if_pos rfl, dif_neg hi]; rfl
      · by_cases hi : i ∈ Uset
        · change (if (1 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).2 = (σ (1, i)).2
          rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_pos hi]; rfl
        · change (if (1 : Fin 2) = 0 then (if h : i ∈ S.1 then (1, (e2 ⟨i, h⟩).1) else (0, (e1 ⟨i, mem_compl.mpr h⟩).1))
            else if h : i ∈ U.1 then (0, (e3 ⟨i, h⟩).1) else (1, (e4 ⟨i, mem_compl.mpr h⟩).1)).2 = (σ (1, i)).2
          rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_neg hi]; rfl
private lemma prod_buildBlockPerm {k : ℕ} (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
      (r : Fin (k + 1)) (S T U V : Sub k r.1)
      (e1 : {i // i ∈ S.1ᶜ} ≃ {j // j ∈ T.1ᶜ})
      (e2 : {i // i ∈ S.1} ≃ {j // j ∈ V.1})
      (e3 : {i // i ∈ U.1} ≃ {j // j ∈ T.1})
      (e4 : {i // i ∈ U.1ᶜ} ≃ {j // j ∈ V.1ᶜ}) :
      (∏ x : Fin 2 × Fin k, A x (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ x)) =
        (∏ i : {i // i ∈ S.1ᶜ}, block A 0 0 i.1 (e1 i).1) *
        (∏ i : {i // i ∈ S.1}, block A 0 1 i.1 (e2 i).1) *
        (∏ i : {i // i ∈ U.1}, block A 1 0 i.1 (e3 i).1) *
        (∏ i : {i // i ∈ U.1ᶜ}, block A 1 1 i.1 (e4 i).1) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    have h0 : (∏ i : Fin k, A (0, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (0, i))) =
        (∏ i : {i // i ∈ S.1ᶜ}, block A 0 0 i.1 (e1 i).1) *
        (∏ i : {i // i ∈ S.1}, block A 0 1 i.1 (e2 i).1) := by
      have hpart : (∏ i : Fin k, A (0, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (0, i))) =
          (∏ i ∈ S.1ᶜ, A (0, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (0, i))) *
          (∏ i ∈ S.1, A (0, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (0, i))) := by
        rw [mul_comm, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hpart]
      congr 1
      · refine Finset.prod_bij (fun (i : Fin k) hi => (⟨i, hi⟩ : {x : Fin k // x ∈ S.1ᶜ}))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, x.2, rfl⟩) (fun i hi => by
            dsimp only [buildBlockPerm, Equiv.coe_fn_mk, block]
            rw [if_pos rfl, dif_neg (mem_compl.mp hi)])
      · refine Finset.prod_bij (fun (i : Fin k) hi => (⟨i, hi⟩ : {x : Fin k // x ∈ S.1}))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, x.2, rfl⟩) (fun i hi => by
            dsimp only [buildBlockPerm, Equiv.coe_fn_mk, block]
            rw [if_pos rfl, dif_pos hi])
    have h1 : (∏ i : Fin k, A (1, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (1, i))) =
        (∏ i : {i // i ∈ U.1}, block A 1 0 i.1 (e3 i).1) *
        (∏ i : {i // i ∈ U.1ᶜ}, block A 1 1 i.1 (e4 i).1) := by
      have hpart : (∏ i : Fin k, A (1, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (1, i))) =
          (∏ i ∈ U.1, A (1, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (1, i))) *
          (∏ i ∈ U.1ᶜ, A (1, i) (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩ (1, i))) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hpart]
      congr 1
      · refine Finset.prod_bij (fun (i : Fin k) hi => (⟨i, hi⟩ : {x : Fin k // x ∈ U.1}))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, x.2, rfl⟩) (fun i hi => by
            dsimp only [buildBlockPerm, Equiv.coe_fn_mk, block]
            rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_pos hi])
      · refine Finset.prod_bij (fun (i : Fin k) hi => (⟨i, hi⟩ : {x : Fin k // x ∈ U.1ᶜ}))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, x.2, rfl⟩) (fun i hi => by
            dsimp only [buildBlockPerm, Equiv.coe_fn_mk, block]
            rw [if_neg (by decide : (1 : Fin 2) ≠ 0), dif_neg (mem_compl.mp hi)])
    rw [h0, h1]; ring

private noncomputable def blockKey {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) :
    Finset (Fin k) × Finset (Fin k) × Finset (Fin k) × Finset (Fin k) :=
  (univ.filter fun i => (σ (0, i)).1 = 1,
   univ.filter fun j => (σ.symm (0, j)).1 = 1,
   univ.filter fun i => (σ (1, i)).1 = 0,
   univ.filter fun j => (σ.symm (1, j)).1 = 0)

private lemma blockKey_build {k : ℕ} (r : Fin (k + 1)) (S T U V : Sub k r.1)
    (e1 : {i : Fin k // i ∈ S.1ᶜ} ≃ {j : Fin k // j ∈ T.1ᶜ})
    (e2 : {i : Fin k // i ∈ S.1} ≃ {j : Fin k // j ∈ V.1})
    (e3 : {i : Fin k // i ∈ U.1} ≃ {j : Fin k // j ∈ T.1})
    (e4 : {i : Fin k // i ∈ U.1ᶜ} ≃ {j : Fin k // j ∈ V.1ᶜ}) :
    blockKey (buildBlockPerm ⟨r, S, T, U, V, e1, e2, e3, e4⟩) = (S.1, T.1, U.1, V.1) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext i; simp only [blockKey, mem_filter, mem_univ, true_and, buildBlockPerm, Equiv.coe_fn_mk, ↓reduceIte]
    split_ifs with h <;> simp [h]
  · ext j; simp only [blockKey, mem_filter, mem_univ, true_and, buildBlockPerm, Equiv.coe_fn_symm_mk, ↓reduceIte]
    split_ifs with h <;> simp [h]
  · ext i; simp only [blockKey, mem_filter, mem_univ, true_and, buildBlockPerm, Equiv.coe_fn_mk,
      if_neg (by decide : (1 : Fin 2) ≠ 0)]
    split_ifs with h <;> simp [h]
  · ext j; simp only [blockKey, mem_filter, mem_univ, true_and, buildBlockPerm, Equiv.coe_fn_symm_mk,
      if_neg (by decide : (1 : Fin 2) ≠ 0)]
    split_ifs with h <;> simp [h]

private lemma blockKey_cards {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) :
    (blockKey σ).1.card = (blockKey σ).2.1.card ∧
    (blockKey σ).1.card = (blockKey σ).2.2.1.card ∧
    (blockKey σ).1.card = (blockKey σ).2.2.2.card := by
  obtain ⟨⟨r, S, T, U, V, e1, e2, e3, e4⟩, hd⟩ := buildBlockPerm_bijective.2 σ
  rw [← hd, blockKey_build]
  exact ⟨S.2.trans T.2.symm, S.2.trans U.2.symm, S.2.trans V.2.symm⟩

private lemma sum_fiber_eq {k : ℕ} (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (r : Fin (k + 1)) (S T U V : Sub k r.1) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin 2 × Fin k) => blockKey σ = (S.1, T.1, U.1, V.1)),
      ∏ x, A x (σ x)) =
      permBij (block A 0 0) S.1ᶜ T.1ᶜ * permBij (block A 0 1) S.1 V.1 *
      permBij (block A 1 0) U.1 T.1 * permBij (block A 1 1) U.1ᶜ V.1ᶜ := by
  let E1 := {i : Fin k // i ∈ S.1ᶜ} ≃ {j : Fin k // j ∈ T.1ᶜ}
  let E2 := {i : Fin k // i ∈ S.1} ≃ {j : Fin k // j ∈ V.1}
  let E3 := {i : Fin k // i ∈ U.1} ≃ {j : Fin k // j ∈ T.1}
  let E4 := {i : Fin k // i ∈ U.1ᶜ} ≃ {j : Fin k // j ∈ V.1ᶜ}
  let g : E1 × E2 × E3 × E4 → Equiv.Perm (Fin 2 × Fin k) :=
    fun p => buildBlockPerm ⟨r, S, T, U, V, p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  have hbij : (∑ p : E1 × E2 × E3 × E4, ∏ x, A x (g p x)) =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin 2 × Fin k) => blockKey σ = (S.1, T.1, U.1, V.1)),
        ∏ x, A x (σ x) := by
    refine Finset.sum_bij (fun p _ => g p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact mem_filter.mpr ⟨mem_univ _, blockKey_build r S T U V p.1 p.2.1 p.2.2.1 p.2.2.2⟩
    · intro p1 _ p2 _ hp
      have hinj := buildBlockPerm_bijective.1 hp
      have h1 : p1.1 = p2.1 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
        have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (0, i)).2) hp
        dsimp [g, buildBlockPerm] at hf; simpa [mem_compl.mp hi] using hf)
      have h2 : p1.2.1 = p2.2.1 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
        have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (0, i)).2) hp
        dsimp [g, buildBlockPerm] at hf; simpa [hi] using hf)
      have h3 : p1.2.2.1 = p2.2.2.1 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
        have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (1, i)).2) hp
        dsimp [g, buildBlockPerm] at hf; simpa [hi] using hf)
      have h4 : p1.2.2.2 = p2.2.2.2 := Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
        have hf := congrArg (fun σ : Equiv.Perm (Fin 2 × Fin k) => (σ (1, i)).2) hp
        dsimp [g, buildBlockPerm] at hf; simpa [mem_compl.mp hi] using hf)
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    · intro σ hσ
      have hk := (mem_filter.mp hσ).2
      obtain ⟨⟨r', S', T', U', V', e1, e2, e3, e4⟩, hd⟩ := buildBlockPerm_bijective.2 σ
      rw [← hd, blockKey_build] at hk
      obtain ⟨hS, hT, hU, hV⟩ := by simpa [Prod.mk.injEq] using hk
      have hr : r' = r := Fin.ext (by rw [← S'.2, hS, S.2])
      subst hr
      have hS' : S' = S := Subtype.ext hS; subst hS'
      have hT' : T' = T := Subtype.ext hT; subst hT'
      have hU' : U' = U := Subtype.ext hU; subst hU'
      have hV' : V' = V := Subtype.ext hV; subst hV'
      exact ⟨(e1, e2, e3, e4), mem_univ _, hd⟩
  rw [← hbij]
  have hprod : (∑ p : E1 × E2 × E3 × E4, ∏ x, A x (g p x)) =
      ∑ e1 : E1, ∑ e2 : E2, ∑ e3 : E3, ∑ e4 : E4,
        (∏ i : {i // i ∈ S.1ᶜ}, block A 0 0 i.1 (e1 i).1) *
        (∏ i : {i // i ∈ S.1}, block A 0 1 i.1 (e2 i).1) *
        (∏ i : {i // i ∈ U.1}, block A 1 0 i.1 (e3 i).1) *
        (∏ i : {i // i ∈ U.1ᶜ}, block A 1 1 i.1 (e4 i).1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e3 _ => Finset.sum_congr rfl fun e4 _ => ?_
    exact prod_buildBlockPerm A r S T U V e1 e2 e3 e4
  rw [hprod]
  exact sum4_mul _ _ _ _

/-- Block permanent decomposition of a `2 × 2` block matrix with `k × k` blocks. -/
lemma permanent_two_block {k : ℕ} (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    Matrix.permanent A =
      ∑ r : Fin (k + 1), ∑ S : Sub k r.1, ∑ T : Sub k r.1, ∑ U : Sub k r.1, ∑ V : Sub k r.1,
        permBij (block A 0 0) S.1ᶜ T.1ᶜ * permBij (block A 0 1) S.1 V.1 *
        permBij (block A 1 0) U.1 T.1 * permBij (block A 1 1) U.1ᶜ V.1ᶜ := by
  unfold Matrix.permanent
  have hperm_symm : (∑ σ : Equiv.Perm (Fin 2 × Fin k), ∏ x, A (σ x) x) =
      ∑ σ : Equiv.Perm (Fin 2 × Fin k), ∏ x, A x (σ x) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun σ =>
      Fintype.prod_equiv σ _ _ fun x => by simp
  rw [hperm_symm]
  let valid : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k) × Finset (Fin k)) :=
    univ.filter fun q => q.1.card = q.2.1.card ∧ q.1.card = q.2.2.1.card ∧ q.1.card = q.2.2.2.card
  rw [← Finset.sum_fiberwise_of_maps_to (g := blockKey) (t := valid)
    (fun σ _ => mem_filter.mpr ⟨mem_univ _, blockKey_cards σ⟩)]
  have hvalid : (∑ q ∈ valid, ∑ σ ∈ univ.filter (fun σ => blockKey σ = q), ∏ x, A x (σ x)) =
      ∑ r : Fin (k + 1), ∑ S : Sub k r.1, ∑ T : Sub k r.1, ∑ U : Sub k r.1, ∑ V : Sub k r.1,
        ∑ σ ∈ univ.filter (fun σ => blockKey σ = (S.1, T.1, U.1, V.1)), ∏ x, A x (σ x) := by
    symm
    let t := Finset.univ.sigma fun r : Fin (k + 1) =>
      (Finset.univ : Finset (Sub k r.1)) ×ˢ ((Finset.univ : Finset (Sub k r.1)) ×ˢ
      ((Finset.univ : Finset (Sub k r.1)) ×ˢ (Finset.univ : Finset (Sub k r.1))))
    have hflat : (∑ r : Fin (k + 1), ∑ S : Sub k r.1, ∑ T : Sub k r.1, ∑ U : Sub k r.1, ∑ V : Sub k r.1,
        ∑ σ ∈ univ.filter (fun σ => blockKey σ = (S.1, T.1, U.1, V.1)), ∏ x, A x (σ x)) =
        ∑ x ∈ t, ∑ σ ∈ univ.filter (fun σ => blockKey σ = (x.2.1.1, x.2.2.1.1, x.2.2.2.1.1, x.2.2.2.2.1)),
          ∏ y, A y (σ y) := by
      dsimp only [t]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_product]
    rw [hflat]
    refine Finset.sum_bij (fun x _ => (x.2.1.1, x.2.2.1.1, x.2.2.2.1.1, x.2.2.2.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨r, S, T, U, V⟩ _
      exact mem_filter.mpr ⟨mem_univ _, S.2.trans T.2.symm, S.2.trans U.2.symm, S.2.trans V.2.symm⟩
    · intro ⟨r1, S1, T1, U1, V1⟩ _ ⟨r2, S2, T2, U2, V2⟩ _ heq
      obtain ⟨hS, hT, hU, hV⟩ : S1.1 = S2.1 ∧ T1.1 = T2.1 ∧ U1.1 = U2.1 ∧ V1.1 = V2.1 := by
        simpa [Prod.mk.injEq] using heq
      have hr : r1 = r2 := Fin.ext (by rw [← S1.2, hS, S2.2])
      subst hr
      exact congrArg (Sigma.mk r1) (Prod.ext (Subtype.ext hS)
        (Prod.ext (Subtype.ext hT) (Prod.ext (Subtype.ext hU) (Subtype.ext hV))))
    · intro ⟨S, T, U, V⟩ hq
      obtain ⟨_, hST, hSU, hSV⟩ := mem_filter.mp hq
      have hle : S.card < k + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
      refine ⟨⟨⟨S.card, hle⟩, ⟨S, rfl⟩, ⟨T, hST.symm⟩, ⟨U, hSU.symm⟩, ⟨V, hSV.symm⟩⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr ⟨mem_univ _, Finset.mem_product.mpr ⟨mem_univ _,
        Finset.mem_product.mpr ⟨mem_univ _, Finset.mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩⟩
  rw [hvalid]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ =>
      Finset.sum_congr rfl fun V _ => sum_fiber_eq A r S T U V

/-- Spectral factorization of a Hermitian PSD (or PD) matrix `X = Uᴴ * U`. -/
lemma psd_factor {k : ℕ} {X : Matrix (Fin k) (Fin k) ℂ} (hX : IsHermitianPSD X) :
    ∃ (lam : Fin k → ℝ) (U W : Matrix (Fin k) (Fin k) ℂ),
      (∀ a, 0 ≤ lam a) ∧
      (∀ i j, X i j = ∑ a, star (U a i) * U a j) ∧
      (IsHermitianPD X → (∀ a, 0 < lam a) ∧
        (∀ i j, ∑ a, W i a * U a j = if i = j then 1 else 0)) := by
  let hH := hX.1
  let V : Matrix (Fin k) (Fin k) ℂ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let lam : Fin k → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal (fun a => (lam a : ℂ)) * Vᴴ := by
    have h := hH.spectral_theorem
    simpa [V, lam, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using h
  have hVV : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hquad (a : Fin k) :
      (∑ i, star (V i a) * ∑ j, X i j * V j a) = (lam a : ℂ) := by
    have h1 : (∑ i, star (V i a) * ∑ j, X i j * V j a) = (Vᴴ * X * V) a a := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h1, hspec]
    have hdiag : Vᴴ * (V * diagonal (fun b => (lam b : ℂ)) * Vᴴ) * V =
        diagonal (fun b => (lam b : ℂ)) := by
      calc Vᴴ * (V * diagonal (fun b => (lam b : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * diagonal (fun b => (lam b : ℂ)) * (Vᴴ * V) := by simp [Matrix.mul_assoc]
        _ = diagonal (fun b => (lam b : ℂ)) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply_eq]
  have hnonneg : ∀ a, 0 ≤ lam a := fun a => by
    have := hX.2 (fun i => V i a)
    rw [hquad a, Complex.ofReal_re] at this
    exact this
  let U : Matrix (Fin k) (Fin k) ℂ := fun a i => (Real.sqrt (lam a) : ℂ) * star (V i a)
  let W : Matrix (Fin k) (Fin k) ℂ := fun i a => V i a * ((Real.sqrt (lam a) : ℂ))⁻¹
  refine ⟨lam, U, W, hnonneg, ?_, ?_⟩
  · intro i j
    rw [hspec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    have hsq : (Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ) = (lam a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hnonneg a)
    rw [← hsq]; ring
  · intro hpd
    have hpos : ∀ a, 0 < lam a := fun a => by
      have hne : (fun i => V i a) ≠ 0 := by
        intro h0
        have h0i : ∀ i, V i a = 0 := fun i => congrFun h0 i
        have := congrFun (congrFun hVV a) a
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h0i] at this
      have := hpd.2 (fun i => V i a) hne
      rw [hquad a, Complex.ofReal_re] at this
      exact this
    refine ⟨hpos, fun i j => ?_⟩
    have h1 : (∑ a, W i a * U a j) = (V * Vᴴ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hne : (Real.sqrt (lam a) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hpos a)).ne'
      simp only [W, U, Matrix.conjTranspose_apply]
      field_simp [hne]
    rw [h1, hVV', Matrix.one_apply]

/-- Gram representation of `permBij X S T` for `m`-element sets `S, T`. -/
lemma permBij_gram {k m : ℕ} {X U : Matrix (Fin k) (Fin k) ℂ}
    (hX : ∀ i j, X i j = ∑ a, star (U a i) * U a j)
    {S T : Finset (Fin k)} (hS : S.card = m) (_hT : T.card = m) :
    let α (f : Fin m → Fin k) (A : Finset (Fin k)) : ℂ :=
      ∑ σ : Fin m ≃ {x : Fin k // x ∈ A}, ∏ p : Fin m, U (f p) (σ p).1
    permBij X S T = ((m.factorial : ℂ))⁻¹ * ∑ f : Fin m → Fin k, star (α f S) * α f T := by
  intro α
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hexpand : ∑ f : Fin m → Fin k, star (α f S) * α f T =
      ∑ σ : Fin m ≃ {x : Fin k // x ∈ S}, ∑ τ : Fin m ≃ {x : Fin k // x ∈ T},
        ∏ p : Fin m, X (σ p).1 (τ p).1 := by
    dsimp only [α]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod : (∑ f : Fin m → Fin k, star (∏ p, U (f p) (σ p).1) * ∏ p, U (f p) (τ p).1) =
        ∑ f : Fin m → Fin k, ∏ p : Fin m, star (U (f p) (σ p).1) * U (f p) (τ p).1 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [star_prod, Finset.prod_mul_distrib]
    rw [hprod]
    have hps := (Fintype.prod_sum (fun (p : Fin m) (a : Fin k) => star (U a (σ p).1) * U a (τ p).1))
    rw [← hps]
    exact Finset.prod_congr rfl fun p _ => (hX _ _).symm
  rw [hexpand]
  have hcount : (∑ σ : Fin m ≃ {x : Fin k // x ∈ S}, ∑ τ : Fin m ≃ {x : Fin k // x ∈ T},
        ∏ p : Fin m, X (σ p).1 (τ p).1) = (m.factorial : ℂ) * permBij X S T := by
    unfold permBij
    have hcardS : Fintype.card (Fin m ≃ {x : Fin k // x ∈ S}) = m.factorial := by
      have hc : Fintype.card {x : Fin k // x ∈ S} = m := by simpa using hS
      let e0 : Fin m ≃ {x : Fin k // x ∈ S} := Fintype.equivOfCardEq (by simp [hc])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e0.symm),
          Fintype.card_perm, Fintype.card_fin]
    have hinner : ∀ σ : Fin m ≃ {x : Fin k // x ∈ S},
        (∑ τ : Fin m ≃ {x : Fin k // x ∈ T}, ∏ p : Fin m, X (σ p).1 (τ p).1) =
        ∑ e : {x : Fin k // x ∈ S} ≃ {x : Fin k // x ∈ T}, ∏ i : {x : Fin k // x ∈ S}, X i.1 (e i).1 := by
      intro σ
      let re : (Fin m ≃ {x : Fin k // x ∈ T}) ≃ ({x : Fin k // x ∈ S} ≃ {x : Fin k // x ∈ T}) :=
        { toFun := fun τ => σ.symm.trans τ
          invFun := fun e => σ.trans e
          left_inv := fun τ => by ext p; simp
          right_inv := fun e => by ext i; simp }
      refine Fintype.sum_equiv re _ _ fun τ => ?_
      refine Fintype.prod_equiv σ _ _ fun p => by simp [re]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardS, nsmul_eq_mul]
  rw [hcount, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

/-- Helper to swap a pair of nested finite sums over `α × β` vs `γ × δ`. -/
private lemma sum_swap_2x2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (h : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, h a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, h a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, h a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, h a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, h a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, h a b c d := Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, h a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

private lemma sum_perm_SVTU {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (h : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, h a b c d) = ∑ a, ∑ c, ∑ d, ∑ b, h a b c d :=
  Finset.sum_congr rfl fun _ _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The block PSD submatrix inequality for each `r`. -/
lemma crossing_nonneg {k r : ℕ} (B D C : Matrix (Fin k) (Fin k) ℂ)
    (hB : IsHermitianPSD B) (hD : IsHermitianPSD D) :
    let val := ∑ S : Sub k r, ∑ T : Sub k r, ∑ U : Sub k r, ∑ V : Sub k r,
      permBij B S.1ᶜ T.1ᶜ * permBij C S.1 V.1 * permBij Cᴴ U.1 T.1 * permBij D U.1ᶜ V.1ᶜ
    0 ≤ val.re ∧
    (r = 1 → IsHermitianPD B → IsHermitianPD D → val.re = 0 → C = 0) := by
  intro val
  let m := k - r
  obtain ⟨lamB, UB, WB, _, hUB, hWB⟩ := psd_factor hB
  obtain ⟨lamD, UD, WD, _, hUD, hWD⟩ := psd_factor hD
  have hcomp_card : ∀ S : Sub k r, S.1ᶜ.card = m := fun S => by
    rw [Finset.card_compl, Fintype.card_fin, S.2]
  let α (f : Fin m → Fin k) (S : Sub k r) : ℂ :=
    ∑ σ : Fin m ≃ {x : Fin k // x ∈ S.1ᶜ}, ∏ p : Fin m, UB (f p) (σ p).1
  let β (g : Fin m → Fin k) (V : Sub k r) : ℂ :=
    ∑ τ : Fin m ≃ {x : Fin k // x ∈ V.1ᶜ}, ∏ p : Fin m, UD (g p) (τ p).1
  let c : ℝ := (m.factorial : ℝ)⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let term (S T U V : Sub k r) (f g : Fin m → Fin k) : ℂ :=
    ((c : ℂ) * (star (α f S) * α f T)) * permBij C S.1 V.1 *
      star (permBij C T.1 U.1) * ((c : ℂ) * (star (β g U) * β g V))
  have hval_eq : val = ((c ^ 2 : ℝ) : ℂ) *
      ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
        ((‖∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : val = ∑ S : Sub k r, ∑ T : Sub k r, ∑ U : Sub k r, ∑ V : Sub k r,
        ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k, term S T U V f g := by
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
      rw [permBij_gram hUB (hcomp_card S) (hcomp_card T),
          permBij_gram hUD (hcomp_card U) (hcomp_card V),
          permBij_conjTranspose C T.1 U.1]
      have hc_cast : ((m.factorial : ℂ))⁻¹ = (c : ℂ) := by dsimp [c]; push_cast; rfl
      rw [hc_cast]
      have hmul_sum : ∀ (a b d e : ℂ) (F G : (Fin m → Fin k) → ℂ),
          (a * ∑ f, F f) * b * d * (e * ∑ g, G g) = ∑ f, ∑ g, (a * F f) * b * d * (e * G g) := by
        intro a b d e F G
        calc (a * ∑ f, F f) * b * d * (e * ∑ g, G g)
            = (∑ f, (a * F f) * b * d) * (∑ g, e * G g) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          _ = ∑ f, ∑ g, (a * F f) * b * d * (e * G g) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun f _ => Finset.mul_sum _ _ _
      exact hmul_sum (c : ℂ) (permBij C S.1 V.1) (star (permBij C T.1 U.1)) (c : ℂ)
        (fun f => star (α f S) * α f T) (fun g => star (β g U) * β g V)
    have hnorm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrhs : ((c ^ 2 : ℝ) : ℂ) *
        ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
          ((‖∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 : ℝ) : ℂ) =
        ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
          ∑ S : Sub k r, ∑ T : Sub k r, ∑ U : Sub k r, ∑ V : Sub k r, term S T U V f g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← hnorm, star_sum]
      simp_rw [star_sum, star_mul', star_star]
      have hexp : ((c ^ 2 : ℝ) : ℂ) *
          ((∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V) *
            (∑ T : Sub k r, ∑ U : Sub k r, α f T * star (permBij C T.1 U.1) * star (β g U))) =
          ∑ S : Sub k r, ∑ V : Sub k r, ∑ T : Sub k r, ∑ U : Sub k r, term S T U V f g := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun V _ =>
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
        dsimp only [term]; push_cast; ring
      rw [hexp]
      exact sum_perm_SVTU (fun S V T U => term S T U V f g)
    rw [h1, hrhs]
    calc (∑ S, ∑ T, ∑ U, ∑ V, ∑ f, ∑ g, term S T U V f g)
        = ∑ S, ∑ T, ∑ f, ∑ g, ∑ U, ∑ V, term S T U V f g :=
          Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
            sum_swap_2x2 (fun U V f g => term S T U V f g)
      _ = ∑ f, ∑ g, ∑ S, ∑ T, ∑ U, ∑ V, term S T U V f g :=
          sum_swap_2x2 (fun S T f g => ∑ U, ∑ V, term S T U V f g)
  have hre : val.re = c ^ 2 *
      ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
        ‖∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 := by
    rw [hval_eq]
    have : ((c ^ 2 : ℝ) : ℂ) *
        ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
          ((‖∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 : ℝ) : ℂ) =
        ((c ^ 2 * ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
          ‖∑ S : Sub k r, ∑ V : Sub k r, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ => sq_nonneg _)
  · intro hr hBpd hDpd hzero
    subst hr
    rw [hre] at hzero
    have hsum0 : ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k,
        ‖∑ S : Sub k 1, ∑ V : Sub k 1, star (α f S) * permBij C S.1 V.1 * β g V‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    have hfg0 : ∀ f g : Fin m → Fin k,
        ∑ S : Sub k 1, ∑ V : Sub k 1, star (α f S) * permBij C S.1 V.1 * β g V = 0 := by
      intro f g
      have hf0 := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        hsum0 f (mem_univ f)
      have hg0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hf0 g (mem_univ g)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg0)
    have hWB_inv := (hWB hBpd).2
    have hWD_inv := (hWD hDpd).2
    have hcontract (W U : Matrix (Fin k) (Fin k) ℂ)
        (hWU : ∀ i j, ∑ a, W i a * U a j = if i = j then 1 else 0)
        (S0 S : Sub k 1) (e0 : Fin m ≃ {x : Fin k // x ∈ S0.1ᶜ}) :
        (∑ f : Fin m → Fin k, (∏ p, W (e0 p).1 (f p)) *
          (∑ σ : Fin m ≃ {x : Fin k // x ∈ S.1ᶜ}, ∏ p, U (f p) (σ p).1)) =
        if S = S0 then (1 : ℂ) else 0 := by
      calc (∑ f : Fin m → Fin k, (∏ p, W (e0 p).1 (f p)) *
              (∑ σ : Fin m ≃ {x : Fin k // x ∈ S.1ᶜ}, ∏ p, U (f p) (σ p).1))
          = ∑ σ : Fin m ≃ {x : Fin k // x ∈ S.1ᶜ},
              ∑ f : Fin m → Fin k, ∏ p, W (e0 p).1 (f p) * U (f p) (σ p).1 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.prod_mul_distrib]
        _ = ∑ σ : Fin m ≃ {x : Fin k // x ∈ S.1ᶜ},
              ∏ p : Fin m, if (e0 p).1 = (σ p).1 then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hps := Fintype.prod_sum (fun (p : Fin m) (a : Fin k) => W (e0 p).1 a * U a (σ p).1)
            rw [← hps]
            exact Finset.prod_congr rfl fun p _ => hWU _ _
        _ = if S = S0 then (1 : ℂ) else 0 := by
            by_cases hSS : S = S0
            · subst hSS
              rw [if_pos rfl, Finset.sum_eq_single e0]
              · simp
              · intro σ _ hne
                have ⟨p, hp⟩ : ∃ p, (e0 p).1 ≠ (σ p).1 := by
                  by_contra hall; push Not at hall
                  exact hne (Equiv.ext fun p => Subtype.ext (hall p).symm)
                exact Finset.prod_eq_zero (mem_univ p) (if_neg hp)
              · intro h; exact (h (mem_univ e0)).elim
            · rw [if_neg hSS]
              refine Finset.sum_eq_zero fun σ _ => ?_
              have hne_set : S.1ᶜ ≠ S0.1ᶜ := fun h => hSS (Subtype.ext (by
                have := congrArg (fun X : Finset (Fin k) => Xᶜ) h
                simpa using this))
              have ⟨x, hxS, hx0⟩ : ∃ x, x ∈ S.1ᶜ ∧ x ∉ S0.1ᶜ := by
                by_contra hall; push Not at hall
                have hsub : S.1ᶜ ⊆ S0.1ᶜ := fun x hx => hall x hx
                exact hne_set (Finset.eq_of_subset_of_card_le hsub (by rw [hcomp_card S, hcomp_card S0]))
              let p := σ.symm ⟨x, hxS⟩
              have hp : (e0 p).1 ≠ (σ p).1 := by
                have hσp : (σ p).1 = x := by simp [p]
                rw [hσp]
                intro heq; exact hx0 (heq ▸ (e0 p).2)
              exact Finset.prod_eq_zero (mem_univ p) (if_neg hp)
    ext s0 v0
    let S0 : Sub k 1 := ⟨{s0}, Finset.card_singleton s0⟩
    let V0 : Sub k 1 := ⟨{v0}, Finset.card_singleton v0⟩
    let eS0 : Fin m ≃ {x : Fin k // x ∈ S0.1ᶜ} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hcomp_card S0])
    let eV0 : Fin m ≃ {x : Fin k // x ∈ V0.1ᶜ} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hcomp_card V0])
    let big (f g : Fin m → Fin k) (S V : Sub k 1) : ℂ :=
      (∏ p, star (WB (eS0 p).1 (f p))) * star (α f S) * permBij C S.1 V.1 *
        ((∏ p, WD (eV0 p).1 (g p)) * β g V)
    have hkill : (∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k, ∑ S : Sub k 1, ∑ V : Sub k 1,
        big f g S V) = 0 := by
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
      have heq : (∑ S : Sub k 1, ∑ V : Sub k 1, big f g S V) =
          (∏ p, star (WB (eS0 p).1 (f p))) * (∏ p, WD (eV0 p).1 (g p)) *
            (∑ S : Sub k 1, ∑ V : Sub k 1, star (α f S) * permBij C S.1 V.1 * β g V) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun V _ => by dsimp [big]; ring
      rw [heq, hfg0 f g, mul_zero]
    have hcol : (∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k, ∑ S : Sub k 1, ∑ V : Sub k 1,
        big f g S V) = permBij C S0.1 V0.1 := by
      rw [sum_swap_2x2 (fun f g S V => big f g S V)]
      calc (∑ S : Sub k 1, ∑ V : Sub k 1, ∑ f : Fin m → Fin k, ∑ g : Fin m → Fin k, big f g S V)
          = ∑ S : Sub k 1, ∑ V : Sub k 1,
              (∑ f : Fin m → Fin k, (∏ p, star (WB (eS0 p).1 (f p))) * star (α f S)) *
              permBij C S.1 V.1 *
              (∑ g : Fin m → Fin k, (∏ p, WD (eV0 p).1 (g p)) * β g V) := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun V _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
        _ = ∑ S : Sub k 1, ∑ V : Sub k 1,
              (if S = S0 then (1 : ℂ) else 0) * permBij C S.1 V.1 *
                (if V = V0 then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun V _ => ?_
            have hf : (∑ f : Fin m → Fin k, (∏ p, star (WB (eS0 p).1 (f p))) * star (α f S)) =
                if S = S0 then (1 : ℂ) else 0 := by
              have hs := congrArg star (hcontract WB UB hWB_inv S0 S eS0)
              have hls : star (∑ f : Fin m → Fin k, (∏ p, WB (eS0 p).1 (f p)) * α f S) =
                  ∑ f : Fin m → Fin k, (∏ p, star (WB (eS0 p).1 (f p))) * star (α f S) := by
                rw [star_sum]
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [star_mul', star_prod, mul_comm]
              rw [← hls, hs]
              by_cases hS : S = S0 <;> simp [hS]
            have hg := hcontract WD UD hWD_inv V0 V eV0
            rw [hf, hg]
        _ = permBij C S0.1 V0.1 := by simp
    rw [hcol] at hkill
    simpa [S0, V0, permBij_singleton] using hkill

lemma psd_block_diag {k : ℕ} {A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ}
    (hA : IsHermitianPSD A) (i : Fin 2) : IsHermitianPSD (block A i i) := by
  refine ⟨?_, ?_⟩
  · ext r s
    have h := congrFun (congrFun hA.1 (i, r)) (i, s)
    simpa [block, Matrix.conjTranspose_apply] using h
  · intro x
    let y : Fin 2 × Fin k → ℂ := fun p => if p.1 = i then x p.2 else 0
    have hy := hA.2 y
    have heq : (∑ p : Fin 2 × Fin k, star (y p) * ∑ q : Fin 2 × Fin k, A p q * y q) =
        ∑ r : Fin k, star (x r) * ∑ s : Fin k, block A i i r s * x s := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp only [y, if_true]
        congr 1
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun s _ => by simp [block]
        · intro b _ hb; simp [hb]
        · intro h; exact (h (mem_univ i)).elim
      · intro b _ hb; simp [y, hb]
      · intro h; exact (h (mem_univ i)).elim
    rwa [heq] at hy

lemma block_one_zero_eq_conjTranspose {k : ℕ} {A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ}
    (hH : A.IsHermitian) : block A 1 0 = (block A 0 1)ᴴ := by
  ext r s
  have h := congrFun (congrFun hH (1, r)) (0, s)
  simpa [block, Matrix.conjTranspose_apply] using h.symm

lemma main_h1 : OMA.R_minc_marcus_block_permanent_inequality_R1.H1 := by
  intro k hk A hA
  let B := block A 0 0
  let C := block A 0 1
  let D := block A 1 1
  have h10 : block A 1 0 = Cᴴ := block_one_zero_eq_conjTranspose hA.1
  have hBpsd : IsHermitianPSD B := psd_block_diag hA 0
  have hDpsd : IsHermitianPSD D := psd_block_diag hA 1
  let P (r : Fin (k + 1)) : ℂ :=
    ∑ S : Sub k r.1, ∑ T : Sub k r.1, ∑ U : Sub k r.1, ∑ V : Sub k r.1,
      permBij B S.1ᶜ T.1ᶜ * permBij C S.1 V.1 * permBij Cᴴ U.1 T.1 * permBij D U.1ᶜ V.1ᶜ
  have hperA : Matrix.permanent A = ∑ r : Fin (k + 1), P r := by
    simpa only [P, B, C, D, h10] using permanent_two_block A
  have hperG : Matrix.permanent (blockPermanentMatrix A) = P ⟨0, by omega⟩ + P ⟨k, by omega⟩ := by
    unfold Matrix.permanent blockPermanentMatrix
    have hperm2 : (∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, (block A (σ i) i).permanent) =
        (block A 0 0).permanent * (block A 1 1).permanent +
        (block A 0 1).permanent * (block A 1 0).permanent := by
      let e1 : Equiv.Perm (Fin 2) := Equiv.refl _
      let e2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {e1, e2} := by
        ext σ; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        have hc : σ 0 = 0 ∨ σ 0 = 1 := by generalize σ 0 = x; fin_cases x <;> simp
        have hc1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize σ 1 = x; fin_cases x <;> simp
        rcases hc with h0 | h0
        · left; apply Equiv.ext; intro i; fin_cases i
          · exact h0
          · rcases hc1 with h1 | h1
            · exact ((by decide : (1 : Fin 2) ≠ 0) (σ.injective (h1.trans h0.symm))).elim
            · exact h1
        · right; apply Equiv.ext; intro i; fin_cases i
          · exact h0
          · rcases hc1 with h1 | h1
            · exact h1
            · exact ((by decide : (1 : Fin 2) ≠ 0) (σ.injective (h1.trans h0.symm))).elim
      rw [huniv, Finset.sum_pair (by intro h; have := congrArg (fun σ => σ 0) h; simp [e1, e2] at this)]
      simp [e1, e2, Fin.prod_univ_two, mul_comm]
    rw [hperm2]
    have hP0 : P ⟨0, by omega⟩ = Matrix.permanent B * Matrix.permanent D := by
      let E0 : Sub k 0 := ⟨∅, Finset.card_empty⟩
      have huniq0 : ∀ S : Sub k 0, S = E0 := fun ⟨S, hS⟩ => Subtype.ext (Finset.card_eq_zero.mp hS)
      dsimp only [P]
      rw [Finset.sum_eq_single E0 (fun S _ h => (h (huniq0 S)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single E0 (fun T _ h => (h (huniq0 T)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single E0 (fun U _ h => (h (huniq0 U)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single E0 (fun V _ h => (h (huniq0 V)).elim) (fun h => (h (mem_univ _)).elim)]
      change permBij B (∅ : Finset (Fin k))ᶜ ∅ᶜ * permBij C ∅ ∅ * permBij Cᴴ ∅ ∅ *
        permBij D ∅ᶜ ∅ᶜ = _
      simp [permBij_empty, permBij_univ]
    have hPk : P ⟨k, by omega⟩ = Matrix.permanent C * Matrix.permanent Cᴴ := by
      let Ek : Sub k k := ⟨univ, Finset.card_fin k⟩
      have huniqk : ∀ S : Sub k k, S = Ek := fun ⟨S, hS⟩ =>
        Subtype.ext (Finset.eq_univ_of_card S (by simpa using hS))
      dsimp only [P]
      rw [Finset.sum_eq_single Ek (fun S _ h => (h (huniqk S)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single Ek (fun T _ h => (h (huniqk T)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single Ek (fun U _ h => (h (huniqk U)).elim) (fun h => (h (mem_univ _)).elim)]
      rw [Finset.sum_eq_single Ek (fun V _ h => (h (huniqk V)).elim) (fun h => (h (mem_univ _)).elim)]
      change permBij B (univ : Finset (Fin k))ᶜ univᶜ * permBij C univ univ * permBij Cᴴ univ univ *
        permBij D univᶜ univᶜ = _
      simp [permBij_empty, permBij_univ]
    rw [hP0, hPk]
    simp [B, C, D, h10]
  let r0 : Fin (k + 1) := ⟨0, by omega⟩
  let rk : Fin (k + 1) := ⟨k, by omega⟩
  let mid : Finset (Fin (k + 1)) := univ.filter fun r => r ≠ r0 ∧ r ≠ rk
  have hdiff : (Matrix.permanent A).re - (Matrix.permanent (blockPermanentMatrix A)).re =
      ∑ r ∈ mid, (P r).re := by
    rw [hperA, hperG, Complex.re_sum, Complex.add_re]
    have h0k : r0 ≠ rk := by intro h; have := congrArg Fin.val h; dsimp [r0, rk] at this; omega
    have hsplit : (univ : Finset (Fin (k + 1))) = {r0, rk} ∪ mid := by
      ext r; simp only [mem_univ, mem_union, mem_insert, mem_singleton, mid, mem_filter, true_and, true_iff]
      tauto
    have hdis : Disjoint ({r0, rk} : Finset (Fin (k + 1))) mid := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h2 := (mem_filter.mp hr2).2
      rcases mem_insert.mp hr1 with rfl | h
      · exact h2.1 rfl
      · exact h2.2 (mem_singleton.mp h)
    have hsum : (∑ r : Fin (k + 1), (P r).re) = (P r0).re + (P rk).re + ∑ r ∈ mid, (P r).re := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdis, Finset.sum_pair h0k]
    change (∑ r : Fin (k + 1), (P r).re) - ((P r0).re + (P rk).re) = ∑ r ∈ mid, (P r).re
    linarith
  have hnonneg : ∀ r : Fin (k + 1), 0 ≤ (P r).re := fun r => (crossing_nonneg B D C hBpsd hDpsd).1
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ r ∈ mid, (P r).re := Finset.sum_nonneg fun r _ => hnonneg r
    linarith
  · intro hpd
    constructor
    · intro heq
      have hsum0 : ∑ r ∈ mid, (P r).re = 0 := by linarith
      let r1 : Fin (k + 1) := ⟨1, by omega⟩
      have h1mem : r1 ∈ mid := by
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [r1, r0] at this; omega
        · intro h; have := congrArg Fin.val h; dsimp [r1, rk] at this; omega
      have hP1 : (P r1).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnonneg r)).mp hsum0 r1 h1mem
      have hC0 : C = 0 := (crossing_nonneg B D C hBpsd hDpsd).2 rfl (hpd 0) (hpd 1) hP1
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hC0
      · change block A 1 0 = 0; rw [h10, hC0, Matrix.conjTranspose_zero]
      · exact (hij rfl).elim
    · intro hzero
      have hC0 : C = 0 := hzero 0 1 (by decide)
      have hsum0 : ∑ r ∈ mid, (P r).re = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr0 : 0 < r.1 := by
          have hne0 : r ≠ r0 := (mem_filter.mp hr).2.1
          have : r.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          omega
        have hPr : P r = 0 := by
          dsimp only [P]
          refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ =>
            Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun V _ => ?_
          have hCS : permBij C S.1 V.1 = 0 := by
            unfold permBij
            refine Finset.sum_eq_zero fun e _ => ?_
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (S.2 ▸ hr0)
            exact Finset.prod_eq_zero (f := fun i : {y : Fin k // y ∈ S.1} => C i.1 (e i).1)
              (mem_univ ⟨x, hx⟩) (by simp [hC0])
          simp [hCS]
        rw [hPr, Complex.zero_re]
      linarith

end OMA.MMH1

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R1.H1 :=
  OMA.MMH1.main_h1
