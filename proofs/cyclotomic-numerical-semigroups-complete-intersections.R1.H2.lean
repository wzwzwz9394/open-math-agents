import OMAReductions.R_cyclotomic_numerical_semigroups_complete_intersections_R1
import Mathlib

-- Proof of cyclotomic-numerical-semigroups-complete-intersections.R1.H2
-- Credit: @zebramaster

/-!
# Delorme Gluing Sufficiency for Complete Intersection Numerical Semigroups

We prove `OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H2`:
if `S = d₁ S₁ + d₂ S₂` is a gluing of two complete-intersection numerical semigroups `S₁, S₂`
(with `d₁, d₂ > 0`, `Nat.Coprime d₁ d₂`, `d₁ ∈ S₂ \ minGens S₂`, `d₂ ∈ S₁ \ minGens S₁`),
then `S` is a complete intersection.

Proof outline:
1. For any numerical semigroup `T`, `minGens T` is finite, nonempty, and generates `T` under `phi T`.
2. For a gluing `S = d₁ S₁ + d₂ S₂`, `minGens S` is the disjoint union of `d₁ • minGens S₁` and
   `d₂ • minGens S₂`, so `embeddingDim S - 1 = (embeddingDim S₁ - 1) + (embeddingDim S₂ - 1) + 1`.
3. Lifting the `e(S₁) - 1` generating relations of `ker (phi S₁)` and the `e(S₂) - 1` generating
   relations of `ker (phi S₂)` into `minGens S →₀ ℕ`, together with a single gluing relation
   `(ι₁ u₀, ι₂ v₀)` where `phi S₁ u₀ = d₂` and `phi S₂ v₀ = d₁`, generates `AddCon.ker (phi S)`.
-/

namespace OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2

open OMA.S_cyclotomic_numerical_semigroups_complete_intersections
open scoped Classical

/- Section 1: Basic properties of minimal generators of a numerical semigroup -/

/-- Minimal generators are bounded by `2M + 1` when every `x > M` lies in `T`; the least positive
element of `T` is a minimal generator. -/
private lemma fin_pos {T : AddSubmonoid ℕ} (hT : IsNumericalSemigroup T) :
    (minGens T).Finite ∧ 0 < embeddingDim T := by
  obtain ⟨M, hM⟩ := hT.bddAbove
  have h : ∀ x, M < x → x ∈ T := fun x hx => not_not.1 fun h => absurd (hM h) (by omega)
  have hf : (minGens T).Finite := (Set.finite_Iic (2 * M + 1)).subset fun x hx =>
    Set.mem_Iic.2 (not_lt.1 fun h' => hx.2.2 ⟨M + 1, x - (M + 1), by omega, by omega,
      h _ (by omega), h _ (by omega), by omega⟩)
  have hex : ∃ m, 0 < m ∧ m ∈ T := ⟨M + 1, by omega, h _ (by omega)⟩
  refine ⟨hf, (Set.ncard_pos hf).2 ⟨_, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩⟩
  rintro ⟨a, b, ha, hb, haT, -, hab⟩
  exact Nat.find_min hex (by omega) ⟨ha, haT⟩

private lemma exists_phi_eq {T : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ T) :
    ∃ c : minGens T →₀ ℕ, phi T c = x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmg : n ∈ minGens T
    · exact ⟨Finsupp.single ⟨n, hmg⟩ 1, by simp [phi]⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, map_zero _⟩
    obtain ⟨a, b, ha, hb, haT, hbT, rfl⟩ := not_not.1 fun h => hmg ⟨hn, hx, h⟩
    obtain ⟨c, rfl⟩ := ih a (by omega) haT
    obtain ⟨c', rfl⟩ := ih b (by omega) hbT
    exact ⟨c + c', map_add _ _ _⟩

/- Section 2: Minimal generators of a gluing -/

private lemma not_dvd_minGen {T : AddSubmonoid ℕ} {d m : ℕ}
    (hdT : d ∈ T) (hdnot : d ∉ minGens T) (hm : m ∈ minGens T) : ¬ d ∣ m := by
  rintro ⟨_ | _ | k, rfl⟩
  · simpa using hm.1
  · exact hdnot (by simpa using hm)
  have hd := Nat.pos_of_mul_pos_right hm.1
  exact hm.2.2 ⟨d, (k + 1) * d, hd, Nat.mul_pos k.succ_pos hd, hdT,
    by simpa using T.nsmul_mem hdT (k + 1), by ring⟩

/-- If `d * m` is a minimal generator of `S` and `d * ·` maps `T` into `S`, then `m` is a
minimal generator of `T`. -/
private lemma pull {S T : AddSubmonoid ℕ} {d m : ℕ} (hd : 0 < d) (hT : ∀ y ∈ T, d * y ∈ S)
    (hm : m ∈ T) (h : d * m ∈ minGens S) : m ∈ minGens T :=
  ⟨Nat.pos_of_mul_pos_left h.1, hm, fun ⟨a, b, ha, hb, haT, hbT, hab⟩ =>
    h.2.2 ⟨d * a, d * b, Nat.mul_pos hd ha, Nat.mul_pos hd hb, hT a haT, hT b hbT,
      by rw [hab, mul_add]⟩⟩

private lemma mul_left_mem_minGens_gluing {S S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂)
    (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁)
    (hmem : ∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b)
    {m : ℕ} (hm : m ∈ minGens S₁) : d₁ * m ∈ minGens S := by
  refine ⟨Nat.mul_pos hd₁ hm.1, (hmem _).2 ⟨m, hm.2.1, 0, S₂.zero_mem, by ring⟩, ?_⟩
  rintro ⟨u, v, hu, hv, huS, hvS, huv⟩
  obtain ⟨a₁, ha₁, b₁, -, rfl⟩ := (hmem u).1 huS
  obtain ⟨a₂, ha₂, b₂, -, rfl⟩ := (hmem v).1 hvS
  obtain ⟨q, hq⟩ : d₁ ∣ b₁ + b₂ := hcop.dvd_of_dvd_mul_left
    ((Nat.dvd_add_right (dvd_mul_right d₁ (a₁ + a₂))).1 ⟨m, by linarith⟩)
  have h : m = a₁ + a₂ + d₂ * q :=
    Nat.eq_of_mul_eq_mul_left hd₁ (by rw [mul_add, mul_left_comm, ← hq]; linarith)
  rcases q.eq_zero_or_pos with rfl | hq0
  · obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 0 := by omega
    exact hm.2.2 ⟨a₁, a₂, by nlinarith, by nlinarith, ha₁, ha₂, by omega⟩
  rcases (a₁ + a₂).eq_zero_or_pos with h0 | h0
  · exact not_dvd_minGen hd₂S₁ hd₂mg hm ⟨q, by omega⟩
  exact hm.2.2 ⟨_, _, h0, Nat.mul_pos hd₂ hq0, S₁.add_mem ha₁ ha₂,
    by simpa [mul_comm] using S₁.nsmul_mem hd₂S₁ q, h⟩

private lemma minGens_gluing_eq {S S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂)
    (hd₁S₂ : d₁ ∈ S₂) (hd₁mg : d₁ ∉ minGens S₂)
    (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁)
    (hmem : ∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b) :
    minGens S = ((fun m => d₁ * m) '' minGens S₁) ∪ ((fun m => d₂ * m) '' minGens S₂) := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := (hmem x).1 hx.2.1
    have h₁ : ∀ y ∈ S₁, d₁ * y ∈ S := fun y hy => (hmem _).2 ⟨y, hy, 0, S₂.zero_mem, by ring⟩
    have h₂ : ∀ y ∈ S₂, d₂ * y ∈ S := fun y hy => (hmem _).2 ⟨0, S₁.zero_mem, y, hy, by ring⟩
    by_cases h : d₁ * a = 0
    · rw [h, zero_add] at hx ⊢
      exact Or.inr ⟨b, pull hd₂ h₂ hb hx, rfl⟩
    by_cases h' : d₂ * b = 0
    · rw [h', add_zero] at hx ⊢
      exact Or.inl ⟨a, pull hd₁ h₁ ha hx, rfl⟩
    exact (hx.2.2 ⟨_, _, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero h', h₁ a ha, h₂ b hb, rfl⟩).elim
  rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact mul_left_mem_minGens_gluing hd₁ hd₂ hcop hd₂S₁ hd₂mg hmem hm
  exact mul_left_mem_minGens_gluing hd₂ hd₁ hcop.symm hd₁S₂ hd₁mg (S₂ := S₁) (fun x => by
    rw [hmem]; constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, add_comm _ _⟩) hm

private lemma minGens_gluing_disjoint {S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁) :
    Disjoint ((fun m => d₁ * m) '' minGens S₁) ((fun m => d₂ * m) '' minGens S₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, -, h⟩
  exact not_dvd_minGen hd₂S₁ hd₂mg hm₁ (hcop.symm.dvd_of_dvd_mul_left ⟨m₂, h.symm⟩)

/- Section 3: Lifting coordinates along `m ↦ d * m` -/

private lemma phi_map {S T : AddSubmonoid ℕ} {d : ℕ} (f : minGens T → minGens S)
    (hf : ∀ m, (f m : ℕ) = d * m) (a : minGens T →₀ ℕ) :
    phi S (Finsupp.mapDomain.addMonoidHom f a) = d * phi T a := by
  induction a using Finsupp.induction_linear <;> simp_all [phi, mul_add, mul_left_comm]

/- Section 4: Main theorem (Delorme gluing sufficiency) -/

private theorem gluing_isCompleteIntersection :
    OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H2 := by
  intro S S₁ S₂ _ hS₁ hS₂ d₁ d₂ hd₁ hd₂ hcop hd₁S₂ hd₁mg hd₂S₁ hd₂mg hmem hci₁ hci₂
  have hmg_eq := minGens_gluing_eq hd₁ hd₂ hcop hd₁S₂ hd₁mg hd₂S₁ hd₂mg hmem
  obtain ⟨hf₁, he₁⟩ := fin_pos hS₁
  obtain ⟨hf₂, he₂⟩ := fin_pos hS₂
  have hdim_sub : embeddingDim S - 1 = (embeddingDim S₁ - 1) + (embeddingDim S₂ - 1) + 1 := by
    unfold embeddingDim at *
    rw [hmg_eq, Set.ncard_union_eq (minGens_gluing_disjoint hcop hd₂S₁ hd₂mg) (hf₁.image _)
      (hf₂.image _), Set.ncard_image_of_injective _ (mul_right_injective₀ hd₁.ne'),
      Set.ncard_image_of_injective _ (mul_right_injective₀ hd₂.ne')]
    omega
  -- Embeddings of minimal generators and finitely supported coordinate monoids
  let inlMap : minGens S₁ → minGens S := fun m => ⟨d₁ * m.1, hmg_eq.symm ▸ Or.inl ⟨m.1, m.2, rfl⟩⟩
  let inrMap : minGens S₂ → minGens S := fun m => ⟨d₂ * m.1, hmg_eq.symm ▸ Or.inr ⟨m.1, m.2, rfl⟩⟩
  let ι₁ := Finsupp.mapDomain.addMonoidHom (M := ℕ) inlMap
  let ι₂ := Finsupp.mapDomain.addMonoidHom (M := ℕ) inrMap
  have hphi_ι₁ : ∀ a, phi S (ι₁ a) = d₁ * phi S₁ a := phi_map inlMap fun _ => rfl
  have hphi_ι₂ : ∀ b, phi S (ι₂ b) = d₂ * phi S₂ b := phi_map inrMap fun _ => rfl
  have hdecomp : ∀ c : minGens S →₀ ℕ, ∃ a b, c = ι₁ a + ι₂ b := by
    intro c
    induction c using Finsupp.induction with
    | zero => exact ⟨0, 0, by simp⟩
    | single_add x k f _ _ ih =>
      obtain ⟨a, b, rfl⟩ := ih
      rcases hmg_eq.subset x.2 with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
      · exact ⟨.single ⟨m, hm⟩ k + a, b, by
          simp [ι₁, Finsupp.mapDomain_add, add_assoc, show inlMap ⟨m, hm⟩ = x from Subtype.ext h]⟩
      · exact ⟨a, .single ⟨m, hm⟩ k + b, by
          simp [ι₂, Finsupp.mapDomain_add, add_left_comm, show inrMap ⟨m, hm⟩ = x from Subtype.ext h]⟩
  -- Unpack generating relations for S₁ and S₂, plus one gluing relation
  obtain ⟨u₀, hu₀⟩ := exists_phi_eq hd₂S₁
  obtain ⟨v₀, hv₀⟩ := exists_phi_eq hd₁S₂
  unfold IsCompleteIntersection at *
  generalize embeddingDim S₁ - 1 = n₁ at hci₁ hdim_sub
  generalize embeddingDim S₂ - 1 = n₂ at hci₂ hdim_sub
  rw [hdim_sub]
  obtain ⟨ρ₁, hρ₁⟩ := hci₁
  obtain ⟨ρ₂, hρ₂⟩ := hci₂
  let ρ := fun i : Fin (n₁ + n₂ + 1) =>
    if h : i.1 < n₁ then Prod.map ι₁ ι₁ (ρ₁ ⟨i.1, h⟩)
    else if h' : i.1 < n₁ + n₂ then Prod.map ι₂ ι₂ (ρ₂ ⟨i.1 - n₁, by omega⟩) else (ι₁ u₀, ι₂ v₀)
  refine ⟨ρ, ?_⟩
  let C : AddCon (minGens S →₀ ℕ) := addConGen fun a b => ∃ i, ρ i = (a, b)
  change C = _
  -- Each lifted generator and the gluing pair lie in C, so C contains both lifted kernels
  have hgen : ∀ i, C (ρ i).1 (ρ i).2 := fun i => AddConGen.Rel.of _ _ ⟨i, rfl⟩
  have hker₁ : AddCon.ker (phi S₁) ≤ C.comap ι₁ (map_add ι₁) :=
    hρ₁ ▸ AddCon.addConGen_le.2 fun _ _ ⟨i, hi⟩ => by simpa [ρ, hi] using hgen ⟨i.1, by omega⟩
  have hker₂ : AddCon.ker (phi S₂) ≤ C.comap ι₂ (map_add ι₂) :=
    hρ₂ ▸ AddCon.addConGen_le.2 fun _ _ ⟨i, hi⟩ => by
      simpa [ρ, hi] using hgen ⟨n₁ + i.1, by omega⟩
  have hglue : C (ι₁ u₀) (ι₂ v₀) := by simpa [ρ] using hgen (Fin.last _)
  have hk₁ : ∀ j, phi S₁ (ρ₁ j).1 = phi S₁ (ρ₁ j).2 := fun j =>
    (hρ₁ ▸ AddConGen.Rel.of _ _ ⟨j, rfl⟩ : AddCon.ker (phi S₁) (ρ₁ j).1 (ρ₁ j).2)
  have hk₂ : ∀ j, phi S₂ (ρ₂ j).1 = phi S₂ (ρ₂ j).2 := fun j =>
    (hρ₂ ▸ AddConGen.Rel.of _ _ ⟨j, rfl⟩ : AddCon.ker (phi S₂) (ρ₂ j).1 (ρ₂ j).2)
  -- Prove C = AddCon.ker (phi S)
  apply le_antisymm
  · refine AddCon.addConGen_le.2 ?_
    rintro x y ⟨i, hi⟩
    obtain ⟨rfl, rfl⟩ : (ρ i).1 = x ∧ (ρ i).2 = y := by simp [hi]
    dsimp only [ρ]
    split_ifs <;> simp [hphi_ι₁, hphi_ι₂, hk₁, hk₂, hu₀, hv₀, mul_comm]
  have hdir : ∀ a a' b b', phi S (ι₁ a + ι₂ b) = phi S (ι₁ a' + ι₂ b') →
      phi S₁ a ≤ phi S₁ a' → C (ι₁ a + ι₂ b) (ι₁ a' + ι₂ b') := by
    intro a a' b b' hEq hle
    simp only [map_add, hphi_ι₁, hphi_ι₂] at hEq
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hle
    rw [hk', mul_add] at hEq
    obtain ⟨k, rfl⟩ : d₂ ∣ k' := hcop.symm.dvd_of_dvd_mul_left
      ⟨phi S₂ b - phi S₂ b', by rw [Nat.mul_sub_left_distrib]; omega⟩
    have X : C (ι₁ (a + k • u₀)) (ι₁ a') := hker₁ (show phi S₁ (a + k • u₀) = phi S₁ a' by
      rw [map_add, map_nsmul, hu₀, hk', smul_eq_mul, mul_comm])
    have Y : C (ι₂ b) (ι₂ (b' + k • v₀)) := hker₂ (show phi S₂ b = phi S₂ (b' + k • v₀) by
      rw [map_add, map_nsmul, hv₀, smul_eq_mul]
      exact Nat.eq_of_mul_eq_mul_left hd₂ (by linarith))
    simp only [map_add, map_nsmul] at X Y
    refine C.trans (C.add (C.refl _) Y) ?_
    rw [← add_assoc]
    refine C.trans (C.add (C.refl _) (C.symm (C.nsmul k hglue))) ?_
    rw [add_right_comm]
    exact C.add X (C.refl _)
  rintro c c' (hEq : phi S c = phi S c')
  obtain ⟨a, b, rfl⟩ := hdecomp c
  obtain ⟨a', b', rfl⟩ := hdecomp c'
  rcases le_total (phi S₁ a) (phi S₁ a') with hle | hle
  · exact hdir a a' b b' hEq hle
  · exact (hdir a' a b' b hEq.symm hle).symm

end OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2

theorem OMA.solution : OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H2 :=
  OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2.gluing_isCompleteIntersection
