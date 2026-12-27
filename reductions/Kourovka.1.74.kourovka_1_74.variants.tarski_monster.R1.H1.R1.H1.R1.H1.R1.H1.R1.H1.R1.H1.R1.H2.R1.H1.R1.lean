import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter FreeGroup

/-- Adjacent-rank perimeter bound after the final special rank, for a
shortest word in its conjugacy class in the lower quotient. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) :=
      ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) :=
      A.norm = i ∧
        (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B : F, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let special (K : Subgroup F) (i : ℕ) : Set F :=
      {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
    let history (J : Set ℕ) : ℕ → Set F :=
      Nat.rec ∅ (fun i S =>
        S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)})
    ∀ (J : Set ℕ) (i : ℕ), 0 < i → (∀ j ∈ J, j ≤ i) →
      let S := history J i
      let K := Subgroup.normalClosure (short i ∪ S)
      let L := Subgroup.normalClosure (short (i + 1) ∪ S)
      ∀ x ∈ L, x ∉ K →
        (∀ g y : F, g * x * g⁻¹ * y⁻¹ ∈ K → x.norm ≤ y.norm) →
        p * (i + 1) ≤ 2 * x.norm

/-- A consequence of the full power presentation uses power bases of bounded length. -/
def H2 : Prop :=
  let F := FreeGroup (Fin 2)
  ∀ (p : ℕ) (S : Set F) (x : F),
    x ∈ Subgroup.normalClosure (Set.range (fun A : F => A ^ p) ∪ S) →
    ∃ i, x ∈ Subgroup.normalClosure ({w | ∃ A : F, A.norm ≤ i ∧ w = A ^ p} ∪ S)

private theorem shortestNew {K L : Subgroup (FreeGroup (Fin 2))} (hK : K.Normal) (hL : L.Normal)
    (hle : K ≤ L) {x : (FreeGroup (Fin 2))} (hx : x ∈ L) (hxK : x ∉ K) :
    ∃ z ∈ L, z ∉ K ∧ z.norm ≤ x.norm ∧
      ∀ g y : (FreeGroup (Fin 2)), g * z * g⁻¹ * y⁻¹ ∈ K → z.norm ≤ y.norm := by
  classical
  let P (c : ℕ) := ∃ z : (FreeGroup (Fin 2)), (∃ g : (FreeGroup (Fin 2)), g * x * g⁻¹ * z⁻¹ ∈ K) ∧ z.norm = c
  have hrefl : ∃ g : (FreeGroup (Fin 2)), g * x * g⁻¹ * x⁻¹ ∈ K := ⟨1, by simp⟩
  have hex : ∃ c, P c := ⟨x.norm, x, hrefl, rfl⟩
  obtain ⟨z, ⟨g, hg⟩, hz⟩ := Nat.find_spec hex
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · have hm := L.mul_mem (L.inv_mem (hle hg)) (hL.conj_mem _ hx g)
    have he : (g * x * g⁻¹ * z⁻¹)⁻¹ * (g * x * g⁻¹) = z := by group
    rwa [he] at hm
  · intro hzK
    apply hxK
    have hm := hK.conj_mem _ (K.mul_mem hg hzK) g⁻¹
    have he : g⁻¹ * (g * x * g⁻¹ * z⁻¹ * z) * g⁻¹⁻¹ = x := by group
    rwa [he] at hm
  · rw [hz]
    exact Nat.find_min' hex ⟨x, hrefl, rfl⟩
  · intro a y hy
    rw [hz]
    apply Nat.find_min' hex
    refine ⟨y, ⟨a * g, ?_⟩, rfl⟩
    have hm := K.mul_mem (hK.conj_mem _ hg a) hy
    have he : a * (g * x * g⁻¹ * z⁻¹) * a⁻¹ * (a * z * a⁻¹ * y⁻¹) =
        (a * g) * x * (a * g)⁻¹ * y⁻¹ := by group
    rwa [he] at hm

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro adjacent finiteStage
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
  filter_upwards [adjacent] with h adjacent
  filter_upwards [adjacent] with d adjacent
  filter_upwards [adjacent] with n adjacent
  filter_upwards [adjacent] with p adjacent
  intro hp F dc per special short history J m hJ hm S x hx _ hlen
  let K (i : ℕ) := Subgroup.normalClosure (short i ∪ S)
  change x ∈ K m
  have adjacent' : ∀ (I : Set ℕ) (i : ℕ), 0 < i → (∀ j ∈ I, j ≤ i) →
      ∀ z ∈ Subgroup.normalClosure (short (i + 1) ∪ history I i),
        z ∉ Subgroup.normalClosure (short i ∪ history I i) →
        (∀ g y : F, g * z * g⁻¹ * y⁻¹ ∈ Subgroup.normalClosure (short i ∪ history I i) →
          z.norm ≤ y.norm) → p * (i + 1) ≤ 2 * z.norm := adjacent hp
  have monoK : Monotone K := by
    intro i j hij
    apply Subgroup.normalClosure_mono
    rintro w (⟨A, hA, rfl⟩ | hw)
    · exact Or.inl ⟨A, le_trans hA hij, rfl⟩
    · exact Or.inr hw
  have historyStable (k : ℕ) : history (J : Set ℕ) (m + k) = S := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hno : m + k + 1 ∉ J := fun hj => by have := hJ _ hj; omega
      change history (J : Set ℕ) (m + k) ∪
        {w | m + k + 1 ∈ J ∧ w ∈ special
          (Subgroup.normalClosure (short (m + k) ∪ history (J : Set ℕ) (m + k))) (m + k + 1)} = S
      simp [hno, ih]
  by_contra hxm
  have avoid (k : ℕ) : x ∉ K (m + k) := by
    induction k with
    | zero => exact hxm
    | succ k ih =>
      intro hxnext
      have hstep : K (m + k) ≤ K (m + k + 1) := monoK (Nat.le_succ _)
      obtain ⟨z, hzn, hzo, hzx, hzmin⟩ :=
        shortestNew Subgroup.normalClosure_normal Subgroup.normalClosure_normal hstep hxnext ih
      have gap := adjacent' (J : Set ℕ) (m + k) (by omega)
        (fun j hj => (hJ j hj).trans (Nat.le_add_right m k))
      rw [historyStable k] at gap
      have hz := gap z hzn hzo hzmin
      have low : p * (m + 1) ≤ p * (m + k + 1) :=
        Nat.mul_le_mul_left p (by omega)
      exact (not_le_of_gt hlen) (low.trans (hz.trans (Nat.mul_le_mul_left 2 hzx)))
  obtain ⟨i, hi⟩ := finiteStage p S x hx
  exact avoid i (monoK (Nat.le_add_left i m) hi)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
