import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1

private noncomputable def projection (d x : E) : ℝ := @inner ℝ E _ d x

open Classical in
private noncomputable def below (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => projection d x < t

open Classical in
private noncomputable def above (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => t ≤ projection d x

open Classical in
private noncomputable def negativeCrossing (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) :
    Finset (E × E) :=
  ((below S d t) ×ˢ (above S d t)).filter fun p => w p.1 p.2 < 0

private def balanced (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0

open Classical in
private noncomputable def edgeCount (γ : List E) (x y : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

private def integralHead (a p q s : E) : Prop :=
  ∃ (N : ℕ), 0 < N ∧ ∃ (A P Q Z : Fin 3 → ℤ),
    (∀ j, (A j : ℝ) = (N : ℝ) * a j) ∧
    (∀ j, (P j : ℝ) = (N : ℝ) * p j) ∧
    (∀ j, (Q j : ℝ) = (N : ℝ) * q j) ∧
    (∀ j, (Z j : ℝ) = (N : ℝ) * s j)

open Classical in
private noncomputable def vertexDegree (S : Finset E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ S.erase v, m u v

open Classical in
private noncomputable def dropsAt (γ : List E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ γ.toFinset.erase v, if m u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0

open Classical in
private noncomputable def drops (γ : List E) (m : E → E → ℕ) : ℕ :=
  ((γ.zip γ.tail).map fun r => if m r.1 r.2 = 0 then 1 else 0).sum

private noncomputable def stress (γ : List E) (m : E → E → ℕ) : E → E → ℝ :=
  fun u v => (m u v : ℝ) - (edgeCount γ u v : ℝ)

open Classical in
private noncomputable def coneWeight (γ : List E) (m : E → E → ℕ) : ℕ :=
  ∑ x ∈ γ.toFinset, if dropsAt γ m x = 1 then 3 else if dropsAt γ m x = 2 then 4 else 0

private def exposed (γ : List E) (x : E) : Prop :=
  ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ x → L y < L x


private def strictCutBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℝ,
    projection (direction u v) u < t → t ≤ projection (direction u v) v →
    0 < w u v → w u v < (negativeCrossing S w (direction u v) t).card

open Classical in
private noncomputable def positiveFlux (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) : ℝ :=
  ∑ p ∈ (below S d t) ×ˢ (above S d t),
    max 0 (w p.1 p.2) * projection d (direction p.1 p.2)

open Classical in
private def projectedBudget (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ (d : E) (t : ℝ), ‖d‖ = 1 →
    let C := (below S d t) ×ˢ (above S d t)
    positiveFlux S w d t ≤ (negativeCrossing S w d t).card ∧
    ((∑ p ∈ C, w p.1 p.2) ≠ 0 →
      1 ≤ ∑ p ∈ C, |w p.1 p.2| * (1 - projection d (direction p.1 p.2)))

private def headOrder (b e p q x : E) : Prop :=
  let d := direction b e
  projection d p < projection d b ∧ projection d q < projection d b ∧
    projection d b + ‖x - b‖ / 4 ≤ projection d x

def H1 : Prop :=
  ∀ (γ : List E) (m : E → E → ℕ), IsGeneric γ → (∀ u v, m u v = m v u) →
    balanced γ.toFinset (stress γ m) → projectedBudget γ.toFinset (stress γ m)

def H2 : Prop :=
  ∀ (γ : List E) (b e p q x : E), IsGeneric γ →
    b ∈ γ → e ∈ γ → p ∈ γ → q ∈ γ →
    b ≠ e → p ≠ b → q ≠ b → x ≠ b → p ≠ e → q ≠ e →
    (2 : ℝ) • direction e b + direction p b + direction q b = direction x b →
    headOrder b e p q x

open Classical in
private def endpointGap (γ : List E) (b e : E) (w : E → E → ℝ) : Prop :=
  ∀ (d : E) (t : ℝ), ‖d‖ = 1 →
    ((projection d b < t ∧ t ≤ projection d e) ∨
     (projection d e < t ∧ t ≤ projection d b)) →
    1 ≤ ∑ p ∈ (below γ.toFinset d t) ×ˢ (above γ.toFinset d t),
      |w p.1 p.2| * (1 - projection d (direction p.1 p.2))

open Classical in
def H3 : Prop :=
  ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (B : Finset E),
    B ⊆ γ.toFinset → (∀ x y, m x y = m y x) → (∀ x, m x x = 0) →
    (∀ y ∈ γ.toFinset, vertexDegree γ.toFinset m y % 2 = 0) →
    ((γ[0]'(by omega) ∈ B ∧ γ[γ.length - 1]'(by omega) ∉ B) ∨
      (γ[0]'(by omega) ∉ B ∧ γ[γ.length - 1]'(by omega) ∈ B)) →
    (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, stress γ m x y) ≠ 0

private def additionalBounds (γ : List E) (b e p q x : E) (w : E → E → ℝ) : Prop :=
  9 ≤ γ.length ∧ projectedBudget γ.toFinset w ∧ headOrder b e p q x ∧ endpointGap γ b e w

private lemma drop_indicator_sum {α : Type*} (f : α → Bool) (l : List α) :
    (l.map fun x => if f x then (1 : ℕ) else 0).sum = l.countP f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x <;> simp [hf, ih, Nat.add_comm]

private lemma length_of_drops (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ)
    (hd : 7 ≤ drops γ m)
    (ht : 1 ≤ m (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) :
    9 ≤ γ.length := by
  let f : E × E → Bool := fun r => decide (m r.1 r.2 = 0)
  have heq : drops γ m = (γ.zip γ.tail).countP f := by
    unfold drops
    simpa only [f, decide_eq_true_eq] using (drop_indicator_sum f (γ.zip γ.tail))
  have hmem : (γ[γ.length - 2]'(by omega), γ[γ.length - 1]'(by omega)) ∈ γ.zip γ.tail := by
    rw [List.mem_iff_getElem]
    refine ⟨γ.length - 2, by simp; omega, ?_⟩
    have hi : γ.length - 2 + 1 = γ.length - 1 := by omega
    simp [List.getElem_zip, List.getElem_tail, hi]
  have hlt : (γ.zip γ.tail).countP f < (γ.zip γ.tail).length := by
    apply List.countP_lt_length_iff.mpr
    refine ⟨_, hmem, ?_⟩
    exact decide_eq_false (Nat.ne_of_gt ht)
  simp at hlt
  omega

open Classical in
def H4 : Prop :=
  ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (p q : E),
    let S := γ.toFinset
    let b := γ[0]'(by omega)
    let e := γ[γ.length - 1]'(by omega)
    let x := γ[1]'(by omega)
    let w := stress γ m
    IsRope γ → IsGeneric γ →
    (∀ u v, m u v = m v u) → (∀ u, m u u = 0) →
    p ∈ S → q ∈ S → p ≠ b → q ≠ b → p ≠ e → q ≠ e →
    p ≠ q → p ≠ x → q ≠ x →
    m b e = 2 → m b p = 1 → m b q = 1 → m b x = 0 →
    vertexDegree S m b = 4 → exposed γ b → ¬ exposed γ e →
    6 ≤ vertexDegree S m e → vertexDegree S m e ≤ 2 * drops γ m →
    (∀ v ∈ S, 2 ≤ vertexDegree S m v ∧ vertexDegree S m v % 2 = 0) →
    7 ≤ drops γ m → 1 ≤ m (γ[γ.length - 2]'(by omega)) e →
    (∀ r ∈ γ.zip γ.tail, m r.1 r.2 = 0 →
      4 ≤ vertexDegree S m r.1 ∧ 4 ≤ vertexDegree S m r.2) →
    25 ≤ coneWeight γ m →
    (∀ u ∈ S, ∀ v ∈ S, m u v ≤ drops γ m + 1) →
    balanced S w → strictCutBound S w →
    (2 : ℝ) • direction e b + direction p b + direction q b = direction x b →
    additionalBounds γ b e p q x w →
    (¬ integralHead (direction e b) (direction p b) (direction q b) (direction x b)) →
    False

open Classical in
private lemma gap_of_budget (hp : H3) (γ : List E) (hg : 7 ≤ γ.length)
    (m : E → E → ℕ) (hsym : ∀ x y, m x y = m y x) (hdiag : ∀ x, m x x = 0)
    (heven : ∀ y ∈ γ.toFinset, vertexDegree γ.toFinset m y % 2 = 0)
    (hbudget : projectedBudget γ.toFinset (stress γ m)) :
    endpointGap γ (γ[0]'(by omega)) (γ[γ.length - 1]'(by omega)) (stress γ m) := by
  intro d t hd hsep
  let S := γ.toFinset
  let B := above S d t
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hbelow : below S d t = S \ B := by
    ext z
    by_cases hz : z ∈ S <;> simp [B, below, above, hz, not_le]
  have hbS : γ[0]'(by omega) ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have heS : γ[γ.length - 1]'(by omega) ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hcut := hp γ hg m B hB hsym hdiag heven (by
    rcases hsep with ⟨hb, he⟩ | ⟨he, hb⟩
    · right
      exact ⟨fun h => (not_le_of_gt hb) (Finset.mem_filter.mp h).2,
        Finset.mem_filter.mpr ⟨heS, he⟩⟩
    · left
      exact ⟨Finset.mem_filter.mpr ⟨hbS, hb⟩,
        fun h => (not_le_of_gt he) (Finset.mem_filter.mp h).2⟩)
  apply (hbudget d t hd).2
  change (∑ p ∈ (below S d t) ×ˢ B, stress γ m p.1 p.2) ≠ 0
  rw [hbelow, Finset.sum_product, Finset.sum_comm]
  exact hcut

open Classical in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1.H3 := by
  intro hbudget horder hparity hmatrix γ hg m p q
  dsimp only
  intro hrope hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall hdrop htail hdd hcone
    hbound hbal hcut hhead hnonintegral
  have hne : γ[0]'(by omega) ≠ γ[γ.length - 1]'(by omega) := by
    intro heq
    have hi := hgen.1.getElem_inj_iff.mp heq
    omega
  have hxb : γ[1]'(by omega) ≠ γ[0]'(by omega) := (hrope 0 (by omega)).symm
  have hbmem : γ[0]'(by omega) ∈ γ := List.getElem_mem _
  have hemem : γ[γ.length - 1]'(by omega) ∈ γ := List.getElem_mem _
  have hproject := hbudget γ m hgen hsym hbal
  have hgap := gap_of_budget hparity γ hg m hsym hdiag (fun y hy => (hall y hy).2) hproject
  exact hmatrix γ hg m p q hrope hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall hdrop htail hdd hcone
    hbound hbal hcut hhead
    ⟨length_of_drops γ hg m hdrop htail, hproject,
      horder γ _ _ p q _ hgen hbmem hemem (List.mem_toFinset.mp hp)
        (List.mem_toFinset.mp hq) hne hpb hqb hxb hpe hqe hhead, hgap⟩ hnonintegral

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1
