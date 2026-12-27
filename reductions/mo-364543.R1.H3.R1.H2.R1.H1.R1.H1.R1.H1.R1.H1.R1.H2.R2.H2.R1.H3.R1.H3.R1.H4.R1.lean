import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1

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

open Classical in
private def endpointGap (γ : List E) (b e : E) (w : E → E → ℝ) : Prop :=
  ∀ (d : E) (t : ℝ), ‖d‖ = 1 →
    ((projection d b < t ∧ t ≤ projection d e) ∨
     (projection d e < t ∧ t ≤ projection d b)) →
    1 ≤ ∑ p ∈ (below γ.toFinset d t) ×ˢ (above γ.toFinset d t),
      |w p.1 p.2| * (1 - projection d (direction p.1 p.2))

private def additionalBounds (γ : List E) (b e p q x : E) (w : E → E → ℝ) : Prop :=
  9 ≤ γ.length ∧ projectedBudget γ.toFinset w ∧ headOrder b e p q x ∧ endpointGap γ b e w


open Classical in
private noncomputable def stressNeighbors (S : Finset E) (w : E → E → ℝ) (x : E) : Finset E :=
  S.filter fun y => y ≠ x ∧ w y x ≠ 0

private def supportBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ x ∈ S, (stressNeighbors S w x).Nonempty → 4 ≤ (stressNeighbors S w x).card

open Classical in
private def cutPolygonBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ B ⊆ S, ∀ p ∈ (S \ B) ×ˢ B, w p.1 p.2 ≠ 0 →
    2 * |w p.1 p.2| < ∑ q ∈ (S \ B) ×ˢ B, |w q.1 q.2|

private def directionalEnergy (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, ∑ x ∈ S, ∑ y ∈ S, w x y * ‖y - x‖ * (L (direction x y)) ^ 2 = 0

def H1 : Prop :=
  ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ → 4 ≤ γ.length →
    balanced γ.toFinset w → supportBound γ.toFinset w

def H2 : Prop :=
  ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ → (∀ x y, w x y = w y x) →
    balanced γ.toFinset w → cutPolygonBound γ.toFinset w


open Classical in
private def cutDeficit (S : Finset E) (w : E → E → ℝ) (b e : E) : Prop :=
  ∃ B ⊆ S, (∑ x ∈ S \ B, ∑ y ∈ B, w x y) < if b ∉ B ∧ e ∈ B then 1 else 0

def H3 : Prop :=
  ∀ (S : Finset E) (w : E → E → ℝ), (∀ x y, w x y = w y x) →
    balanced S w →
    directionalEnergy S w ∧ (∀ b ∈ S, ∀ e ∈ S, b ≠ e → cutDeficit S w b e)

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
    supportBound S w →
    cutPolygonBound S w →
    directionalEnergy S w →
    cutDeficit S w b e →
    False


private theorem stress_symm (γ : List E) (m : E → E → ℕ) (hsym : ∀ x y, m x y = m y x) :
    ∀ x y, stress γ m x y = stress γ m y x := by
  intro x y
  have hc : edgeCount γ x y = edgeCount γ y x := by
    classical
    unfold edgeCount
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [or_comm]
  simp only [stress, hsym x y, hc]

open Classical in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H4 := by
  intro support cuts energy matrix γ hg m p q
  dsimp only
  intro hrope hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall hdrop htail hdd hcone
    hbound hbal hcut hhead hadd hnonintegral
  have hws := stress_symm γ m hsym
  have hen := energy γ.toFinset (stress γ m) hws hbal
  have hne : γ[0]'(by omega) ≠ γ[γ.length - 1]'(by omega) := by
    intro heq
    have hi := hgen.1.getElem_inj_iff.mp heq
    omega
  have hbmem : γ[0]'(by omega) ∈ γ.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  have hemem : γ[γ.length - 1]'(by omega) ∈ γ.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  exact matrix γ hg m p q hrope hgen hsym hdiag hp hq hpb hqb hpe hqe
    hpq hpx hqx hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall hdrop htail
    hdd hcone hbound hbal hcut hhead hadd hnonintegral
    (support γ (stress γ m) hgen (by omega) hbal)
    (cuts γ (stress γ m) hgen hws hbal)
    hen.1 (hen.2 _ hbmem _ hemem hne)

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1
