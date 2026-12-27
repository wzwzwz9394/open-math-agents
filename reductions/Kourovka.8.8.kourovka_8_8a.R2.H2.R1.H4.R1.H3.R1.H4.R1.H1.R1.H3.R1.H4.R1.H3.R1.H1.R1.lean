import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Distinguished bands, planar counts, and the minimization of cutting paths. -/

-- Credit: @bigdegenenergy

open private SignedWord cyclicWords SmallCancellation
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalG relDist Thin
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private StablePaths LongPolygon
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Diagram Diagram.cost
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open private Reduced Sections Smaller Layout Layout.faces FaceCover.outer FaceCover.contacts Polygon Polygon.m
  Polygon.length Polygon.Match Polygon.Admissible Polygon.unbound Polygon.originalLength Polygon.color
  Polygon.v Polygon.q Polygon.geod PolygonBound Budget Budget.mk gap
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
open private nextVertex
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1

open scoped BigOperators

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1

open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1 (residual_polygon_sides)

/-- Words read along two marked faces and the two sides of an inner band.
The complementary contour is nontrivial when the two faces cannot be removed. -/
private structure InnerBand {A G : Type} [Group G]
    (X : A → G) (ε : ℕ) (r : SignedWord A) where
  first : SignedWord A
  second : SignedWord A
  first_mem : first ∈ cyclicWords r
  second_mem : second ∈ cyclicWords r
  firstArc : SignedWord A
  secondArc : SignedWord A
  firstTail : SignedWord A
  secondTail : SignedWord A
  first_split : first = firstArc ++ firstTail
  second_split : second = secondArc ++ secondTail
  first_length : first.length = r.length
  left : SignedWord A
  right : SignedWord A
  left_short : left.length ≤ ε
  right_short : right.length ≤ ε
  along_band : evalG X secondArc = evalG X left * evalG X firstArc * evalG X right
  boundary_nontrivial :
    evalG X firstTail * (evalG X left)⁻¹ * (evalG X secondTail)⁻¹ *
      (evalG X right)⁻¹ ≠ 1

private def InnerBand.lengths {A G : Type} [Group G]
    {X : A → G} {ε : ℕ} {r : SignedWord A} (b : InnerBand X ε r) : ℕ × ℕ :=
  (b.firstArc.length, b.secondArc.length)

/-- Incidence counts for the planar graph and the sides of the cut regions.
A bounded region of degree two uses an isolated component in its interior.
The charge to such components leaves at least one component uncharged. -/
private structure Incidence (n sides : ℕ) where
  sections : ℕ
  vertices : ℕ
  edges : ℕ
  regions : ℕ
  components : ℕ
  shortRegions : ℕ
  gaps : ℕ
  connectors : ℕ
  few_sections : sections ≤ 4
  vertex_bound : vertices ≤ n + sections
  euler_bound : edges + 1 + components ≤ vertices + regions
  short_region_bound : shortRegions + 1 ≤ components
  region_degree : 3 * (regions - 1) ≤ 2 * edges + shortRegions
  gap_bound : gaps ≤ 2 * edges + n + sections
  connector_bound : connectors ≤ 2 * edges
  cut_bound : sides ≤ 4 * (gaps + connectors)

/-- The paths before straightening the sides of a residual polygon. -/
private structure SidePaths {A G : Type} [Group G] (X : A → G) (K : ℕ)
    (P : Polygon (relDist X)) where
  path : Fin (Polygon.m P) → ℕ → G
  lipschitz : ∀ i j k, j ≤ Polygon.originalLength P i → k ≤ Polygon.originalLength P i →
    relDist X (path i j) (path i k) ≤ gap j k
  near : ∀ i j, ∃ k ≤ Polygon.originalLength P i,
    relDist X (Polygon.q P i j) (path i k) ≤ K

private def SidePaths.Match {A G : Type} [Group G] {X : A → G} {K : ℕ}
    {P : Polygon (relDist X)} (Q : SidePaths X K P) (ε : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ Polygon.color P i = 0 ∧ Polygon.color P j ≠ 2 ∧
    ∃ i₀ i₁ j₀ j₁ : ℕ,
      i₀ ≤ Polygon.originalLength P i ∧ i₁ ≤ Polygon.originalLength P i ∧
      j₀ ≤ Polygon.originalLength P j ∧ j₁ ≤ Polygon.originalLength P j ∧
      ε < gap i₀ i₁ ∧ ε < gap j₀ j₁ ∧
      relDist X (Q.path i i₀) (Q.path j j₀) ≤ ε ∧ relDist X (Q.path i i₁) (Q.path j j₁) ≤ ε

/-- The data of a distinguished system with a choice of cuts.
Maximize coverage, then minimize the band count and the cut length. -/
private structure CutSystem {A G : Type} [Group G]
    (X : A → G) (ε K : ℕ) (r l : SignedWord A) (ws : List (SignedWord A)) (n : ℕ) where
  layout : Layout X ε r l ws n
  inner : Fin n → ℕ
  bands : List (InnerBand X ε r)
  band_count : bands.length ≤ 5 * n
  inner_bound : (∑ i, inner i) ≤ (bands.map fun b => b.lengths.1 + b.lengths.2).sum
  unbound : Fin n → ℕ
  polygons : List (Polygon (relDist X))
  incidence : Incidence n (polygons.map Polygon.m).sum
  unbound_bound : (∑ i, unbound i) ≤ (polygons.map Polygon.unbound).sum
  paths : ∀ P ∈ polygons, SidePaths X K P
  connector_length : ∀ P ∈ polygons, Polygon.length P 2 ≤ ε * Polygon.m P
  relator_length : ∀ P ∈ polygons, ∀ i, Polygon.color P i = 0 →
    Polygon.originalLength P i ≤ 3 * (relDist X (Polygon.v P i) (Polygon.v P (nextVertex i)) + 2)
  partition : ∀ i, FaceCover.outer (Layout.faces layout i) + inner i + unbound i = r.length
  cutLength : ℕ

private def CutSystem.covered {A G : Type} [Group G] {X : A → G} {ε K n : ℕ}
    {r l : SignedWord A} {ws : List (SignedWord A)} (S : CutSystem X ε K r l ws n) : ℕ :=
  ∑ i, (FaceCover.outer (Layout.faces S.layout i) + S.inner i)

private def CutSystem.bandCount {A G : Type} [Group G] {X : A → G} {ε K n : ℕ}
    {r l : SignedWord A} {ws : List (SignedWord A)} (S : CutSystem X ε K r l ws n) : ℕ :=
  S.bands.length + ∑ i, (FaceCover.contacts (Layout.faces S.layout i)).length

private theorem CutSystem.covered_bound {A G : Type} [Group G] {X : A → G} {ε K n : ℕ}
    {r l : SignedWord A} {ws : List (SignedWord A)} (S : CutSystem X ε K r l ws n) :
    S.covered ≤ n * r.length := by
  classical
  calc
    S.covered ≤ ∑ _i : Fin n, r.length := by
      apply Finset.sum_le_sum
      intro i _
      have h := S.partition i
      omega
    _ = n * r.length := by simp

private theorem distinguished_choice {S : Type} (eligible : S → Prop)
    (covered bands cuts : S → ℕ) (M : ℕ)
    (hne : ∃ s, eligible s) (hbound : ∀ s, eligible s → covered s ≤ M) :
    ∃ s, eligible s ∧ ∀ t, eligible t →
      covered t ≤ covered s ∧
      (covered t = covered s → bands s ≤ bands t) ∧
      (covered t = covered s → bands t = bands s → cuts s ≤ cuts t) := by
  classical
  let Valid (k : ℕ) := ∃ s, eligible s ∧ covered s = k
  let k := Nat.findGreatest Valid M
  obtain ⟨s₀, h₀⟩ := hne
  have hk : Valid k := Nat.findGreatest_spec (hbound s₀ h₀) ⟨s₀, h₀, rfl⟩
  obtain ⟨s₁, h₁, hc₁⟩ := hk
  have hbands : ∃ b, ∃ s, eligible s ∧ covered s = k ∧ bands s = b :=
    ⟨bands s₁, s₁, h₁, hc₁, rfl⟩
  obtain ⟨s₂, h₂, hc₂, hb₂⟩ := Nat.find_spec hbands
  have hcuts : ∃ c, ∃ s, eligible s ∧ covered s = k ∧
      bands s = Nat.find hbands ∧ cuts s = c :=
    ⟨cuts s₂, s₂, h₂, hc₂, hb₂, rfl⟩
  obtain ⟨s, hs, hc, hb, hcut⟩ := Nat.find_spec hcuts
  refine ⟨s, hs, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [hc]
    exact Nat.le_findGreatest (hbound t ht) ⟨t, ht, rfl⟩
  · intro he
    rw [hb]
    exact Nat.find_min' hbands ⟨t, ht, he.trans hc, rfl⟩
  · intro hct hbt
    rw [hcut]
    exact Nat.find_min' hcuts ⟨t, ht, hct.trans hc, hbt.trans hb, rfl⟩


/-- Construct bands and cuts. A long polygon match either
increases coverage, removes bands at equal coverage, or shortens the cuts. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) →
    (¬ ∃ M : ℕ, ∀ x y : G, relDist X x y ≤ M) → Thin X → StablePaths X →
    ∀ C T, PolygonBound X C T →
      ∃ ε ρ a K : ℕ, T ≤ a ∧ C + 2 * K ≤ ε ∧ 4000 * (ε + 2 * K + 1) ≤ a ∧
        256 * ((3 * a + 6) * 212) < ρ ∧ 512 * (3 * (3 * ε + 2)) < ρ ∧
        ∀ r, SmallCancellation (evalG X) 255 ε ρ r →
          ∀ n, Smaller X ε r n →
            ∀ l ws D, Diagram.cost D = n → Reduced X r l D → Sections X l ws →
              ∃ eligible : CutSystem X ε K r l ws n → Prop,
                (∃ S, eligible S) ∧
                (∀ S, eligible S → ∀ P (hP : P ∈ S.polygons), (S.paths P hP).Match ε →
                  ∃ S', eligible S' ∧
                    (S.covered < S'.covered ∨
                      (S'.covered = S.covered ∧ S'.bandCount < S.bandCount) ∨
                      (S'.covered = S.covered ∧ S'.bandCount = S.bandCount ∧
                        S'.cutLength < S.cutLength)))

/-- Convert an inner band into two piece length bounds. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (ε ρ : ℕ) (r : SignedWord A),
    SmallCancellation (evalG X) 255 ε ρ r → ∀ b : InnerBand X ε r,
      256 * b.lengths.1 < r.length ∧ 256 * b.lengths.2 < r.length

/-- Count the sides of the polygons after cutting. -/
def H3 : Prop := ∀ n sides, 0 < n → Incidence n sides → sides ≤ 212 * n

/-- A long geodesic match lifts to two arcs longer than the connectors. -/
def H4 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) →
    ∀ ε C a K : ℕ, C + 2 * K ≤ ε → 4000 * (ε + 2 * K + 1) ≤ a →
      ∀ (P : Polygon (relDist X)) (Q : SidePaths X K P),
        Polygon.Match P C a → Q.Match ε

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄ A G inst X hs hu ht hk hp
  obtain ⟨C, T, _, hpoly⟩ := hp
  have hbound : PolygonBound X C T := by
    intro P a ha hrel hconn
    exact hpoly (Polygon.m P) (Polygon.v P) (Polygon.color P) (Polygon.q P) (Polygon.geod P) a ha hrel hconn
  obtain ⟨ε, ρ, a, K, hTa, hε, hlong, hρ, hshort, hsystems⟩ := h₁ A G X hs hu ht hk C T hbound
  refine ⟨ε, ρ, C, T, a, hbound, hTa, by omega, hρ, hshort, ?_⟩
  intro r hr n hsmaller l ws D hcost hred hsections
  classical
  obtain ⟨eligible, hex, himprove⟩ := hsystems r hr n hsmaller l ws D hcost hred hsections
  obtain ⟨S, hS, hopt⟩ :=
    distinguished_choice eligible CutSystem.covered CutSystem.bandCount CutSystem.cutLength
      (n * r.length) hex (fun S _ => S.covered_bound)
  have hgood (P : Polygon (relDist X)) (hP : P ∈ S.polygons) :
      Polygon.Admissible P ε C a := by
    refine ⟨S.connector_length P hP, S.relator_length P hP, ?_⟩
    intro hmatch
    have hlift := h₄ A G X hs ε C a K hε hlong P (S.paths P hP) hmatch
    obtain ⟨S', hS', hbetter⟩ := himprove S hS P hP hlift
    obtain ⟨hcover, hbands, hcuts⟩ := hopt S' hS'
    rcases hbetter with hmore | ⟨he, hfewer⟩ | ⟨he, hb, hshorter⟩
    · exact (Nat.not_lt_of_ge hcover) hmore
    · exact (Nat.not_lt_of_ge (hbands he)) hfewer
    · exact (Nat.not_lt_of_ge (hcuts he hb)) hshorter
  have hn : 0 < n := hcost ▸ hred.2.1
  refine ⟨Budget.mk S.layout S.inner (S.bands.map InnerBand.lengths)
    (by simpa using S.band_count) ?_
    (by simpa only [List.map_map, Function.comp_def] using S.inner_bound)
    S.unbound S.polygons (h₃ n _ hn S.incidence) S.unbound_bound hgood S.partition⟩
  intro p hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  exact h₂ A G X ε ρ r hr b

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
