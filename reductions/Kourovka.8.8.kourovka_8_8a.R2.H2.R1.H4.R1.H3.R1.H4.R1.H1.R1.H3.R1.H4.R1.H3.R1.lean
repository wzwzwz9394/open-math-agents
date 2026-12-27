import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! The planar contact and perimeter steps in the relative Greendlinger estimate. -/

open private SignedWord invWord cyclicWords SmallCancellation
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private HalfGeodesic
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
open private evalG relDist Geod Thin
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private StablePaths LongPolygon nextVertex
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Diagram Diagram.darts Diagram.inside Diagram.outside Diagram.flip Diagram.label
  Diagram.cost Fits
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
  (bound_inner_arcs exterior_averaging)

-- Credit: @bigdegenenergy

open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
  (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (eval_append relDist_symm relDist_triangle)

open scoped BigOperators

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1

private def Quasigeodesic {A G : Type} [Group G] (X : A → G) (w : SignedWord A) : Prop :=
  ∀ u v z q, w = u ++ v ++ z → evalG X v = evalG X q → v.length ≤ 3 * (q.length + 2)

private def Sections {A G : Type} [Group G] (X : A → G) (l : SignedWord A)
    (ws : List (SignedWord A)) : Prop :=
  ws.flatten = l ∧ ws.length ≤ 4 ∧ ∀ w ∈ ws, Quasigeodesic X w

private def Reduced {A G : Type} [Group G] (X : A → G) (r l : SignedWord A)
    (D : Diagram A) : Prop :=
  Fits X r l D ∧ 0 < Diagram.cost D ∧
    ∀ E : Diagram A, Fits X r l E → Diagram.cost D ≤ Diagram.cost E

private structure Span {T : Type} (w : List T) where
  pre : List T
  arc : List T
  rest : List T
  split : w = pre ++ arc ++ rest

private def reverseDarts {A : Type} (D : Diagram A) (w : List (Fin (Diagram.darts D))) :=
  w.reverse.map (Diagram.flip D)

private def Rotated {T : Type} (u v : List T) : Prop :=
  ∃ a b, u = a ++ b ∧ v = b ++ a

/-- A contact, oriented in the direction of the exterior section. -/
private structure Contact {A G : Type} [Group G] (X : A → G) (ε : ℕ)
    (s w : SignedWord A) where
  onFace : Span s
  onSection : Span w
  start : G
  near_start : relDist X (evalG X onSection.pre) start ≤ ε
  near_end : relDist X (start * evalG X onFace.arc)
    (evalG X onSection.pre * evalG X onSection.arc) ≤ ε

/-- A band is a disk of old cells, or a shared boundary arc. The matching
dart lists record the attachment to the two sides. -/
private def Band {A : Type} (D : Diagram A)
    (face outer : List (Fin (Diagram.darts D))) (ε : ℕ)
    (support : Finset (Fin (Diagram.darts D))) : Prop :=
  (face = outer ∧ support = ∅) ∨
  ∃ (P : Diagram A) (e : Fin (Diagram.darts P) ↪ Fin (Diagram.darts D))
    (left right : List (Fin (Diagram.darts D))),
    Diagram.cost P = 0 ∧ left.length ≤ ε ∧ right.length ≤ ε ∧
    (∀ d, e (Diagram.flip P d) = Diagram.flip D (e d)) ∧
    (∀ f ∈ Diagram.inside P, ∃ g ∈ Diagram.inside D,
      f.1 = g.1 ∧ Rotated (f.2.map e) g.2) ∧
    Rotated ((Diagram.outside P).map e) (outer ++ right ++ reverseDarts D face ++ left) ∧
    support = (((Diagram.inside P).map Prod.snd).flatten.map e).toFinset

private structure Attached {m : ℕ} {A G : Type} [Group G] (X : A → G) (ε : ℕ)
    (D : Diagram A) (sideDarts : Fin m → List (Fin (Diagram.darts D)))
    (face : List (Fin (Diagram.darts D))) where
  side : Fin m
  onFace : Span face
  onSection : Span (sideDarts side)
  start : G
  near_start : relDist X (evalG X (Diagram.label D onSection.pre)) start ≤ ε
  near_end : relDist X (start * evalG X (Diagram.label D onFace.arc))
    (evalG X (Diagram.label D onSection.pre) * evalG X (Diagram.label D onSection.arc)) ≤ ε
  support : Finset (Fin (Diagram.darts D))
  band : Band D onFace.arc onSection.arc ε support

private structure FaceCover {m : ℕ} {A G : Type} [Group G] (X : A → G) (ε : ℕ) (r : SignedWord A)
    (D : Diagram A) (sideDarts : Fin m → List (Fin (Diagram.darts D))) where
  marked : Bool × List (Fin (Diagram.darts D))
  marked_mem : marked ∈ Diagram.inside D
  marked_true : marked.1 = true
  cycle : List (Fin (Diagram.darts D))
  rotation : Rotated (reverseDarts D marked.2) cycle
  relator : Diagram.label D cycle ∈ cyclicWords r
  perimeter : cycle.length = r.length
  contacts : List (Attached X ε D sideDarts cycle)
  disjoint_arcs : contacts.Pairwise (fun a b =>
    a.onFace.pre.length + a.onFace.arc.length ≤ b.onFace.pre.length ∨
    b.onFace.pre.length + b.onFace.arc.length ≤ a.onFace.pre.length)

private def FaceCover.outer {m : ℕ} {A G : Type} [Group G] {X : A → G} {ε : ℕ} {r : SignedWord A}
    {D : Diagram A} {sideDarts : Fin m → List (Fin (Diagram.darts D))}
    (f : FaceCover X ε r D sideDarts) : ℕ :=
  (f.contacts.map fun c => c.onFace.arc.length).sum

private structure Layout {A G : Type} [Group G] (X : A → G) (ε : ℕ) (r l : SignedWord A)
    (ws : List (SignedWord A)) (n : ℕ) where
  diagram : Diagram A
  fits : Fits X r l diagram
  cost : Diagram.cost diagram = n
  sections : Fin ws.length → List (Fin (Diagram.darts diagram))
  contour : (List.ofFn sections).flatten = Diagram.outside diagram
  section_labels : ∀ i, Diagram.label diagram (sections i) = ws.get i
  faces : Fin n → FaceCover X ε r diagram sections
  distinct_faces : Function.Injective (fun i => (faces i).marked)
  disjoint_exterior_arcs :
    ((List.ofFn fun i => ((faces i).contacts.map fun c => c.onSection.arc.toFinset)).flatten).Pairwise
      Disjoint
  disjoint_bands : ((List.ofFn fun i => ((faces i).contacts.map fun c => c.support)).flatten).Pairwise Disjoint

private structure Polygon {G : Type} (d : G → G → ℕ) where
  m : ℕ
  v : Fin m → G
  color : Fin m → Fin 3
  q : (i : Fin m) → Fin (d (v i) (v (nextVertex i)) + 1) → G
  geod : ∀ i, Geod d (v i) (v (nextVertex i)) (q i)
  originalLength : Fin m → ℕ

private def Polygon.length {G : Type} {d : G → G → ℕ} (P : Polygon d) (c : Fin 3) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => P.color i = c), d (P.v i) (P.v (nextVertex i))

private def Polygon.unbound {G : Type} {d : G → G → ℕ} (P : Polygon d) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => P.color i = 0), P.originalLength i

private def Polygon.Match {G : Type} {d : G → G → ℕ} (P : Polygon d) (C a : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ P.color i = 0 ∧ P.color j ≠ 2 ∧
    ∃ (i₀ i₁ : Fin (d (P.v i) (P.v (nextVertex i)) + 1))
      (j₀ j₁ : Fin (d (P.v j) (P.v (nextVertex j)) + 1)),
      i₀.val ≤ i₁.val ∧ j₀.val ≤ j₁.val ∧
      a ≤ 4000 * (i₁.val - i₀.val) ∧ a ≤ 4000 * (j₁.val - j₀.val) ∧
      ((d (P.q i i₀) (P.q j j₀) ≤ C ∧ d (P.q i i₁) (P.q j j₁) ≤ C) ∨
        (d (P.q i i₀) (P.q j j₁) ≤ C ∧ d (P.q i i₁) (P.q j j₀) ≤ C))

private def Polygon.Admissible {G : Type} {d : G → G → ℕ}
    (P : Polygon d) (ε C a : ℕ) : Prop :=
  P.length 2 ≤ ε * P.m ∧
    (∀ i, P.color i = 0 → P.originalLength i ≤ 3 * (d (P.v i) (P.v (nextVertex i)) + 2)) ∧
    ¬ P.Match C a

private structure Budget {A G : Type} [Group G] (X : A → G)
    (ε C a : ℕ) (r l : SignedWord A) (ws : List (SignedWord A)) (n : ℕ) where
  layout : Layout X ε r l ws n
  inner : Fin n → ℕ
  pairs : List (ℕ × ℕ)
  pair_count : pairs.length ≤ 5 * n
  pieces : ∀ p ∈ pairs, 256 * p.1 < r.length ∧ 256 * p.2 < r.length
  paired_total : (∑ i, inner i) ≤ (pairs.map fun p => p.1 + p.2).sum
  unbound : Fin n → ℕ
  regions : List (Polygon (relDist X))
  region_count : (regions.map Polygon.m).sum ≤ 212 * n
  unbound_total : (∑ i, unbound i) ≤ (regions.map Polygon.unbound).sum
  regions_good : ∀ P ∈ regions, P.Admissible ε C a
  partition : ∀ i, (layout.faces i).outer + inner i + unbound i = r.length

private def HighCoverage {A G : Type} [Group G] (X : A → G) (ε : ℕ)
    (r l : SignedWord A) (ws : List (SignedWord A)) (n : ℕ) : Prop :=
  ∃ (layout : Layout X ε r l ws n) (i : Fin n), 245 * r.length < 256 * (layout.faces i).outer

private def SectionContacts {A G : Type} [Group G] (X : A → G) (ε : ℕ)
    (r : SignedWord A) (ws : List (SignedWord A)) : Prop :=
  ∃ (s : SignedWord A), s ∈ cyclicWords r ∧
    ∃ contacts : (i : Fin ws.length) → Option (Contact X ε s (ws.get i)),
      243 * s.length < 256 * (∑ i, ((contacts i).map fun c => c.onFace.arc.length).getD 0)

private def Smaller {A G : Type} [Group G] (X : A → G) (ε : ℕ) (r : SignedWord A) (n : ℕ) : Prop :=
  ∀ (l : SignedWord A) (ws : List (SignedWord A)) (D : Diagram A),
    Diagram.cost D < n → Reduced X r l D → Sections X l ws →
    HighCoverage X ε r l ws (Diagram.cost D) ∧ SectionContacts X ε r ws

private def PolygonBound {A G : Type} [Group G] (X : A → G) (C T : ℕ) : Prop :=
  ∀ (P : Polygon (relDist X)) a, T ≤ a → a * P.m < P.length 0 →
    4000 * P.length 2 < a * P.m → P.Match C a

/-- Distinguished contact systems and the residual polygons obtained by
cutting their complementary regions. The induction supplies both coverage
and consolidated contacts in diagrams with fewer marked cells. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) →
    (¬ ∃ M : ℕ, ∀ x y : G, relDist X x y ≤ M) →
    Thin X → StablePaths X → LongPolygon X →
    ∃ ε ρ C T a : ℕ, PolygonBound X C T ∧ T ≤ a ∧ 4000 * ε < a ∧
      256 * ((3 * a + 6) * 212) < ρ ∧ 512 * (3 * (3 * ε + 2)) < ρ ∧
      ∀ r, SmallCancellation (evalG X) 255 ε ρ r →
        ∀ n, Smaller X ε r n →
          ∀ l ws D, Diagram.cost D = n → Reduced X r l D → Sections X l ws →
            Nonempty (Budget X ε C a r l ws n)

/-- Consolidate the exterior bands using the estimates in smaller regions.
Start with coverage above 245 parts. Minimize the total enclosed marked
cell count among candidates above 243 parts. A smaller enclosed region
can lose up to two parts and still supply a candidate for that minimum. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (ε ρ : ℕ), Function.Surjective (evalG X) →
    512 * (3 * (3 * ε + 2)) < ρ →
    ∀ r, SmallCancellation (evalG X) 255 ε ρ r →
      ∀ n, Smaller X ε r n →
        ∀ l ws D, Diagram.cost D = n → Reduced X r l D → Sections X l ws →
          HighCoverage X ε r l ws n → SectionContacts X ε r ws

/-- A residual polygon with no matched long sides has bounded total length
of unbound relator arcs. -/
def H3 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (ε C T a : ℕ),
    PolygonBound X C T → T ≤ a → 4000 * ε < a →
    ∀ P : Polygon (relDist X), P.Admissible ε C a → P.unbound ≤ (3 * a + 6) * P.m

/-- Two nearby relator segments give a piece unless the entire relators
are conjugate by the first connector. -/
theorem piece_or_conjugate {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) {ε ρ : ℕ} {r s t u v u' v' : SignedWord A}
    (hr : SmallCancellation (evalG X) 255 ε ρ r)
    (hₛ : s ∈ cyclicWords r) (hₜ : t ∈ cyclicWords r)
    (hsv : s = u ++ v) (htv : t = u' ++ v') {x y : G}
    (hleft : relDist X y x ≤ ε)
    (hright : relDist X (x * evalG X u) (y * evalG X u') ≤ ε) :
    (y⁻¹ * x) * evalG X s * (y⁻¹ * x)⁻¹ = evalG X t ∨
    256 * max u.length u'.length < s.length := by
  obtain ⟨a, haLen, ha⟩ := relDist_exists_word X hs y x
  obtain ⟨b, hbLen, hb⟩ := relDist_exists_word X hs (x * evalG X u) (y * evalG X u')
  have hac : evalG X a = y⁻¹ * x := by rw [← ha, inv_mul_cancel_left]
  have he : evalG X u' = evalG X a * evalG X u * evalG X b := by
    apply mul_left_cancel (a := y)
    rw [← mul_assoc, ← mul_assoc, ha, hb]
  by_cases hc : (y⁻¹ * x) * evalG X s * (y⁻¹ * x)⁻¹ = evalG X t
  · exact Or.inl hc
  · exact Or.inr (hr.2.2 s hₛ t hₜ u v u' v' a b hsv htv
      (haLen.le.trans hleft) (hbLen.le.trans hright) he (by simpa [hac] using hc))

private def gap (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

/-- A match between two geodesic sides transfers to any two Lipschitz paths
within distance K of the corresponding geodesic vertices. -/
theorem transfer_match {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X))
    {a b c d : G} {R K m n : ℕ}
    (p : Fin (relDist X a b + 1) → G) (q : Fin (relDist X c d + 1) → G)
    (hp : Geod (relDist X) a b p) (hq : Geod (relDist X) c d q)
    (x y : ℕ → G)
    (hx : ∀ i j, i ≤ m → j ≤ m → relDist X (x i) (x j) ≤ gap i j)
    (hy : ∀ i j, i ≤ n → j ≤ n → relDist X (y i) (y j) ≤ gap i j)
    (hnearX : ∀ k, ∃ i ≤ m, relDist X (p k) (x i) ≤ K)
    (hnearY : ∀ k, ∃ j ≤ n, relDist X (q k) (y j) ≤ K)
    {s t : Fin (relDist X a b + 1)} {u v : Fin (relDist X c d + 1)}
    (hstart : relDist X (p s) (q u) ≤ R) (hend : relDist X (p t) (q v) ≤ R) :
    ∃ i₀ i₁ j₀ j₁, i₀ ≤ m ∧ i₁ ≤ m ∧ j₀ ≤ n ∧ j₁ ≤ n ∧
      relDist X (x i₀) (y j₀) ≤ R + 2 * K ∧
      relDist X (x i₁) (y j₁) ≤ R + 2 * K ∧
      gap s.val t.val ≤ gap i₀ i₁ + 2 * K ∧
      gap u.val v.val ≤ gap j₀ j₁ + 2 * K := by
  obtain ⟨i₀, hi₀, hs₀⟩ := hnearX s
  obtain ⟨i₁, hi₁, hs₁⟩ := hnearX t
  obtain ⟨j₀, hj₀, ht₀⟩ := hnearY u
  obtain ⟨j₁, hj₁, ht₁⟩ := hnearY v
  have near {p₀ q₀ x₀ y₀ : G}
      (hx₀ : relDist X p₀ x₀ ≤ K) (hy₀ : relDist X q₀ y₀ ≤ K)
      (h : relDist X p₀ q₀ ≤ R) : relDist X x₀ y₀ ≤ R + 2 * K := by
    have h₀ := relDist_triangle X hs x₀ p₀ y₀
    have h₁ := relDist_triangle X hs p₀ q₀ y₀
    rw [relDist_symm X hs x₀ p₀] at h₀
    omega
  have far {p₀ p₁ x₀ x₁ : G} {k : ℕ}
      (hx₀ : relDist X p₀ x₀ ≤ K) (hx₁ : relDist X p₁ x₁ ≤ K)
      (h : relDist X x₀ x₁ ≤ k) : relDist X p₀ p₁ ≤ k + 2 * K := by
    have h₀ := relDist_triangle X hs p₀ x₀ p₁
    have h₁ := relDist_triangle X hs x₀ x₁ p₁
    rw [relDist_symm X hs x₁ p₁] at h₁
    omega
  refine ⟨i₀, i₁, j₀, j₁, hi₀, hi₁, hj₀, hj₁, near hs₀ ht₀ hstart,
    near hs₁ ht₁ hend, ?_, ?_⟩
  · simpa only [hp.2.2 s t, gap] using far hs₀ hs₁ (hx _ _ hi₀ hi₁)
  · simpa only [hq.2.2 u v, gap] using far ht₀ ht₁ (hy _ _ hj₀ hj₁)

/-- When the region between two contacts identifies their intervening
paths in the base group, the outside connectors bound the merged contact. -/
theorem merge_contacts {A G : Type} [Group G] (X : A → G) {ε : ℕ} {s w : SignedWord A}
    (first last : Contact X ε s w) (faceGap outerGap : SignedWord A)
    (hface : first.onFace.rest = faceGap ++ last.onFace.arc ++ last.onFace.rest)
    (houter : first.onSection.rest = outerGap ++ last.onSection.arc ++ last.onSection.rest)
    (hpre : last.onSection.pre = first.onSection.pre ++ first.onSection.arc ++ outerGap)
    (hstart : last.start = first.start * evalG X (first.onFace.arc ++ faceGap)) :
    ∃ merged : Contact X ε s w,
      merged.onFace.arc.length =
        first.onFace.arc.length + faceGap.length + last.onFace.arc.length := by
  let face : Span s :=
    ⟨first.onFace.pre, first.onFace.arc ++ faceGap ++ last.onFace.arc, last.onFace.rest, by
      simpa only [hface, List.append_assoc] using first.onFace.split⟩
  let outer : Span w :=
    ⟨first.onSection.pre, first.onSection.arc ++ outerGap ++ last.onSection.arc,
      last.onSection.rest, by
        simpa only [houter, List.append_assoc] using first.onSection.split⟩
  refine ⟨⟨face, outer, first.start, first.near_start, ?_⟩, ?_⟩
  · simpa only [face, outer, hstart, hpre, eval_append, mul_assoc] using last.near_end
  · simp only [face, List.length_append, Nat.add_assoc]

/-- The incidence count before and after cuts through complementary
regions. The outer region does not have a minimum degree requirement. -/
theorem residual_polygon_sides {n sections vertices edges regions gaps connectors sides : ℕ}
    (hn : 0 < n) (hsections : sections ≤ 4)
    (hvertices : vertices ≤ n + sections) (heuler : edges + 2 ≤ vertices + regions)
    (hdegrees : 3 * (regions - 1) ≤ 2 * edges)
    (hgaps : gaps ≤ 2 * edges + n + sections) (hconnectors : connectors ≤ 2 * edges)
    (hcuts : sides ≤ 4 * (gaps + connectors)) : sides ≤ 212 * n := by
  omega

/-- The two short sides each cost less than half a piece. The side along
the parent face costs less than a piece. -/
theorem coverage_after_short_contacts {p left parent right exterior : ℕ}
    (hleft : 512 * left < p) (hparent : 256 * parent < p) (hright : 512 * right < p)
    (htotal : 245 * p < 256 * (left + parent + right + exterior)) :
    243 * p < 256 * exterior := by
  omega

/-- In a metric of bounded diameter, no relator above the perimeter
threshold can satisfy the given quasigeodesic inequality. -/
theorem bounded_cancellation_empty {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) {M ε : ℕ}
    (hM : ∀ x y, relDist X x y ≤ M) (r : SignedWord A) :
    ¬ SmallCancellation (evalG X) 255 ε (3 * (M + 2) + 1) r := by
  intro hr
  have hrot : r ∈ cyclicWords r := ⟨[], r, Or.inl (by simp), by simp⟩
  obtain ⟨q, hqLen, he⟩ := relDist_exists_word X hs 1 (evalG X r)
  have hq : evalG X r = evalG X q := by simpa using he.symm
  have hlong := hr.1 r hrot
  have hshort := hr.2.1 r hrot [] r [] q (by simp) hq
  have hdist := hM 1 (evalG X r)
  omega

private theorem rotate_mem {A : Type} {r s t : SignedWord A}
    (h : s ∈ cyclicWords r) (ht : s.IsRotated t) : t ∈ cyclicWords r := by
  have step (b : SignedWord A) (hb : b = r ∨ b = invWord r)
      (hr : b.IsRotated s) : t ∈ cyclicWords r := by
    obtain ⟨n, hn, he⟩ := List.isRotated_iff_mod.mp (hr.trans ht)
    exact ⟨b.take n, b.drop n, by simpa only [List.take_append_drop] using hb,
      he.symm.trans (List.rotate_eq_drop_append_take hn)⟩
  obtain ⟨u, v, hu, rfl⟩ := h
  exact step (u ++ v) hu List.isRotated_append

theorem main : H1 → H2 → H3 →
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  classical
  intro h₁ h₂ h₃ A G inst X hs ht hk hp
  by_cases hbounded : ∃ M : ℕ, ∀ x y : G, relDist X x y ≤ M
  · obtain ⟨M, hM⟩ := hbounded
    exact ⟨0, 3 * (M + 2) + 1, fun r hr => (bounded_cancellation_empty X hs hM r hr).elim⟩
  obtain ⟨ε, ρ, C, T, a, hpoly, haT, haε, hρ, hshort, hsupply⟩ :=
    h₁ A G X hs hbounded ht hk hp
  refine ⟨ε, ρ, fun r hr l D hl hfit hpos hmin => ?_⟩
  have hrl : ρ ≤ r.length := by
    apply hr.1 r
    exact ⟨[], r, Or.inl (by simp), by simp⟩
  have inductionClaim (n : ℕ) :
      ∀ (w : SignedWord A) (ws : List (SignedWord A)) (E : Diagram A),
        Diagram.cost E = n → Reduced X r w E → Sections X w ws →
        HighCoverage X ε r w ws n ∧ SectionContacts X ε r ws := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w ws E hcost hred hsec
      have hsmall : Smaller X ε r n := fun v vs F hlt =>
        ih (Diagram.cost F) hlt v vs F rfl
      obtain ⟨B⟩ := hsupply r hr n hsmall w ws E hcost hred hsec
      have hi := (Nat.mul_le_mul_left 256 B.paired_total).trans
        (bound_inner_arcs n r.length B.pairs B.pair_count B.pieces)
      have hpSum : ∀ ps : List (Polygon (relDist X)),
          (∀ P ∈ ps, P.Admissible ε C a) →
          (ps.map Polygon.unbound).sum ≤ (3 * a + 6) * (ps.map Polygon.m).sum := by
        intro ps
        induction ps with
        | nil => simp
        | cons P ps ih' =>
          intro hall
          have hhead := h₃ A G X ε C T a hpoly haT haε P (hall _ List.mem_cons_self)
          have htail := ih' (fun Q hQ => hall Q (List.mem_cons_of_mem _ hQ))
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          omega
      have hu := B.unbound_total.trans <| (hpSum B.regions B.regions_good).trans
        (Nat.mul_le_mul_left _ B.region_count)
      have hn : 0 < n := hcost ▸ hred.2.1
      have hu' : 256 * (∑ i, B.unbound i) < n * r.length := by
        calc
          _ ≤ 256 * ((3 * a + 6) * (212 * n)) := Nat.mul_le_mul_left _ hu
          _ = n * (256 * ((3 * a + 6) * 212)) := by ring
          _ < n * r.length := Nat.mul_lt_mul_of_pos_left (hρ.trans_le hrl) hn
      obtain ⟨i, hi⟩ := exterior_averaging n r.length (fun i => (B.layout.faces i).outer)
        B.inner B.unbound B.partition hi hu'
      have hcover : HighCoverage X ε r w ws n := ⟨B.layout, i, hi⟩
      exact ⟨hcover, h₂ A G X ε ρ hs hshort r hr n hsmall w ws E hcost hred hsec hcover⟩
  have hsec : Sections X l [l] := by
    refine ⟨by simp, by simp, ?_⟩
    intro w hw u v z q he hq
    obtain rfl : w = l := by simpa using hw
    have hh := hl u v z q he hq
    omega
  obtain ⟨s, hs', contacts, hlen⟩ :=
    (inductionClaim (Diagram.cost D) l [l] D rfl ⟨hfit, hpos, hmin⟩ hsec).2
  let covered : Fin 1 → ℕ := fun i => ((contacts i).map fun c => c.onFace.arc.length).getD 0
  change 243 * s.length < 256 * (∑ i, covered i) at hlen
  rw [Fin.sum_univ_one] at hlen
  change 243 * s.length < 256 * (((contacts (0 : Fin 1)).map fun c => c.onFace.arc.length).getD 0)
    at hlen
  cases hc : contacts (0 : Fin 1) with
  | none => simp [hc] at hlen
  | some c =>
    have h' : 243 * s.length < 256 * c.onFace.arc.length := by simpa [hc] using hlen
    let t := (c.onFace.arc ++ c.onFace.rest) ++ c.onFace.pre
    have hrot : s.IsRotated t := by
      have he : s = c.onFace.pre ++ (c.onFace.arc ++ c.onFace.rest) := by
        simpa only [List.append_assoc] using c.onFace.split
      exact he ▸ List.isRotated_append
    refine ⟨c.onSection.pre, c.onSection.arc, c.onSection.rest, t, c.onFace.arc,
      c.onFace.rest ++ c.onFace.pre, c.start, c.onSection.split, rotate_mem hs' hrot,
      by simp [t, List.append_assoc], ?_, c.near_start, c.near_end⟩
    have hslen := hrot.perm.length_eq
    simp only [t, List.length_append] at hslen ⊢
    omega

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
