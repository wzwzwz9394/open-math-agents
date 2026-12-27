import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

open private SignedWord cyclicWords SmallCancellation from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private HalfGeodesic from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
open private evalGLetter evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1 (relDist_exists_word)

open scoped BigOperators

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1

variable {A G : Type} [Group G]
variable (X : A → G)

/-- The words labeling base faces. -/
private def shortWords (X : A → G) (B : ℕ) : Set (SignedWord A) :=
  {w | w.length ≤ B ∧ evalG X w = 1}

/-- The base presentation uses all null words of length at most B. -/
private def shortNulls (X : A → G) (B : ℕ) : Set (FreeGroup A) :=
  FreeGroup.mk '' shortWords X B

theorem eval_eq_lift (X : A → G) (w : SignedWord A) :
    evalG X w = FreeGroup.lift X (FreeGroup.mk w) := rfl

theorem eval_append (X : A → G) (u v : SignedWord A) :
    evalG X (u ++ v) = evalG X u * evalG X v := by
  simp [evalG, List.prod_append]

theorem eval_inv (X : A → G) (w : SignedWord A) :
    evalG X (FreeGroup.invRev w) = (evalG X w)⁻¹ := by
  simp only [eval_eq_lift, ← FreeGroup.inv_mk, map_inv]

theorem relDist_le_word (X : A → G) {x y : G} (w : SignedWord A)
    (h : x * evalG X w = y) : relDist X x y ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, h⟩


theorem relDist_self (x : G) : relDist X x x = 0 :=
  Nat.eq_zero_of_le_zero (relDist_le_word X [] (by simp [evalG]))

theorem relDist_symm (hs : Function.Surjective (evalG X)) (x y : G) :
    relDist X x y = relDist X y x := by
  have aux (u v : G) : relDist X v u ≤ relDist X u v := by
    obtain ⟨w, hlen, hw⟩ := relDist_exists_word X hs u v
    have h := relDist_le_word X (FreeGroup.invRev w) (y := u) (x := v)
      (by rw [eval_inv, ← hw, mul_inv_cancel_right])
    simpa [FreeGroup.invRev, hlen] using h
  exact le_antisymm (aux y x) (aux x y)

theorem relDist_triangle (hs : Function.Surjective (evalG X)) (x y z : G) :
    relDist X x z ≤ relDist X x y + relDist X y z := by
  obtain ⟨u, hu, hxy⟩ := relDist_exists_word X hs x y
  obtain ⟨v, hv, hyz⟩ := relDist_exists_word X hs y z
  have h := relDist_le_word X (u ++ v) (by rw [eval_append, ← mul_assoc, hxy, hyz])
  simpa [hu, hv] using h

private theorem prefix_composite (x : G) (w : SignedWord A) {i j : ℕ}
    (hij : i ≤ j) (_hj : j ≤ w.length) :
    (x * evalG X (w.take i)) * evalG X ((w.drop i).take (j - i)) =
      x * evalG X (w.take j) := by
  rw [mul_assoc, ← eval_append, ← List.take_add, Nat.add_sub_of_le hij]

theorem prefix_dist (hs : Function.Surjective (evalG X)) (x : G)
    (w : SignedWord A) (hw : w.length = relDist X x (x * evalG X w))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    relDist X (x * evalG X (w.take i)) (x * evalG X (w.take j)) = j - i := by
  let p := x * evalG X (w.take i)
  let q := x * evalG X (w.take j)
  let y := x * evalG X w
  change relDist X p q = j - i
  apply le_antisymm
  · refine (relDist_le_word X _ (prefix_composite X x w hij hj)).trans ?_
    simp
  · have hi : relDist X x p ≤ i := by
      refine (relDist_le_word X (w.take i) rfl).trans ?_
      simp
    have hj' : relDist X q y ≤ w.length - j := by
      refine (relDist_le_word X (w.drop j) ?_).trans_eq List.length_drop
      dsimp [q, y]
      rw [mul_assoc, ← eval_append, List.take_append_drop]
    have h := (relDist_triangle X hs x q y).trans
      (Nat.add_le_add_right (relDist_triangle X hs x p q) _)
    change w.length = relDist X x y at hw
    omega

theorem geod_of_word (hs : Function.Surjective (evalG X)) {x y : G}
    (w : SignedWord A) (hw : w.length = relDist X x y) (he : x * evalG X w = y) :
    Geod (relDist X) x y
      (fun i : Fin (relDist X x y + 1) => x * evalG X (w.take i.val)) := by
  refine ⟨by simp [evalG], by simpa [← hw], ?_⟩
  intro i j
  have hi : i.val ≤ w.length := by omega
  have hj : j.val ≤ w.length := by omega
  have hlen : w.length = relDist X x (x * evalG X w) := by rw [he, hw]
  rcases le_total i.val j.val with h | h
  · rw [prefix_dist X hs x w hlen h hj]
    omega
  · rw [relDist_symm X hs, prefix_dist X hs x w hlen h hi]
    omega


/-- A word-level disc filling with a cost that counts the new relator faces.
Adjacent mutually inverse letters can be folded or unfolded at zero cost. -/
private inductive Fills (base added : Set (SignedWord A)) : SignedWord A → ℕ → Prop
  | empty : Fills base added [] 0
  | baseFace {w} : w ∈ base → Fills base added w 0
  | newFace {w} : w ∈ added → Fills base added w 1
  | join {u w m n} : Fills base added u m → Fills base added w n →
      Fills base added (u ++ w) (m + n)
  | conjugate (u) {w n} : Fills base added w n →
      Fills base added (u ++ w ++ FreeGroup.invRev u) n
  | inverse {w n} : Fills base added w n → Fills base added (FreeGroup.invRev w) n
  | fold {u w n} : FreeGroup.Red.Step u w → Fills base added u n → Fills base added w n
  | expand {u w n} : FreeGroup.Red.Step u w → Fills base added w n → Fills base added u n

private def fillsElement (base added : Set (SignedWord A)) (n : ℕ) :
    FreeGroup A → Prop :=
  Quot.lift (fun w => Fills base added w n)
    (fun _ _ h => propext ⟨Fills.fold h, Fills.expand h⟩)

private theorem fills_of_mem_normalClosure (base added : Set (SignedWord A))
    (w : SignedWord A)
    (h : FreeGroup.mk w ∈ Subgroup.normalClosure (FreeGroup.mk '' (base ∪ added))) :
    ∃ n, Fills base added w n := by
  let D : Subgroup (FreeGroup A) :=
    { carrier := {z | ∃ n, fillsElement base added n z}
      one_mem' := ⟨0, Fills.empty⟩
      mul_mem' := by
        intro x y
        obtain ⟨u, rfl⟩ := Quot.exists_rep x
        obtain ⟨v, rfl⟩ := Quot.exists_rep y
        rintro ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, Fills.join hm hn⟩
      inv_mem' := by
        intro x
        obtain ⟨u, rfl⟩ := Quot.exists_rep x
        rintro ⟨n, hn⟩
        exact ⟨n, Fills.inverse hn⟩ }
  have : D.Normal := by
    constructor
    intro x hx g
    obtain ⟨v, rfl⟩ := Quot.exists_rep x
    obtain ⟨u, rfl⟩ := Quot.exists_rep g
    obtain ⟨n, hn⟩ : ∃ n, Fills base added v n := hx
    exact ⟨n, Fills.conjugate u hn⟩
  have hD : Subgroup.normalClosure (FreeGroup.mk '' (base ∪ added)) ≤ D := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨l, hl | hl, rfl⟩
    · exact ⟨0, Fills.baseFace hl⟩
    · exact ⟨1, Fills.newFace hl⟩
  exact hD h

private theorem fills_zero_evaluates (X : A → G) {base added : Set (SignedWord A)}
    (hb : ∀ w ∈ base, evalG X w = 1) {w : SignedWord A} {n : ℕ}
    (hw : Fills base added w n) (hn : n = 0) : evalG X w = 1 := by
  induction hw with
  | empty => rfl
  | baseFace hw => exact hb _ hw
  | newFace _ => omega
  | join _ _ hu hv =>
    rw [eval_append, hu (by omega), hv (by omega), one_mul]
  | conjugate _ _ ih =>
    rw [eval_append, eval_append, eval_inv, ih hn, mul_one, mul_inv_cancel]
  | inverse _ ih => rw [eval_inv, ih hn, inv_one]
  | fold hs _ ih =>
    exact (congrArg (FreeGroup.lift X) (Quot.sound hs)).symm.trans (ih hn)
  | expand hs _ ih =>
    exact (congrArg (FreeGroup.lift X) (Quot.sound hs)).trans (ih hn)

private theorem empty_added_cost {base : Set (SignedWord A)}
    {w : SignedWord A} {n : ℕ} (h : Fills base ∅ w n) : n = 0 := by
  induction h with
  | newFace hw => exact hw.elim
  | empty | baseFace => rfl
  | join _ _ hu hv => omega
  | conjugate _ _ ih | inverse _ ih | fold _ _ ih | expand _ _ ih => exact ih

private theorem enlarge_added {base added larger : Set (SignedWord A)}
    (hle : added ⊆ larger) {w : SignedWord A} {n : ℕ}
    (h : Fills base added w n) : Fills base larger w n := by
  induction h with
  | empty => exact Fills.empty
  | baseFace hw => exact Fills.baseFace hw
  | newFace hw => exact Fills.newFace (hle hw)
  | join _ _ hu hv => exact Fills.join hu hv
  | conjugate u _ ih => exact Fills.conjugate u ih
  | inverse _ ih => exact Fills.inverse ih
  | fold hs _ ih => exact Fills.fold hs ih
  | expand hs _ ih => exact Fills.expand hs ih

/-- Changing a word within the base group preserves its relative filling cost. -/
theorem fills_of_eval_eq (X : A → G) (B : ℕ)
    (hker : (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B))
    {added : Set (SignedWord A)} {u w : SignedWord A} {n : ℕ}
    (hu : Fills (shortWords X B) added u n) (huw : evalG X u = evalG X w) :
    Fills (shortWords X B) added w n := by
  let v := w ++ FreeGroup.invRev u
  have hv : FreeGroup.mk v ∈ (FreeGroup.lift X).ker := by
    change FreeGroup.lift X (FreeGroup.mk v) = 1
    rw [← eval_eq_lift, eval_append, eval_inv, huw, mul_inv_cancel]
  have hv' : FreeGroup.mk v ∈
      Subgroup.normalClosure (FreeGroup.mk '' (shortWords X B ∪ ∅)) := by
    rw [Set.union_empty]
    change FreeGroup.mk v ∈ Subgroup.normalClosure (shortNulls X B)
    rw [← hker]
    exact hv
  obtain ⟨k, hk⟩ := fills_of_mem_normalClosure (shortWords X B) ∅ v hv'
  obtain rfl : k = 0 := empty_added_cost hk
  have hvu := Fills.join (enlarge_added (Set.empty_subset added) hk) hu
  have hmk : FreeGroup.mk (v ++ u) = FreeGroup.mk w := by
    simp only [v, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_right]
  change fillsElement (shortWords X B) added (0 + n) (FreeGroup.mk (v ++ u)) at hvu
  rw [hmk, zero_add] at hvu
  exact hvu

private abbrev indexGap (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

/-- A geodesic and a discrete quasigeodesic with the same endpoints
have a bounded Hausdorff distance. -/
private def StablePaths (X : A → G) : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (p : ℕ → G)
    (q : Fin (relDist X (p 0) (p n) + 1) → G),
    (∀ i j, i ≤ n → j ≤ n → relDist X (p i) (p j) ≤ indexGap i j) →
    (∀ i j, i ≤ n → j ≤ n → indexGap i j ≤ 3 * (relDist X (p i) (p j) + 2)) →
    Geod (relDist X) (p 0) (p n) q →
    (∀ i ≤ n, ∃ j, relDist X (p i) (q j) ≤ K) ∧
    (∀ j, ∃ i ≤ n, relDist X (q j) (p i) ≤ K)

private def nextVertex {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The marked geodesic-polygon estimate used to bind long unpaired arcs.
The factor 4000 allows rounding subsegment endpoints to vertices. -/
private def LongPolygon (X : A → G) : Prop :=
  ∃ C D : ℕ, 0 < D ∧
    ∀ (m : ℕ) (v : Fin m → G) (color : Fin m → Fin 3)
      (q : (i : Fin m) → Fin (relDist X (v i) (v (nextVertex i)) + 1) → G),
      (∀ i, Geod (relDist X) (v i) (v (nextVertex i)) (q i)) →
      ∀ a ≥ D,
        let length (c : Fin 3) :=
          ∑ i ∈ Finset.univ.filter (fun i => color i = c), relDist X (v i) (v (nextVertex i))
        a * m < length 0 → 4000 * length 2 < a * m →
        ∃ i j, i ≠ j ∧ color i = 0 ∧ color j ≠ 2 ∧
          ∃ (i₀ i₁ : Fin (relDist X (v i) (v (nextVertex i)) + 1))
            (j₀ j₁ : Fin (relDist X (v j) (v (nextVertex j)) + 1)),
            i₀.val ≤ i₁.val ∧ j₀.val ≤ j₁.val ∧
            a ≤ 4000 * (i₁.val - i₀.val) ∧ a ≤ 4000 * (j₁.val - j₀.val) ∧
            ((relDist X (q i i₀) (q j j₀) ≤ C ∧ relDist X (q i i₁) (q j j₁) ≤ C) ∨
              (relDist X (q i i₀) (q j j₁) ≤ C ∧ relDist X (q i i₁) (q j j₀) ≤ C))

/-- Lift a null word in the quotient back to the presentation on the same alphabet. -/
private theorem lift_null (X : A → G) (B : ℕ)
    (hf : Function.Surjective (evalG X))
    (hker : (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B))
    (r l : SignedWord A)
    (hl : evalG X l ∈ Subgroup.normalClosure {evalG X r}) :
    FreeGroup.mk l ∈ Subgroup.normalClosure (shortNulls X B ∪ {FreeGroup.mk r}) := by
  let f := FreeGroup.lift X
  let N : Subgroup (FreeGroup A) := Subgroup.normalClosure {FreeGroup.mk r}
  let M : Subgroup (FreeGroup A) := Subgroup.normalClosure (shortNulls X B ∪ {FreeGroup.mk r})
  have hf' : Function.Surjective f := by
    intro g
    obtain ⟨w, hw⟩ := hf g
    exact ⟨FreeGroup.mk w, (eval_eq_lift X w).symm.trans hw⟩
  have hmap : N.map f = Subgroup.normalClosure {evalG X r} := by
    dsimp only [N]
    rw [Subgroup.map_normalClosure _ _ hf', Set.image_singleton, eval_eq_lift]
  have hl' : f (FreeGroup.mk l) ∈ N.map f := by
    rw [hmap]
    exact hl
  obtain ⟨y, hy, hye⟩ := hl'
  have hdiff : FreeGroup.mk l * y⁻¹ ∈ f.ker := by
    change f (FreeGroup.mk l * y⁻¹) = 1
    rw [map_mul, map_inv, hye, mul_inv_cancel]
  have h1 : f.ker ≤ M := hker.le.trans
    (Subgroup.normalClosure_mono Set.subset_union_left)
  have h2 : N ≤ M := Subgroup.normalClosure_mono Set.subset_union_right
  simpa only [inv_mul_cancel_right] using M.mul_mem (h1 hdiff) (h2 hy)

/-- Thin geodesic triangles give a presentation by uniformly bounded null words. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ B : ℕ, (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B)


/-- Thin triangles imply stability of quasigeodesics. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) →
    Thin X → StablePaths X

/-- Osin's marked polygon lemma, for vertices in the relative word metric. -/
def H3 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) →
    Thin X → LongPolygon X

/-- The disc-diagram form of the Greendlinger estimate for a bounded base presentation.
The four sides of the contiguity subdiagram are its two connectors and two arcs.
In Osin's appendix, stability and the polygon estimate bound the total length
of the unpaired relator arcs. The induction on the number of new faces
combines exterior contiguity regions into one region along the boundary. -/
def H4 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (B : ℕ),
    Function.Surjective (evalG X) → Thin X → StablePaths X → LongPolygon X →
    (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B) →
    ∃ ε ρ : ℕ, ∀ r : SignedWord A, SmallCancellation (evalG X) 255 ε ρ r →
      ∀ (l : SignedWord A) (n : ℕ), HalfGeodesic (evalG X) l → 0 < n →
        Fills (shortWords X B) {r} l n →
        (∀ w m, evalG X w = evalG X l → Fills (shortWords X B) {r} w m → n ≤ m) →
        ∃ (pre front rest s arc rem a b : SignedWord A),
          l = pre ++ front ++ rest ∧ s ∈ cyclicWords r ∧ s = arc ++ rem ∧
          256 * rem.length < 13 * s.length ∧ a.length ≤ ε ∧ b.length ≤ ε ∧
          evalG X (a ++ arc ++ b ++ FreeGroup.invRev front) = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  classical
  intro h₁ h₂ h₃ h₄ A G inst X hs ht
  obtain ⟨B, hB⟩ := h₁ A G X hs ht
  obtain ⟨ε, ρ, h⟩ := h₄ A G X B hs ht (h₂ A G X hs ht) (h₃ A G X hs ht) hB
  refine ⟨ε, ρ, fun r hr l hl hne hn => ?_⟩
  have hm : FreeGroup.mk l ∈
      Subgroup.normalClosure (FreeGroup.mk '' (shortWords X B ∪ {r})) := by
    rw [Set.image_union, Set.image_singleton]
    exact lift_null X B hs hB r l hn
  have hex := fills_of_mem_normalClosure (shortWords X B) {r} l hm
  let n := Nat.find hex
  have hfill : Fills (shortWords X B) {r} l n := Nat.find_spec hex
  have hpos : 0 < n := Nat.pos_of_ne_zero fun hzero =>
    hne (fills_zero_evaluates X (fun _ hw => hw.2) hfill hzero)
  obtain ⟨pre, front, rest, s, arc, rem, a, b, he, hs', har, hn', ha, hb, heval⟩ :=
    h r hr l n hl hpos hfill (fun _ _ he hw => Nat.find_min' hex (fills_of_eval_eq X B hB hw he))
  simp only [eval_append, eval_inv] at heval
  have hfront := mul_inv_eq_one.mp heval
  refine ⟨pre, front, rest, s, arc, rem, evalG X pre * evalG X a,
    he, hs', har, by omega, (relDist_le_word X a rfl).trans ha, ?_⟩
  refine (relDist_le_word X b ?_).trans hb
  rw [mul_assoc, mul_assoc, ← hfront, mul_assoc]

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
