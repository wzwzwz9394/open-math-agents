import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! The marked polygon estimate from a bounded partition and side coverage. -/

open private evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private LongPolygon nextVertex from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (relDist_symm relDist_triangle)

open scoped BigOperators

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join

structure Polygon {G : Type} (d : G → G → ℕ) where
  n : ℕ
  v : Fin n → G
  color : Fin n → Fin 3
  path : (i : Fin n) → Fin (d (v i) (v (nextVertex i)) + 1) → G
  geod : ∀ i, Geod d (v i) (v (nextVertex i)) (path i)

variable {G : Type} {d : G → G → ℕ}

abbrev Polygon.len (P : Polygon d) (i : Fin P.n) : ℕ := d (P.v i) (P.v (nextVertex i))

def Polygon.total (P : Polygon d) (c : Fin 3) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => P.color i = c), P.len i

structure SideEmbedding (P Q : Polygon d) (i : Fin Q.n) where
  origin : Fin P.n
  color_eq : P.color origin = Q.color i
  offset : ℕ
  fits : offset + Q.len i ≤ P.len origin
  path_eq : ∀ k : Fin (Q.len i + 1),
    Q.path i k = P.path origin ⟨offset + k.val, by
      change offset + k.val < P.len origin + 1
      have hk := k.isLt
      omega⟩

structure Piece (P : Polygon d) where
  poly : Polygon d
  min_sides : 2 ≤ poly.n
  max_sides : poly.n ≤ 19
  embed : ∀ i : Fin poly.n, poly.color i ≠ 2 → SideEmbedding P poly i
  distinct : ∀ i j hi hj, (embed i hi).origin = (embed j hj).origin → i = j

private def Overlap (P : Polygon d) (R a : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ P.color i = 0 ∧ P.color j ≠ 2 ∧
    ∃ (i₀ i₁ : Fin (P.len i + 1)) (j₀ j₁ : Fin (P.len j + 1)),
      i₀.val ≤ i₁.val ∧ j₀.val ≤ j₁.val ∧
      a ≤ 4000 * (i₁.val - i₀.val) ∧ a ≤ 4000 * (j₁.val - j₀.val) ∧
      ((d (P.path i i₀) (P.path j j₀) ≤ R ∧ d (P.path i i₁) (P.path j j₁) ≤ R) ∨
       (d (P.path i i₀) (P.path j j₁) ≤ R ∧ d (P.path i i₁) (P.path j j₀) ≤ R))

private theorem lift_overlap {P : Polygon d} (Q : Piece P) {R a : ℕ}
    (h : Overlap Q.poly R a) : Overlap P R a := by
  obtain ⟨i, j, hij, hi, hj, i₀, i₁, j₀, j₁, hii, hjj, hli, hlj, hd⟩ := h
  have hi' : Q.poly.color i ≠ 2 := by simp [hi]
  let I := Q.embed i hi'
  let J := Q.embed j hj
  let f (k : Fin (Q.poly.len i + 1)) : Fin (P.len I.origin + 1) :=
    ⟨I.offset + k.val, by have := I.fits; omega⟩
  let g (k : Fin (Q.poly.len j + 1)) : Fin (P.len J.origin + 1) :=
    ⟨J.offset + k.val, by have := J.fits; omega⟩
  refine ⟨I.origin, J.origin, fun he => hij (Q.distinct i j hi' hj he),
    I.color_eq.trans hi, J.color_eq ▸ hj, f i₀, f i₁, g j₀, g j₁, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [f] using hii
  · simpa [g] using hjj
  · simpa [f, Nat.add_sub_add_left] using hli
  · simpa [g, Nat.add_sub_add_left] using hlj
  · rw [← I.path_eq i₀, ← I.path_eq i₁, ← J.path_eq j₀, ← J.path_eq j₁]
    exact hd

private theorem choose_side {P : Polygon d} {n a K : ℕ} (Q : Fin n → Piece P)
    (hcount : (∑ k, (Q k).poly.n) ≤ 5 * P.n)
    (hmarked : (∑ k, (Q k).poly.total 0) = P.total 0)
    (hbad : (∑ k, (Q k).poly.total 2) ≤ P.total 2 + K * P.n)
    (ha : 100 * K ≤ a) (h0 : a * P.n < P.total 0)
    (h2 : 4000 * P.total 2 < a * P.n) :
    ∃ (k : Fin n) (i : Fin (Q k).poly.n),
      (Q k).poly.color i = 0 ∧ a < 20 * (Q k).poly.len i ∧
        2 * (Q k).poly.total 2 < (Q k).poly.len i := by
  classical
  by_contra! h
  have hlocal (k : Fin n) :
      20 * (Q k).poly.total 0 ≤ a * (Q k).poly.n + 760 * (Q k).poly.total 2 := by
    let S := (Q k).poly
    have hp (i : Fin S.n) (hi : i ∈ Finset.univ.filter (fun i => S.color i = 0)) :
        20 * S.len i ≤ a + 40 * S.total 2 := by
      have hi' := (Finset.mem_filter.mp hi).2
      by_cases hlarge : a < 20 * S.len i
      · have hsmall : S.len i ≤ 2 * S.total 2 := h k i hi' hlarge
        omega
      · omega
    calc
      20 * S.total 0 ≤ (Finset.univ.filter (fun i => S.color i = 0)).card *
          (a + 40 * S.total 2) := by
        rw [Polygon.total, Finset.mul_sum]
        exact Finset.sum_le_card_nsmul _ _ _ hp
      _ ≤ S.n * (a + 40 * S.total 2) := by
        apply Nat.mul_le_mul_right
        simpa using Finset.card_filter_le (s := Finset.univ) (fun i => S.color i = 0)
      _ ≤ a * S.n + 760 * S.total 2 := by
        rw [Nat.mul_add, Nat.mul_comm S.n a, ← Nat.mul_assoc]
        have hn : S.n ≤ 19 := (Q k).max_sides
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun k _ => hlocal k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hmarked] at hsum
  have hn := Nat.mul_le_mul_left a hcount
  have hb := Nat.mul_le_mul_left 760 hbad
  have hk := Nat.mul_le_mul_right P.n ha
  rw [Nat.mul_assoc] at hk
  rw [show a * (5 * P.n) = 5 * (a * P.n) by ring] at hn
  rw [Nat.mul_add] at hb
  omega

private theorem geod_sub {P : Polygon d} (i : Fin P.n)
    (s t : Fin (P.len i + 1)) (h : s ≤ t) :
    d (P.path i s) (P.path i t) = t.val - s.val := by
  rw [(P.geod i).2.2]
  have h' : (s.val : ℤ) ≤ (t.val : ℤ) := by exact_mod_cast (show s.val ≤ t.val from h)
  omega

private theorem fiber_bound {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) (P : Polygon (relDist X))
    (R a : ℕ) (i : Fin P.n) (hi : P.color i = 0)
    (cover : ∀ k : Fin (P.len i + 1),
      ∃ (j : Fin P.n) (l : Fin (P.len j + 1)),
        i ≠ j ∧ relDist X (P.path i k) (P.path j l) ≤ R)
    (noOverlap : ¬ Overlap P R a) :
    P.len i + 1 ≤ P.n * (a / 4000 + 2 * R + 1) + P.total 2 := by
  classical
  choose j l hne hclose using cover
  let fiber (t : Fin P.n) := Finset.univ.filter (fun k => j k = t)
  let b := a / 4000 + 2 * R + 1
  have count (t : Fin P.n) :
      (fiber t).card ≤ b + if P.color t = 2 then P.len t else 0 := by
    by_cases hf : (fiber t).Nonempty
    · let u := (fiber t).min' hf
      let v := (fiber t).max' hf
      have huv : u ≤ v := Finset.min'_le_max' (fiber t) hf
      have hu : j u = t := (Finset.mem_filter.mp (show u ∈ fiber t from
        Finset.min'_mem (fiber t) hf)).2
      have hv : j v = t := (Finset.mem_filter.mp (show v ∈ fiber t from
        Finset.max'_mem (fiber t) hf)).2
      have close_for (k : Fin (P.len i + 1)) (r : Fin P.n) (hr : j k = r) :
          ∃ k' : Fin (P.len r + 1), relDist X (P.path i k) (P.path r k') ≤ R := by
        subst r
        exact ⟨l k, hclose k⟩
      obtain ⟨u', hU⟩ := close_for u t hu
      obtain ⟨v', hV⟩ := close_for v t hv
      have hcard : (fiber t).card ≤ v.val - u.val + 1 := by
        have hf' : (fiber t).card ≤ (Finset.Icc u.val v.val).card := by
          refine Finset.card_le_card_of_injOn (fun k => k.val) ?_ (fun _ _ _ _ he => Fin.ext he)
          intro k hk
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
        rw [Nat.card_Icc] at hf'
        have hval : u.val ≤ v.val := huv
        omega
      have hdist (w z : G) (hw : relDist X (P.path i u) w ≤ R)
          (hz : relDist X (P.path i v) z ≤ R) :
          v.val - u.val ≤ relDist X w z + 2 * R ∧
          relDist X w z ≤ v.val - u.val + 2 * R := by
        have h₁ := relDist_triangle X hs (P.path i u) w (P.path i v)
        have h₂ := relDist_triangle X hs w z (P.path i v)
        have h₃ := relDist_triangle X hs w (P.path i u) z
        have h₄ := relDist_triangle X hs (P.path i u) (P.path i v) z
        rw [geod_sub i u v huv] at h₁ h₄
        rw [relDist_symm X hs z (P.path i v)] at h₂
        rw [relDist_symm X hs w (P.path i u)] at h₃
        omega
      have short {s t' : Fin (P.len t + 1)} (hst : s ≤ t')
          (hgap : v.val - u.val ≤ t'.val - s.val + 2 * R)
          (hgap' : t'.val - s.val ≤ v.val - u.val + 2 * R)
          (hends :
            (relDist X (P.path i u) (P.path t s) ≤ R ∧
             relDist X (P.path i v) (P.path t t') ≤ R) ∨
            (relDist X (P.path i u) (P.path t t') ≤ R ∧
             relDist X (P.path i v) (P.path t s) ≤ R)) :
          (fiber t).card ≤ b + if P.color t = 2 then P.len t else 0 := by
        have hl : t'.val ≤ P.len t := by have := t'.isLt; omega
        by_cases ht : P.color t = 2
        · rw [if_pos ht]
          dsimp [b]
          omega
        · rw [if_neg ht, add_zero]
          by_contra hh
          have h₁ : a ≤ 4000 * (v.val - u.val) := by dsimp [b] at hh; omega
          have h₂ : a ≤ 4000 * (t'.val - s.val) := by dsimp [b] at hh; omega
          exact noOverlap ⟨i, t, hu ▸ hne u, hi, ht, u, v, s, t', huv, hst, h₁, h₂, hends⟩
      have hd := hdist _ _ hU hV
      rcases le_total u' v' with h | h
      · rw [geod_sub t u' v' h] at hd
        exact short h hd.1 hd.2 (Or.inl ⟨hU, hV⟩)
      · rw [relDist_symm X hs (P.path t u') (P.path t v'), geod_sub t v' u' h] at hd
        exact short h hd.1 hd.2 (Or.inr ⟨hU, hV⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
      exact Nat.zero_le _
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := j) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change (Finset.univ : Finset (Fin (P.len i + 1))).card =
    ∑ t, (fiber t).card at hcount
  rw [Finset.card_univ, Fintype.card_fin] at hcount
  calc
    P.len i + 1 = ∑ t, (fiber t).card := hcount
    _ ≤ ∑ t, (b + if P.color t = 2 then P.len t else 0) :=
      Finset.sum_le_sum fun t _ => count t
    _ = P.n * b + P.total 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Polygon.total]
      simp

/-- Balanced cuts split a polygon into bounded polygons with linear total cost.
New sides have color two, and all other sides retain their original indices. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ K : ℕ, ∀ P : Polygon (relDist X), ∃ (n : ℕ) (piece : Fin n → Piece P),
      (∑ k, (piece k).poly.n) ≤ 5 * P.n ∧
      (∑ k, (piece k).poly.total 0) = P.total 0 ∧
      (∑ k, (piece k).poly.total 2) ≤ P.total 2 + K * P.n

/-- Each vertex on a side of a bounded polygon lies near a different side. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ R : ℕ, ∀ (P : Polygon (relDist X)), 2 ≤ P.n → P.n ≤ 19 →
      ∀ (i : Fin P.n) (k : Fin (P.len i + 1)),
        ∃ (j : Fin P.n) (l : Fin (P.len j + 1)),
          i ≠ j ∧ relDist X (P.path i k) (P.path j l) ≤ R

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro h₁ h₂ A G inst X hs ht
  obtain ⟨K, hK⟩ := h₁ A G X hs ht
  obtain ⟨R, hR⟩ := h₂ A G X hs ht
  refine ⟨R, 100 * K + 2000 * (2 * R + 1) + 1, by omega, ?_⟩
  intro m v color q hq a ha
  let P : Polygon (relDist X) := ⟨m, v, color, q, hq⟩
  change a * P.n < P.total 0 → 4000 * P.total 2 < a * P.n → Overlap P R a
  intro h0 h2
  obtain ⟨n, Q, hn, hm, hb⟩ := hK P
  obtain ⟨k, i, hi, hl, hbad⟩ := choose_side Q hn hm hb (by omega) h0 h2
  apply lift_overlap (Q k)
  by_contra noOverlap
  let S := (Q k).poly
  let b := a / 4000 + 2 * R + 1
  have hc : S.len i + 1 ≤ S.n * b + S.total 2 :=
    fiber_bound X hs S R a i hi (hR S (Q k).min_sides (Q k).max_sides i) noOverlap
  have hn' : S.n * b ≤ 19 * b := Nat.mul_le_mul_right b (Q k).max_sides
  change a < 20 * S.len i at hl
  change 2 * S.total 2 < S.len i at hbad
  dsimp [b] at hc hn'
  omega

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join

open private evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private nextVertex from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join (Polygon Polygon.n Polygon.v Polygon.color Polygon.total Piece Piece.poly Piece.mk SideEmbedding.mk)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
  (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (relDist_self relDist_symm relDist_triangle geod_of_word)


/- Metric lemmas for the short balanced cuts in a geodesic polygon. -/


namespace MarkedPolygonChords

variable {G : Type} (d : G → G → ℕ)

def Geod (x y : G) (q : Fin (d x y + 1) → G) : Prop :=
  q 0 = x ∧ q (Fin.last _) = y ∧
    ∀ i j, d (q i) (q j) = Int.natAbs ((i.val : ℤ) - j.val)

def ThinAt (δ : ℕ) : Prop :=
  ∀ (x y z : G) (xy : Fin (d x y + 1) → G)
    (xz : Fin (d x z + 1) → G) (yz : Fin (d y z + 1) → G),
    Geod d x y xy → Geod d x z xz → Geod d y z yz →
    ∀ i, (∃ j, d (xy i) (xz j) ≤ δ) ∨ (∃ j, d (xy i) (yz j) ≤ δ)

private def reverseIndex {x y : G} (hsym : d y x = d x y)
    (i : Fin (d y x + 1)) : Fin (d x y + 1) :=
  ⟨d y x - i.val, by omega⟩

private theorem reverse_geod {x y : G} (hsym : d y x = d x y)
    {q : Fin (d x y + 1) → G} (hq : Geod d x y q) :
    Geod d y x (fun i => q (reverseIndex d hsym i)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : reverseIndex d hsym 0 = Fin.last _ := Fin.ext (by simp [reverseIndex, hsym])
    exact (congrArg q h).trans hq.2.1
  · have h : reverseIndex d hsym (Fin.last _) = 0 := Fin.ext (by simp [reverseIndex])
    exact (congrArg q h).trans hq.1
  · intro i j
    rw [hq.2.2]
    have hi := i.isLt
    have hj := j.isLt
    simp only [reverseIndex]
    omega

theorem chord_near_chain (δ : ℕ) (ht : ThinAt d δ)
    (hzero : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hex : ∀ x y, ∃ q, Geod d x y q)
    (v : ℕ → G) (w : (j : ℕ) → Fin (d (v j) (v (j + 1)) + 1) → G)
    (hw : ∀ j, Geod d (v j) (v (j + 1)) (w j))
    (B s t : ℕ) (hst : s < t) (hBt : t - s ≤ 2 ^ B)
    (q : Fin (d (v s) (v t) + 1) → G) (hq : Geod d (v s) (v t) q)
    (k : Fin (d (v s) (v t) + 1)) :
    ∃ j, s ≤ j ∧ j < t ∧ ∃ l, d (q k) (w j l) ≤ (B + 1) * δ := by
  induction B generalizing s t with
  | zero =>
    have ht' : t = s + 1 := by simp only [pow_zero] at hBt; omega
    subst t
    obtain ⟨r, hr⟩ := hex (v s) (v s)
    rcases ht (v s) (v (s + 1)) (v s) q r _
        hq hr (reverse_geod d (hsym _ _) (hw s)) k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj0 : j = 0 := Fin.ext (by have hj := j.isLt; have hz := hzero (v s); omega)
      rw [hj0, hr.1, ← (hw s).1] at hj
      exact ⟨s, le_rfl, Nat.lt_succ_self _, 0, by simpa using hj⟩
    · exact ⟨s, le_rfl, Nat.lt_succ_self _, _, by simpa using hj⟩
  | succ B ih =>
    by_cases hsmall : t - s ≤ 2 ^ B
    · obtain ⟨j, hsj, hjt, l, hl⟩ := ih s t hst hsmall q hq k
      exact ⟨j, hsj, hjt, l, hl.trans (Nat.mul_le_mul_right _ (by omega))⟩
    · let mid := (s + t) / 2
      have hs : s < mid := by
        have hp : 0 < (2 : ℕ) ^ B := by positivity
        dsimp [mid]
        omega
      have hm : mid < t := by dsimp [mid]; omega
      rw [pow_succ] at hBt
      have hleft : mid - s ≤ 2 ^ B := by dsimp [mid]; omega
      have hright : t - mid ≤ 2 ^ B := by dsimp [mid]; omega
      obtain ⟨p, hp⟩ := hex (v s) (v mid)
      obtain ⟨r, hr⟩ := hex (v mid) (v t)
      rcases ht (v s) (v t) (v mid) q p _ hq hp (reverse_geod d (hsym _ _) hr) k with
        ⟨l, hl⟩ | ⟨l, hl⟩
      · obtain ⟨j, hsj, hjm, z, hz⟩ := ih s mid hs hleft p hp l
        refine ⟨j, hsj, hjm.trans hm, z, ?_⟩
        have := htri (q k) (p l) (w j z)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · let l' := reverseIndex d (hsym (v t) (v mid)) l
        obtain ⟨j, hmj, hjt, z, hz⟩ := ih mid t hm hright r hr l'
        refine ⟨j, hs.le.trans hmj, hjt, z, ?_⟩
        change d (q k) (r l') ≤ δ at hl
        have := htri (q k) (r l') (w j z)
        rw [Nat.add_mul, Nat.one_mul]
        omega

theorem opposite_sides (δ : ℕ) (ht : ThinAt d δ)
    (hzero : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {a b c e : G} {ac : Fin (d a c + 1) → G} {ab : Fin (d a b + 1) → G}
    {cb : Fin (d c b + 1) → G} {ae : Fin (d a e + 1) → G}
    {ce : Fin (d c e + 1) → G}
    (hac : Geod d a c ac) (hab : Geod d a b ab) (hcb : Geod d c b cb)
    (hae : Geod d a e ae) (hce : Geod d c e ce) :
    (∃ i j, d (ab i) (ce j) ≤ 2 * δ + 1) ∨
    (∃ i j, d (cb i) (ae j) ≤ 2 * δ + 1) := by
  classical
  let near (k : ℕ) := ∃ (hk : k < d a c + 1) (j : Fin (d c b + 1)),
    d (ac ⟨k, hk⟩) (cb j) ≤ δ
  have hex : ∃ k, near k := by
    refine ⟨d a c, Nat.lt_succ_self _, 0, ?_⟩
    change d (ac (Fin.last _)) (cb 0) ≤ δ
    rw [hac.2.1, hcb.1, hzero]
    exact Nat.zero_le _
  let k := Nat.find hex
  obtain ⟨hk, j, hj⟩ := Nat.find_spec hex
  let u : Fin (d a c + 1) := ⟨k, hk⟩
  have hj' : d (ac u) (cb j) ≤ δ := hj
  rcases ht a c e ac ae ce hac hae hce u with ⟨l, hl⟩ | ⟨l, hl⟩
  · right
    refine ⟨j, l, ?_⟩
    have h := htri (cb j) (ac u) (ae l)
    rw [hsym (cb j) (ac u)] at h
    omega
  · left
    obtain ⟨i, hi⟩ : ∃ i, d (ac u) (ab i) ≤ δ + 1 := by
      by_cases hz : k = 0
      · have hu : u = 0 := Fin.ext hz
        exact ⟨0, by rw [hu, hac.1, hab.1, hzero]; omega⟩
      · let w : Fin (d a c + 1) := ⟨k - 1, by omega⟩
        have hd : d (ac u) (ac w) = 1 := by
          rw [hac.2.2]
          dsimp [u, w]
          omega
        rcases ht a c b ac ab cb hac hab hcb w with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨i, by have := htri (ac u) (ac w) (ab i); omega⟩
        · exact False.elim (Nat.find_min hex (show k - 1 < k by omega) ⟨w.isLt, i, hi⟩)
    have h := htri (ab i) (ac u) (ce l)
    rw [hsym (ab i) (ac u)] at h
    exact ⟨i, l, by omega⟩


private theorem reverse_twice {x y : G} (e : d y x = d x y)
    (k : Fin (d x y + 1)) :
    reverseIndex d e (reverseIndex d e.symm k) = k := by
  apply Fin.ext
  have hk := k.isLt
  dsimp [reverseIndex]
  omega

private theorem geod_eq_src {x y z : G} (h : x = y)
    {q : Fin (d y z + 1) → G} (hq : Geod d y z q) :
    Geod d x z (fun k => q (Fin.cast (congrArg (fun v => d v z + 1) h) k)) := by
  subst x
  exact hq

/-- A short chord between two different sides separates the side counts. -/
theorem balanced_chord (δ : ℕ) (ht : ThinAt d δ)
    (hzero : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hex : ∀ x y, ∃ q, Geod d x y q)
    (v : ℕ → G) (w : (j : ℕ) → Fin (d (v j) (v (j + 1)) + 1) → G)
    (hw : ∀ j, Geod d (v j) (v (j + 1)) (w j)) (m : ℕ)
    (hm : 20 ≤ m) (hcycle : v m = v 0) :
    ∃ (i j : ℕ) (u : Fin (d (v i) (v (i + 1)) + 1))
      (z : Fin (d (v j) (v (j + 1)) + 1)),
      i < j ∧ j < m ∧
      5 ≤ j - i + 2 ∧ 5 ≤ m - (j - i) + 2 ∧
      m ≤ 4 * (j - i + 2) ∧ m ≤ 4 * (m - (j - i) + 2) ∧
      d (w i u) (w j z) ≤ (2 * δ + 1) * (2 * m.log2 + 5) := by
  let B := m.log2 + 1
  have hpow : m ≤ 2 ^ B := by
    exact ((Nat.log2_lt (show m ≠ 0 by omega)).1 (Nat.lt_succ_self m.log2)).le
  have near (s t : ℕ) (hst : s < t) (htm : t ≤ m)
      (q : Fin (d (v s) (v t) + 1) → G) (hq : Geod d (v s) (v t) q) (k) :
      ∃ j, s ≤ j ∧ j < t ∧ ∃ l, d (q k) (w j l) ≤ (B + 1) * δ :=
    chord_near_chain d δ ht hzero hsym htri hex v w hw B s t hst
      ((show t - s ≤ m by omega).trans hpow) q hq k
  have nearRev (s t : ℕ) (hst : s < t) (htm : t ≤ m)
      (q : Fin (d (v t) (v s) + 1) → G) (hq : Geod d (v t) (v s) q) (k) :
      ∃ j, s ≤ j ∧ j < t ∧ ∃ l, d (q k) (w j l) ≤ (B + 1) * δ := by
    have he := hsym (v s) (v t)
    obtain ⟨j, hj, hj', l, hl⟩ := near s t hst htm _ (reverse_geod d he hq)
      (reverseIndex d he.symm k)
    exact ⟨j, hj, hj', l, by
      change d (q (reverseIndex d he (reverseIndex d he.symm k))) (w j l) ≤ _ at hl
      simpa only [reverse_twice d he k] using hl⟩
  let b := m / 4
  let c := m / 2
  let e := 3 * m / 4
  obtain ⟨ac, hac⟩ := hex (v 0) (v c)
  obtain ⟨ab, hab⟩ := hex (v 0) (v b)
  obtain ⟨cb, hcb⟩ := hex (v c) (v b)
  obtain ⟨ae, hae⟩ := hex (v 0) (v e)
  obtain ⟨ce, hce⟩ := hex (v c) (v e)
  have htail (k : Fin (d (v 0) (v e) + 1)) :
      ∃ j, e ≤ j ∧ j < m ∧ ∃ l, d (ae k) (w j l) ≤ (B + 1) * δ := by
    have hs : e < m := by dsimp [e]; omega
    let cast (k : Fin (d (v m) (v e) + 1)) : Fin (d (v 0) (v e) + 1) :=
      Fin.cast (congrArg (fun y => d y (v e) + 1) hcycle) k
    have hq : Geod d (v m) (v e) (fun k => ae (cast k)) := geod_eq_src d hcycle hae
    let k' : Fin (d (v m) (v e) + 1) :=
      Fin.cast (congrArg (fun y => d y (v e) + 1) hcycle.symm) k
    obtain ⟨j, hj, hj', l, hl⟩ := nearRev e m hs le_rfl _ hq k'
    have hk : cast k' = k := Fin.ext (by simp [cast, k'])
    exact ⟨j, hj, hj', l, by
      change d (ae (cast k')) (w j l) ≤ _
      rw [hk]
      change d (ae (cast k')) (w j l) ≤ _ at hl
      rwa [hk] at hl⟩
  have combine {u z x y : G} (hx : d u x ≤ (B + 1) * δ)
      (hy : d z y ≤ (B + 1) * δ) (huv : d u z ≤ 2 * δ + 1) :
      d x y ≤ (2 * δ + 1) * (2 * m.log2 + 5) := by
    have h₁ := htri x u y
    rw [hsym x u] at h₁
    have h₂ := htri u z y
    have hcore : d x y ≤ 2 * ((B + 1) * δ) + (2 * δ + 1) := by omega
    refine hcore.trans ?_
    dsimp [B]
    calc
      2 * ((m.log2 + 1 + 1) * δ) + (2 * δ + 1) =
          2 * δ * m.log2 + 6 * δ + 1 := by ring
      _ ≤ (2 * δ + 1) * (2 * m.log2 + 5) := by nlinarith
  rcases opposite_sides d δ ht hzero hsym htri hac hab hcb hae hce with ⟨p, q, hpq⟩ | ⟨p, q, hpq⟩
  · obtain ⟨i, _, hi, u, hu⟩ := near 0 b (by dsimp [b]; omega) (by dsimp [b]; omega) ab hab p
    obtain ⟨j, hj, hj', z, hz⟩ := near c e (by dsimp [c,e]; omega) (by dsimp [e]; omega) ce hce q
    dsimp [b,c,e] at hi hj hj'
    exact ⟨i, j, u, z, by omega, by omega, by omega, by omega, by omega, by omega, combine hu hz hpq⟩
  · obtain ⟨i, hi, hi', u, hu⟩ := nearRev b c (by dsimp [b,c]; omega) (by dsimp [c]; omega) cb hcb p
    obtain ⟨j, hj, hj', z, hz⟩ := htail q
    dsimp [b,c,e] at hi hi' hj
    exact ⟨i, j, u, z, by omega, hj', by omega, by omega, by omega, by omega, combine hu hz hpq⟩

end MarkedPolygonChords

/- A cut through the interiors of two sides of a polygon. -/


namespace MarkedPolygonCut

open scoped BigOperators

variable {G : Type} {d : G → G → ℕ}

structure Side (d : G → G → ℕ) where
  len : ℕ
  color : Fin 3
  path : Fin (len + 1) → G
  isom : ∀ i j, d (path i) (path j) = Int.natAbs ((i.val : ℤ) - j.val)

abbrev Side.first (S : Side d) := S.path 0
abbrev Side.last (S : Side d) := S.path (Fin.last _)

def Side.slice (S : Side d) (a b : Fin (S.len + 1)) (h : a ≤ b) : Side d where
  len := b.val - a.val
  color := S.color
  path k := S.path ⟨a.val + k.val, by
    have hk := k.isLt
    have ha : a.val ≤ b.val := h
    have hb := b.isLt
    omega⟩
  isom := by
    intro i j
    rw [S.isom]
    have he : ((a.val + i.val : ℕ) : ℤ) - ((a.val + j.val : ℕ) : ℤ) =
        (i.val : ℤ) - (j.val : ℤ) := by push_cast; omega
    exact congrArg Int.natAbs he

theorem Side.slice_first (S : Side d) (a b : Fin (S.len + 1)) (h : a ≤ b) :
    (S.slice a b h).first = S.path a := by
  rfl

theorem Side.slice_last (S : Side d) (a b : Fin (S.len + 1)) (h : a ≤ b) :
    (S.slice a b h).last = S.path b := by
  unfold Side.last Side.slice
  apply congrArg S.path
  apply Fin.ext
  have ha : a.val ≤ b.val := h
  simp [Nat.add_sub_of_le ha]

def Side.initialSeg (S : Side d) (b : Fin (S.len + 1)) : Side d := S.slice 0 b (Fin.zero_le b)
def Side.terminalSeg (S : Side d) (a : Fin (S.len + 1)) : Side d := S.slice a (Fin.last _) (Fin.le_last a)

structure Ring (d : G → G → ℕ) where
  n : ℕ
  side : Fin n → Side d
  joins : ∀ (i : Fin n),
    (side i).last = (side ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩).first

def Ring.periodic (P : Ring d) (hp : 0 < P.n) (j : ℕ) : Side d :=
  P.side ⟨j % P.n, Nat.mod_lt _ hp⟩

theorem Ring.periodic_joins (P : Ring d) (hp : 0 < P.n) (j : ℕ) :
    (P.periodic hp j).last = (P.periodic hp (j+1)).first := by
  have h := P.joins ⟨j % P.n, Nat.mod_lt _ hp⟩
  simpa [periodic, Nat.mod_add_mod] using h

def arcSide (f : ℕ → Side d) (s t : ℕ) (u : Fin ((f s).len + 1))
    (v : Fin ((f t).len + 1)) (chord : Side d) (k : ℕ) : Side d :=
  if k = 0 then (f s).terminalSeg u
  else if k < t - s then f (s + k)
  else if k = t - s then (f t).initialSeg v
  else chord

theorem arc_joins (f : ℕ → Side d) (hf : ∀ j, (f j).last = (f (j+1)).first)
    {s t : ℕ} (hst : s < t) (u : Fin ((f s).len + 1))
    (v : Fin ((f t).len + 1)) (chord : Side d)
    (hfirst : chord.first = (f t).path v) (hlast : chord.last = (f s).path u)
    (k : Fin (t - s + 2)) :
    (arcSide f s t u v chord k.val).last =
      (arcSide f s t u v chord ((k.val+1) % (t-s+2))).first := by
  have hk := k.isLt
  by_cases hend : k.val = t - s + 1
  · have hmod : (k.val + 1) % (t - s + 2) = 0 := by
      rw [show k.val + 1 = t - s + 2 by omega, Nat.mod_self]
    rw [hmod]
    have hs : (f s).path u = ((f s).terminalSeg u).first :=
      ((f s).slice_first _ _ _).symm
    simpa [arcSide, hend, show t - s + 1 ≠ 0 by omega,
      show ¬ t - s + 1 < t - s by omega, show t - s + 1 ≠ t - s by omega] using hlast.trans hs
  · rw [Nat.mod_eq_of_lt (show k.val + 1 < t - s + 2 by omega)]
    by_cases h0 : k.val = 0
    · rw [h0]
      by_cases hOne : t - s = 1
      · have he : t = s + 1 := by omega
        have hl : ((f s).terminalSeg u).last = (f s).last := (f s).slice_last _ _ _
        have hr : ((f t).initialSeg v).first = (f t).first := (f t).slice_first _ _ _
        have hm : (f s).last = (f t).first := by simpa only [he] using hf s
        simpa [arcSide, hOne] using hl.trans (hm.trans hr.symm)
      · have hl : ((f s).terminalSeg u).last = (f s).last := (f s).slice_last _ _ _
        simpa [arcSide, show 1 < t - s by omega] using hl.trans (hf s)
    · by_cases hfin : k.val = t - s
      · have hl : ((f t).initialSeg v).last = (f t).path v := (f t).slice_last _ _ _
        simpa [arcSide, hfin, show t - s ≠ 0 by omega,
          show t - s + 1 ≠ 0 by omega, show ¬ t - s + 1 < t - s by omega,
          show t - s + 1 ≠ t - s by omega] using hl.trans hfirst.symm
      · by_cases hprev : k.val + 1 = t - s
        · have hl : s + k.val + 1 = t := by omega
          have hr : ((f t).initialSeg v).first = (f t).first := (f t).slice_first _ _ _
          simpa [arcSide, h0, hprev, show k.val < t - s by omega,
            show t - s ≠ 0 by omega, hl] using
            (hf (s + k.val)).trans (by simpa only [hl] using hr.symm)
        · simpa [arcSide, h0, show k.val + 1 ≠ 0 by omega,
            show k.val < t - s by omega, show k.val + 1 < t - s by omega,
            Nat.add_assoc] using hf (s + k.val)

def arc (f : ℕ → Side d) (hf : ∀ j, (f j).last = (f (j+1)).first)
    {s t : ℕ} (hst : s < t) (u : Fin ((f s).len + 1))
    (v : Fin ((f t).len + 1)) (chord : Side d)
    (hfirst : chord.first = (f t).path v) (hlast : chord.last = (f s).path u) : Ring d where
  n := t - s + 2
  side k := arcSide f s t u v chord k.val
  joins := arc_joins f hf hst u v chord hfirst hlast


def Side.mass (S : Side d) (c : Fin 3) : ℕ := if S.color = c then S.len else 0

def Ring.mass (P : Ring d) (c : Fin 3) : ℕ := ∑ k, (P.side k).mass c

theorem Side.mass_split (S : Side d) (k : Fin (S.len + 1)) (c : Fin 3) :
    (S.initialSeg k).mass c + (S.terminalSeg k).mass c = S.mass c := by
  have hk := k.isLt
  by_cases hc : S.color = c <;> simp [Side.mass, Side.initialSeg, Side.terminalSeg, Side.slice, hc]
  omega

theorem Ring.mass_periodic (P : Ring d) (hp : 0 < P.n) (c : Fin 3) :
    P.mass c = ∑ k ∈ Finset.range P.n, (P.periodic hp k).mass c := by
  unfold mass
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (P.periodic hp k).mass c)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [periodic]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt k.isLt).symm

theorem arc_mass (f : ℕ → Side d) (hf : ∀ j, (f j).last = (f (j+1)).first)
    {s t : ℕ} (hst : s < t) (u : Fin ((f s).len + 1))
    (v : Fin ((f t).len + 1)) (chord : Side d)
    (hfirst : chord.first = (f t).path v) (hlast : chord.last = (f s).path u) (c : Fin 3) :
    (arc f hf hst u v chord hfirst hlast).mass c + ((f s).initialSeg u).mass c =
      (∑ k ∈ Finset.range (t - s), (f (s + k)).mass c) +
        ((f t).initialSeg v).mass c + chord.mass c := by
  let g (k : ℕ) := (arcSide f s t u v chord k).mass c
  have h₁ :
      (arc f hf hst u v chord hfirst hlast).mass c = ∑ k ∈ Finset.range (t-s+2), g k := by
    exact Fin.sum_univ_eq_sum_range g _
  rw [h₁, show t - s + 2 = (t - s + 1) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hg₁ : g (t - s + 1) = chord.mass c := by
    simp [g, arcSide, show ¬ t - s + 1 < t - s by omega]
  have hg₂ : g (t - s) = ((f t).initialSeg v).mass c := by
    simp [g, arcSide, show t - s ≠ 0 by omega]
  rw [hg₁, hg₂]
  have hsum : ∑ k ∈ Finset.range (t - s), (g k + if k = 0 then ((f s).initialSeg u).mass c else 0) =
      ∑ k ∈ Finset.range (t - s), (f (s + k)).mass c := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases h0 : k = 0
    · simpa [h0, g, arcSide, add_comm] using (f s).mass_split u c
    · simp [h0, g, arcSide, hk']
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))] at hsum
  omega

theorem Ring.periodic_add (P : Ring d) (hp : 0 < P.n) (j : ℕ) :
    P.periodic hp (j + P.n) = P.periodic hp j := by
  simp [periodic, Nat.add_mod_right]

theorem periodic_sum_shift {n : ℕ} (f : ℕ → ℕ) (hper : ∀ k, f (k+n) = f k) (i : ℕ) :
    ∑ k ∈ Finset.range n, f (i+k) = ∑ k ∈ Finset.range n, f k := by
  have hshift : ∑ k ∈ Finset.range i, f (n+k) = ∑ k ∈ Finset.range i, f k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm n, hper]
  have h₁ := Finset.sum_range_add f i n
  have h₂ := Finset.sum_range_add f n i
  rw [Nat.add_comm n i, hshift] at h₂
  omega


structure SliceOf (S T : Side d) where
  color_eq : S.color = T.color
  offset : ℕ
  fits : offset + T.len ≤ S.len
  path_eq : ∀ k : Fin (T.len + 1),
    T.path k = S.path ⟨offset + k.val, by have := k.isLt; omega⟩

def SliceOf.id (S : Side d) : SliceOf S S where
  color_eq := rfl
  offset := 0
  fits := Nat.zero_add _ |>.le
  path_eq _k := congrArg S.path (Fin.ext (Nat.zero_add _).symm)

def SliceOf.comp {S T U : Side d} (h₁ : SliceOf S T) (h₂ : SliceOf T U) : SliceOf S U where
  color_eq := h₁.color_eq.trans h₂.color_eq
  offset := h₁.offset + h₂.offset
  fits := by
    have := h₁.fits
    have := h₂.fits
    omega
  path_eq k := by
    rw [h₂.path_eq k, h₁.path_eq]
    exact congrArg S.path (Fin.ext (by simp [Nat.add_assoc]))

theorem Side.slice_of (S : Side d) (a b : Fin (S.len + 1)) (h : a ≤ b) :
    Nonempty (SliceOf S (S.slice a b h)) :=
  ⟨⟨rfl, a.val, by
      change a.val + (b.val - a.val) ≤ S.len
      have ha : a.val ≤ b.val := h
      have hb := b.isLt
      omega, fun _ => rfl⟩⟩

def Ring.fits (P Q : Ring d) : Prop :=
  ∃ origin : Fin Q.n → Fin P.n,
    (∀ i, (Q.side i).color ≠ 2 → Nonempty (SliceOf (P.side (origin i)) (Q.side i))) ∧
    Set.InjOn origin {i | (Q.side i).color ≠ 2}

theorem Ring.fits_refl (P : Ring d) : P.fits P :=
  ⟨id, fun i _ => ⟨SliceOf.id (P.side i)⟩, fun _ _ _ _ h => h⟩

theorem Ring.fits_trans {P Q R : Ring d} (h₁ : P.fits Q) (h₂ : Q.fits R) : P.fits R := by
  obtain ⟨f, hf, fi⟩ := h₁
  obtain ⟨g, hg, gi⟩ := h₂
  have keep (i : Fin R.n) (hi : (R.side i).color ≠ 2) : (Q.side (g i)).color ≠ 2 := by
    obtain ⟨h⟩ := hg i hi
    exact fun he => hi (h.color_eq.symm.trans he)
  refine ⟨f ∘ g, ?_, ?_⟩
  · intro i hi
    obtain ⟨h₁⟩ := hf (g i) (keep i hi)
    obtain ⟨h₂⟩ := hg i hi
    exact ⟨h₁.comp h₂⟩
  · intro i hi j hj h
    exact gi hi hj (fi (keep i hi) (keep j hj) h)

theorem arc_fits (P : Ring d) (hp : 0 < P.n) {s t : ℕ} (hst : s < t)
    (hwidth : t - s < P.n) (u : Fin ((P.periodic hp s).len + 1))
    (v : Fin ((P.periodic hp t).len + 1)) (chord : Side d) (hc : chord.color = 2)
    (hfirst : chord.first = (P.periodic hp t).path v)
    (hlast : chord.last = (P.periodic hp s).path u) :
    P.fits (arc (P.periodic hp) (P.periodic_joins hp) hst u v chord hfirst hlast) := by
  let Q := arc (P.periodic hp) (P.periodic_joins hp) hst u v chord hfirst hlast
  let f (k : Fin Q.n) : Fin P.n := ⟨(s + k.val) % P.n, Nat.mod_lt _ hp⟩
  have bound (k : Fin Q.n) (hk : (Q.side k).color ≠ 2) : k.val ≤ t - s := by
    by_contra! hh
    have he : Q.side k = chord := by
      change arcSide _ s t u v chord k.val = chord
      simp [arcSide, show k.val ≠ 0 by omega, show ¬ k.val < t - s by omega,
        show k.val ≠ t - s by omega]
    exact hk (by rw [he, hc])
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hb := bound i hi
    change Nonempty (SliceOf (P.periodic hp (s+i.val)) (arcSide _ s t u v chord i.val))
    by_cases h0 : i.val = 0
    · simpa [arcSide, h0, Side.terminalSeg] using
        (P.periodic hp s).slice_of u (Fin.last _) (Fin.le_last _)
    · by_cases hmid : i.val < t - s
      · simp only [arcSide, if_neg h0, if_pos hmid]
        exact ⟨SliceOf.id _⟩
      · have he : i.val = t - s := by omega
        have he' : s + i.val = t := by omega
        simpa [arcSide, h0, if_neg hmid, he', he, show t - s ≠ 0 by omega, Side.initialSeg, Nat.add_sub_of_le hst.le] using
          (P.periodic hp t).slice_of 0 v (Fin.zero_le v)
  · intro i hi j hj he
    apply Fin.ext
    have hi' := bound i hi
    have hj' := bound j hj
    have hmod : s + i.val ≡ s + j.val [MOD P.n] := congrArg Fin.val he
    exact (hmod.add_left_cancel' s).eq_of_lt_of_lt (by omega) (by omega)

theorem Side.len_eq (S : Side d) : d S.first S.last = S.len := by
  rw [Side.first, Side.last, S.isom]
  simp

def Side.fromGeod (x y : G) (c : Fin 3) {q : Fin (d x y + 1) → G}
    (h : MarkedPolygonChords.Geod d x y q) : Side d := ⟨d x y, c, q, h.2.2⟩

theorem Side.transport {S T : Side d} (e : S = T) (k : Fin (S.len + 1)) :
    T.path (Fin.cast (congrArg (fun U : Side d => U.len + 1) e) k) = S.path k := by
  subst T
  rfl

theorem cut (P : Ring d) (hp : 0 < P.n) {i j : ℕ} (hij : i < j) (hj : j < P.n)
    (u : Fin ((P.periodic hp i).len + 1)) (v : Fin ((P.periodic hp j).len + 1))
    (hsym : ∀ a b, d a b = d b a)
    (hex : ∀ a b, ∃ q, MarkedPolygonChords.Geod d a b q) :
    ∃ L R : Ring d, P.fits L ∧ P.fits R ∧ L.n = j - i + 2 ∧ R.n = P.n - (j - i) + 2 ∧
      ∀ c, L.mass c + R.mass c =
        P.mass c + if c = 2 then 2 * d ((P.periodic hp i).path u) ((P.periodic hp j).path v) else 0 := by
  let f := P.periodic hp
  have hjoin := P.periodic_joins hp
  let x := (f i).path u
  let y := (f j).path v
  obtain ⟨yx, hyx⟩ := hex y x
  obtain ⟨xy, hxy⟩ := hex x y
  let c₁ := Side.fromGeod y x 2 hyx
  let c₂ := Side.fromGeod x y 2 hxy
  have he : f i = f (i + P.n) := (P.periodic_add hp i).symm
  let u' : Fin ((f (i + P.n)).len + 1) :=
    Fin.cast (congrArg (fun U : Side d => U.len + 1) he) u
  have hu' : (f (i + P.n)).path u' = x := Side.transport he u
  let L := arc f hjoin hij u v c₁ hyx.1 hyx.2.1
  have hj' : j < i + P.n := by omega
  have hc₂ : c₂.first = (f (i + P.n)).path u' := hxy.1.trans hu'.symm
  let R := arc f hjoin hj' v u' c₂ hc₂ hxy.2.1
  refine ⟨L, R, arc_fits P hp hij (by omega) _ _ _ rfl _ _,
    arc_fits P hp hj' (by omega) _ _ _ rfl _ _, rfl, ?_, ?_⟩
  · change i + P.n - j + 2 = P.n - (j - i) + 2
    omega
  · intro c
    have hL := arc_mass f hjoin hij u v c₁ hyx.1 hyx.2.1 c
    have hR := arc_mass f hjoin hj' v u' c₂ hc₂ hxy.2.1 c
    have hpre : ((f (i + P.n)).initialSeg u').mass c = ((f i).initialSeg u).mass c := by
      have he' {S T : Side d} (h : S = T) (k : Fin (S.len + 1)) :
          (T.initialSeg (Fin.cast (congrArg (fun U : Side d => U.len + 1) h) k)).mass c =
            (S.initialSeg k).mass c := by subst T; rfl
      exact he' he u
    rw [hpre] at hR
    have hshift := periodic_sum_shift (fun k => (f k).mass c)
      (fun k => congrArg (fun S => S.mass c) (P.periodic_add hp k)) i
    have hsum := Finset.sum_range_add (fun k => (f (i + k)).mass c) (j-i) (i+P.n-j)
    rw [show j - i + (i + P.n - j) = P.n by omega] at hsum
    simp only [← Nat.add_assoc, Nat.add_sub_of_le hij.le] at hsum
    rw [hshift, ← P.mass_periodic hp c] at hsum
    change L.mass c + _ = _ at hL
    change R.mass c + _ = _ at hR
    have hchord : c₁.mass c + c₂.mass c =
        if c = 2 then 2 * d x y else 0 := by
      by_cases hcol : c = 2
      · subst c
        simp [c₁, c₂, Side.mass, Side.fromGeod, hsym y x, two_mul]
      · have hcol' : (2 : Fin 3) ≠ c := Ne.symm hcol
        simp [c₁, c₂, Side.mass, Side.fromGeod, hcol, hcol']
    change L.mass c + R.mass c = P.mass c + if c = 2 then 2 * d x y else 0
    omega


theorem split_ring (δ : ℕ) (ht : MarkedPolygonChords.ThinAt d δ)
    (hzero : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hex : ∀ x y, ∃ q, MarkedPolygonChords.Geod d x y q)
    (P : Ring d) (hn : 20 ≤ P.n) :
    ∃ L R size,
      P.fits L ∧ P.fits R ∧ 5 ≤ L.n ∧ 5 ≤ R.n ∧ L.n + R.n ≤ P.n + 4 ∧
      P.n ≤ 4 * L.n ∧ P.n ≤ 4 * R.n ∧
      L.mass 0 + R.mass 0 = P.mass 0 ∧ L.mass 2 + R.mass 2 ≤ P.mass 2 + 2 * size ∧
      size ≤ (2 * δ + 1) * (2 * P.n.log2 + 5) := by
  have hp : 0 < P.n := by omega
  let f := P.periodic hp
  let v (j : ℕ) := (f j).first
  have hlen (j : ℕ) : d (v j) (v (j+1)) = (f j).len := by
    change d (f j).first (f (j+1)).first = (f j).len
    rw [← P.periodic_joins hp j]
    exact (f j).len_eq
  let w (j : ℕ) (k : Fin (d (v j) (v (j+1)) + 1)) :=
    (f j).path (Fin.cast (congrArg (· + 1) (hlen j)) k)
  have hw (j : ℕ) : MarkedPolygonChords.Geod d (v j) (v (j+1)) (w j) := by
    refine ⟨rfl, ?_, ?_⟩
    · have he : Fin.cast (congrArg (· + 1) (hlen j)) (Fin.last _) = Fin.last _ :=
        Fin.ext (hlen j)
      change (f j).path (Fin.cast _ (Fin.last _)) = (f (j+1)).first
      rw [he]
      exact P.periodic_joins hp j
    · intro i k
      change d ((f j).path (Fin.cast _ i)) ((f j).path (Fin.cast _ k)) = _
      rw [(f j).isom]
      rfl
  have hv : v P.n = v 0 := by
    change (P.periodic hp P.n).first = (P.periodic hp 0).first
    simpa only [Nat.zero_add] using congrArg Side.first (P.periodic_add hp 0)
  obtain ⟨i, j, u, z, hij, hj, hl, hr, hl', hr', hd⟩ :=
    MarkedPolygonChords.balanced_chord d δ ht hzero hsym htri hex v w hw P.n hn hv
  obtain ⟨L, R, hL, hR, hlenL, hlenR, hmass⟩ :=
    cut P hp hij hj (Fin.cast (congrArg (· + 1) (hlen i)) u)
      (Fin.cast (congrArg (· + 1) (hlen j)) z) hsym hex
  refine ⟨L, R, d (w i u) (w j z), hL, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · simpa using hmass 0
  · exact (by simpa using hmass 2 : L.mass 2 + R.mass 2 = P.mass 2 + 2 * d (w i u) (w j z)).le

end MarkedPolygonCut

/- Bounds for the recursive balanced subdivision of a geodesic polygon. -/


namespace MarkedPolygonBudget

private theorem log2_quarter {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : n ≤ 4 * k) :
    n.log2 ≤ k.log2 + 2 := by
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt hn.ne').2
  have hk' := (Nat.log2_lt hk.ne').1 (Nat.lt_succ_self k.log2)
  calc
    n ≤ 4 * k := h
    _ < 4 * 2 ^ (k.log2 + 1) := Nat.mul_lt_mul_of_pos_left hk' (by decide)
    _ = 2 ^ (k.log2 + 2 + 1) := by ring

private def credit (n : ℕ) : ℕ := 64 * (n - 4) - 4 * (n.log2 + 8)

private theorem credit_pos (n : ℕ) (hn : 5 ≤ n) :
    4 * (n.log2 + 8) ≤ 64 * (n - 4) := by
  have := Nat.log2_le_self n
  omega

theorem cut_budget {n p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (hpn : n ≤ 4 * p) (hqn : n ≤ 4 * q) (hs : p + q ≤ n + 4) :
    credit p + credit q + 2 * (2 * n.log2 + 5) ≤ credit n := by
  have hn : 5 ≤ n := by omega
  have hlp := log2_quarter (show 0 < n by omega) (show 0 < p by omega) hpn
  have hlq := log2_quarter (show 0 < n by omega) (show 0 < q by omega) hqn
  have hgiven := credit_pos n hn
  have hleft := credit_pos p hp
  have hright := credit_pos q hq
  dsimp [credit]
  omega

theorem cut_budget_scaled {n p q c L : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (hpn : n ≤ 4 * p) (hqn : n ≤ 4 * q) (hs : p + q ≤ n + 4)
    (hL : L ≤ c * (2 * n.log2 + 5)) :
    c * credit p + c * credit q + 2 * L ≤ c * credit n := by
  have h := Nat.mul_le_mul_left c (cut_budget hp hq hpn hqn hs)
  simp only [Nat.mul_add] at h
  have hh := Nat.mul_le_mul_left 2 hL
  rw [← Nat.mul_assoc, Nat.mul_comm 2 c, Nat.mul_assoc] at hh
  rw [show c * (2 * (2 * n.log2 + 5)) = c * (2 * (2 * n.log2)) + 10 * c by ring] at hh
  omega


/-- Recursive accounting for balanced cuts that preserve the two marked totals. -/
theorem decompose {P : Type} (sides marked bad : P → ℕ) (Fits : P → P → Prop)
    (refl : ∀ p, Fits p p) (trans : ∀ {p q r}, Fits p q → Fits q r → Fits p r)
    (small : ∀ p, sides p < 2 → marked p = 0)
    (c : ℕ)
    (split : ∀ p, 20 ≤ sides p → ∃ x y L,
      Fits p x ∧ Fits p y ∧ 5 ≤ sides x ∧ 5 ≤ sides y ∧
      sides x + sides y ≤ sides p + 4 ∧
      sides p ≤ 4 * sides x ∧ sides p ≤ 4 * sides y ∧
      marked x + marked y = marked p ∧ bad x + bad y ≤ bad p + 2 * L ∧
      L ≤ c * (2 * (sides p).log2 + 5)) :
    ∀ p, ∃ pieces : List P,
      (∀ q ∈ pieces, Fits p q ∧ 2 ≤ sides q ∧ sides q ≤ 19) ∧
      (pieces.map sides).sum ≤ 5 * sides p ∧ (pieces.map marked).sum = marked p ∧
      (pieces.map bad).sum ≤ bad p + 64 * c * sides p := by
  have aux : ∀ n (p : P), sides p = n → 5 ≤ n → ∃ pieces : List P,
      (∀ q ∈ pieces, Fits p q ∧ 2 ≤ sides q ∧ sides q ≤ 19) ∧
      (pieces.map sides).sum ≤ 5 * (n - 4) ∧ (pieces.map marked).sum = marked p ∧
      (pieces.map bad).sum ≤ bad p + c * credit n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp hn
      by_cases hbase : n ≤ 19
      · refine ⟨[p], ?_, ?_, by simp, ?_⟩
        · intro q hq
          have hq' : q = p := by simpa using hq
          subst q
          exact ⟨refl p, by omega, by omega⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        · simp
      · obtain ⟨x, y, L, hx, hy, hnx, hny, hsum, hpqx, hpqy, hmarked, hbad, hL⟩ :=
          split p (by omega)
        obtain ⟨xs, hxs, hxsides, hxmarked, hxbad⟩ :=
          ih (sides x) (by omega) x rfl hnx
        obtain ⟨ys, hys, hysides, hymarked, hybad⟩ :=
          ih (sides y) (by omega) y rfl hny
        refine ⟨xs ++ ys, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨hpq, hs, hs'⟩ := hxs q hq
            exact ⟨trans hx hpq, hs, hs'⟩
          · obtain ⟨hpq, hs, hs'⟩ := hys q hq
            exact ⟨trans hy hpq, hs, hs'⟩
        · rw [List.map_append, List.sum_append]
          omega
        · rw [List.map_append, List.sum_append, hxmarked, hymarked, hmarked]
        · rw [List.map_append, List.sum_append]
          have hscaled := cut_budget_scaled hnx hny hpqx hpqy hsum hL
          rw [hp] at hscaled
          omega
  intro p
  by_cases h : 5 ≤ sides p
  · obtain ⟨ps, hf, hs, hm, hb⟩ := aux (sides p) p rfl h
    refine ⟨ps, hf, hs.trans (by omega), hm, hb.trans ?_⟩
    apply Nat.add_le_add_left
    rw [Nat.mul_comm 64 c, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold credit
    omega
  · by_cases h₂ : 2 ≤ sides p
    · refine ⟨[p], ?_, ?_, by simp, by simp⟩
      · intro q hq
        have hq' : q = p := by simpa using hq
        subst q
        exact ⟨refl p, h₂, by omega⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
    · exact ⟨[], by simp, by simp, by simpa using (small p (by omega)).symm, by simp⟩

end MarkedPolygonBudget

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1

open MarkedPolygonCut
open scoped BigOperators

variable {G : Type} {d : G → G → ℕ}

private theorem ring_len (P : MarkedPolygonCut.Ring d) (i : Fin P.n) :
    d (P.side i).first (P.side (nextVertex i)).first = (P.side i).len := by
  have h : (P.side i).last = (P.side (nextVertex i)).first := P.joins i
  rw [← h]
  exact (P.side i).len_eq

private def poly (P : MarkedPolygonCut.Ring d) : Polygon d :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join.Polygon.mk P.n (fun i => (P.side i).first) (fun i => (P.side i).color)
    (fun i k => (P.side i).path (Fin.cast (congrArg (· + 1) (ring_len P i)) k)) (by
      intro i
      refine ⟨rfl, ?_, ?_⟩
      · have he : Fin.cast (congrArg (· + 1) (ring_len P i)) (Fin.last _) = Fin.last _ :=
          Fin.ext (ring_len P i)
        exact (congrArg (P.side i).path he).trans (P.joins i)
      · intro k l
        exact (P.side i).isom _ _)

private theorem poly_mass (P : MarkedPolygonCut.Ring d) (c : Fin 3) :
    Polygon.total (poly P) c = P.mass c := by
  change (∑ i ∈ Finset.univ.filter (fun i => (P.side i).color = c),
    d (P.side i).first (P.side (nextVertex i)).first) = P.mass c
  rw [Finset.sum_filter, MarkedPolygonCut.Ring.mass]
  simp only [ring_len, Side.mass]

private theorem degenerate (P : MarkedPolygonCut.Ring d) (hz : ∀ x, d x x = 0) (h : P.n < 2) :
    P.mass 0 = 0 := by
  unfold MarkedPolygonCut.Ring.mass
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  have hn : P.n = 1 := by omega
  have he : nextVertex i = i := by
    apply Fin.ext
    have hnext := (nextVertex i).isLt
    omega
  have hl := ring_len P i
  rw [he, hz] at hl
  simp [Side.mass, ← hl]

private theorem partition {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) (ht : Thin X) :
    ∃ K : ℕ, ∀ (P : Polygon (relDist X)), ∃ (n : ℕ) (piece : Fin n → Piece P),
      (∑ k, Polygon.n (Piece.poly (piece k))) ≤ 5 * Polygon.n P ∧
      (∑ k, Polygon.total (Piece.poly (piece k)) 0) = Polygon.total P 0 ∧
      (∑ k, Polygon.total (Piece.poly (piece k)) 2) ≤ Polygon.total P 2 + K * Polygon.n P := by
  classical
  obtain ⟨δ, hδ⟩ := ht
  let d := relDist X
  have hzero := relDist_self X
  have hsym := relDist_symm X hs
  have htri := relDist_triangle X hs
  have hex (x y : G) : ∃ q, MarkedPolygonChords.Geod d x y q := by
    obtain ⟨w, hw, he⟩ := relDist_exists_word X hs x y
    have hq := geod_of_word X hs w hw he
    exact ⟨_, hq.1, hq.2.1, hq.2.2⟩
  refine ⟨64 * (2 * δ + 1), ?_⟩
  intro P
  cases P
  rename_i m verts color path hgeod
  let P : Polygon d := OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join.Polygon.mk m verts color path hgeod
  let raw : MarkedPolygonCut.Ring d :=
    ⟨m, fun i => ⟨d (verts i) (verts (nextVertex i)), color i, path i, (hgeod i).2.2⟩,
      fun i => (hgeod i).2.1.trans ((hgeod (nextVertex i)).1.symm)⟩
  have raw_mass (c : Fin 3) : raw.mass c = Polygon.total P c := by
    change (∑ i : Fin m, if color i = c then d (verts i) (verts (nextVertex i)) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => color i = c), d (verts i) (verts (nextVertex i))
    rw [Finset.sum_filter]
  obtain ⟨ps, hps, hn, hm, hb⟩ := MarkedPolygonBudget.decompose
    MarkedPolygonCut.Ring.n (fun p : MarkedPolygonCut.Ring d => p.mass 0) (fun p => p.mass 2)
    MarkedPolygonCut.Ring.fits MarkedPolygonCut.Ring.fits_refl MarkedPolygonCut.Ring.fits_trans
    (fun p => degenerate p hzero) (2 * δ + 1)
    (split_ring δ hδ hzero hsym htri hex) raw
  let make (k : Fin ps.length) : Piece P := by
    let Q := ps.get k
    have hk := hps Q (List.get_mem ps k)
    let origin := Classical.choose hk.1
    have he := Classical.choose_spec hk.1
    refine Piece.mk (poly Q) hk.2.1 hk.2.2 ?_ ?_
    · intro i hi
      let S := Classical.choice (he.1 i hi)
      refine SideEmbedding.mk (origin i) S.color_eq S.offset ?_ ?_
      · change S.offset + d (Q.side i).first (Q.side (nextVertex i)).first ≤
          d (verts (origin i)) (verts (nextVertex (origin i)))
        rw [ring_len Q i]
        exact S.fits
      · intro l
        exact S.path_eq (Fin.cast (congrArg (· + 1) (ring_len Q i)) l)
    · intro i j hi hj hij
      exact he.2 hi hj hij
  have sum_parts (f : MarkedPolygonCut.Ring d → ℕ) :
      (∑ k : Fin ps.length, f (ps.get k)) = (ps.map f).sum := by
    simpa only [List.sum_ofFn, List.get_eq_getElem] using
      congrArg List.sum (List.ofFn_getElem_eq_map ps f)
  refine ⟨ps.length, make, ?_, ?_, ?_⟩
  · change (∑ k : Fin ps.length, (ps.get k).n) ≤ 5 * m
    rw [sum_parts]
    exact hn
  · change (∑ k : Fin ps.length, Polygon.total (poly (ps.get k)) 0) = Polygon.total P 0
    simp only [poly_mass]
    rw [sum_parts (fun q => q.mass 0), hm, raw_mass]
  · change (∑ k : Fin ps.length, Polygon.total (poly (ps.get k)) 2) ≤
      Polygon.total P 2 + 64 * (2 * δ + 1) * m
    simp only [poly_mass]
    rw [sum_parts (fun q => q.mass 2), ← raw_mass]
    exact hb

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1 in
private theorem partition_proof :
    OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join.H1 := by
  intro A G inst X hs ht
  exact partition X hs ht

open private evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private nextVertex from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
  (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (relDist_self relDist_symm relDist_triangle geod_of_word)


namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2

variable {A G : Type} [Group G] (X : A → G)

private theorem geod_exists (hs : Function.Surjective (evalG X)) (x y : G) :
    ∃ q, Geod (relDist X) x y q := by
  obtain ⟨w, hw, he⟩ := relDist_exists_word X hs x y
  exact ⟨_, geod_of_word X hs w hw he⟩

private noncomputable def revIndex (hs : Function.Surjective (evalG X)) (x y : G)
    (k : Fin (relDist X y x + 1)) : Fin (relDist X x y + 1) :=
  ⟨relDist X y x - k.val, by
    have he := relDist_symm X hs y x
    omega⟩

private theorem rev_geod (hs : Function.Surjective (evalG X)) {x y : G}
    {q : Fin (relDist X x y + 1) → G} (hq : Geod (relDist X) x y q) :
    Geod (relDist X) y x (fun k => q (revIndex X hs x y k)) := by
  have he := relDist_symm X hs y x
  refine ⟨?_, ?_, ?_⟩
  · have h : revIndex X hs x y 0 = Fin.last _ := Fin.ext (by simp [revIndex, he])
    exact (congrArg q h).trans hq.2.1
  · have h : revIndex X hs x y (Fin.last _) = 0 := Fin.ext (by simp [revIndex])
    exact (congrArg q h).trans hq.1
  · intro i j
    rw [hq.2.2]
    have hi := i.isLt
    have hj := j.isLt
    simp only [revIndex]
    omega

private theorem chord_close (hs : Function.Surjective (evalG X)) (δ : ℕ)
    (thin : ∀ (x y z : G) (xy : Fin (relDist X x y + 1) → G)
      (xz : Fin (relDist X x z + 1) → G) (yz : Fin (relDist X y z + 1) → G),
      Geod (relDist X) x y xy → Geod (relDist X) x z xz → Geod (relDist X) y z yz →
      ∀ i, (∃ j, relDist X (xy i) (xz j) ≤ δ) ∨ (∃ j, relDist X (xy i) (yz j) ≤ δ))
    (v : ℕ → G) (w : (j : ℕ) → Fin (relDist X (v j) (v (j + 1)) + 1) → G)
    (hw : ∀ j, Geod (relDist X) (v j) (v (j + 1)) (w j)) (n : ℕ)
    (q : Fin (relDist X (v 0) (v n) + 1) → G)
    (hq : Geod (relDist X) (v 0) (v n) q) (k : Fin (relDist X (v 0) (v n) + 1)) :
    (∃ j < n, ∃ l, relDist X (q k) (w j l) ≤ n * δ) ∨
    relDist X (q k) (v 0) ≤ n * δ := by
  induction n with
  | zero =>
    right
    have he : k = 0 := Fin.ext (by have hk := k.isLt; have hd := relDist_self X (v 0); omega)
    rw [he, hq.1, relDist_self, Nat.zero_mul]
  | succ n ih =>
    obtain ⟨p, hp⟩ := geod_exists X hs (v 0) (v n)
    have hr := rev_geod X hs (hw n)
    have hn : δ ≤ (n + 1) * δ := by rw [Nat.add_mul, Nat.one_mul]; omega
    rcases thin (v 0) (v (n + 1)) (v n) q p _ hq hp hr k with ⟨l, hl⟩ | ⟨l, hl⟩
    · rcases ih p hp l with ⟨j, hj, t, ht⟩ | ht
      · left
        refine ⟨j, by omega, t, ?_⟩
        have := relDist_triangle X hs (q k) (p l) (w j t)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · right
        have := relDist_triangle X hs (q k) (p l) (v 0)
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · exact Or.inl ⟨n, Nat.lt_succ_self _, revIndex X hs (v n) (v (n + 1)) l, hl.trans hn⟩

private theorem transport_geod {x y x' y' : G} (hx : x = x') (hy : y = y')
    {q : Fin (relDist X x' y' + 1) → G} (hq : Geod (relDist X) x' y' q) :
    Geod (relDist X) x y
      (fun k => q (Fin.cast (by rw [hx, hy]) k)) := by
  subst x'
  subst y'
  exact hq

private theorem polygon_cover (hs : Function.Surjective (evalG X)) (δ : ℕ)
    (thin : ∀ (x y z : G) (xy : Fin (relDist X x y + 1) → G)
      (xz : Fin (relDist X x z + 1) → G) (yz : Fin (relDist X y z + 1) → G),
      Geod (relDist X) x y xy → Geod (relDist X) x z xz → Geod (relDist X) y z yz →
      ∀ i, (∃ j, relDist X (xy i) (xz j) ≤ δ) ∨ (∃ j, relDist X (xy i) (yz j) ≤ δ))
    (m : ℕ) (verts : Fin m → G)
    (path : (i : Fin m) → Fin (relDist X (verts i) (verts (nextVertex i)) + 1) → G)
    (geod : ∀ i, Geod (relDist X) (verts i) (verts (nextVertex i)) (path i))
    (hP : 2 ≤ m) (hP' : m ≤ 19)
    (i : Fin m) (k : Fin (relDist X (verts i) (verts (nextVertex i)) + 1)) :
    ∃ (j : Fin m) (l : Fin (relDist X (verts j) (verts (nextVertex j)) + 1)),
      i ≠ j ∧ relDist X (path i k) (path j l) ≤ 19 * δ := by
  let index (j : ℕ) : Fin m :=
    ⟨(i.val + 1 + j) % m, Nat.mod_lt _ (by omega)⟩
  have hstep (j : ℕ) : index (j + 1) = nextVertex (index j) := by
    apply Fin.ext
    change (i.val + 1 + (j + 1)) % m = ((i.val + 1 + j) % m + 1) % m
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  have hstart : index 0 = nextVertex i := rfl
  have hend : index (m - 1) = i := by
    apply Fin.ext
    have hi := i.isLt
    change (i.val + 1 + (m - 1)) % m = i.val
    rw [show i.val + 1 + (m - 1) = i.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  have hother (j : ℕ) (hj : j < m - 1) : i ≠ index j := by
    have hi := i.isLt
    intro he
    have he' := congrArg Fin.val he
    change i.val = (i.val + 1 + j) % m at he'
    by_cases h : i.val + 1 + j < m
    · rw [Nat.mod_eq_of_lt h] at he'
      omega
    · have hsum : i.val + 1 + j = (i.val + 1 + j - m) + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at he'
      omega
  let v (j : ℕ) := verts (index j)
  have hv (j : ℕ) : v (j + 1) = verts (nextVertex (index j)) := congrArg verts (hstep j)
  have hsize (j : ℕ) :
      relDist X (v j) (v (j + 1)) + 1 = relDist X (verts (index j)) (verts (nextVertex (index j))) + 1 := by
    change relDist X (v j) (v (j + 1)) + 1 =
      relDist X (v j) (verts (nextVertex (index j))) + 1
    rw [hv]
  let w (j : ℕ) (l : Fin (relDist X (v j) (v (j + 1)) + 1)) : G :=
    path (index j) (Fin.cast (hsize j) l)
  have hw (j : ℕ) : Geod (relDist X) (v j) (v (j + 1)) (w j) :=
    transport_geod X rfl (hv j) (geod (index j))
  have hx : v 0 = verts (nextVertex i) := congrArg verts hstart
  have hy : v (m - 1) = verts i := congrArg verts hend
  have hcast : relDist X (v 0) (v (m - 1)) + 1 =
      relDist X (verts (nextVertex i)) (verts i) + 1 := by rw [hx, hy]
  let q (l : Fin (relDist X (v 0) (v (m - 1)) + 1)) : G :=
    path i (revIndex X hs (verts i) (verts (nextVertex i)) (Fin.cast hcast l))
  have hq : Geod (relDist X) (v 0) (v (m - 1)) q :=
    transport_geod X hx hy (rev_geod X hs (geod i))
  let k' : Fin (relDist X (v 0) (v (m - 1)) + 1) :=
    Fin.cast hcast.symm (revIndex X hs (verts (nextVertex i)) (verts i) k)
  have hpoint : q k' = path i k := by
    change path i _ = path i k
    congr 1
    apply Fin.ext
    have he := relDist_symm X hs (verts (nextVertex i)) (verts i)
    have hk : k.val < relDist X (verts i) (verts (nextVertex i)) + 1 := k.isLt
    simp only [k', revIndex, Fin.val_cast]
    omega
  have hbound : (m - 1) * δ ≤ 19 * δ := Nat.mul_le_mul_right _ (by omega)
  rcases chord_close X hs δ thin v w hw (m - 1) q hq k' with ⟨j, hj, l, hl⟩ | hl
  · rw [hpoint] at hl
    exact ⟨index j, Fin.cast (hsize j) l, hother j hj, hl.trans hbound⟩
  · rw [hpoint] at hl
    change relDist X (path i k) (verts (index 0)) ≤ (m - 1) * δ at hl
    rw [← (geod (index 0)).1] at hl
    exact ⟨index 0, 0, hother 0 (by omega), hl.trans hbound⟩

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2 in
private theorem coverage_proof :
    OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join.H2 := by
  intro A G inst X hs ht
  obtain ⟨δ, hδ⟩ := ht
  refine ⟨19 * δ, ?_⟩
  intro P
  cases P
  rename_i m verts color path geod
  exact polygon_cover X hs δ hδ m verts path geod

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_Join.main partition_proof coverage_proof
