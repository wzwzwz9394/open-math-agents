import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4

open Set Function

namespace LinkGraph

variable {m : ℕ}

private def IsPath (R : Fin m → Fin m → Prop) (d : ℕ) (f : Fin d → Fin m) : Prop :=
  ∀ i : ℕ, ∀ hi : i + 1 < d, R (f ⟨i, by omega⟩) (f ⟨i+1, hi⟩)

private lemma index_left {R : Fin m → Fin m → Prop}
    {d : ℕ} {f : Fin d → Fin m} (hf : IsPath R d f)
    {i j : Fin d} (h : i.val + 1 = j.val) : R (f i) (f j) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i + 1 = j at h
  subst j
  exact hf i hj

private theorem end_extension {R : Fin m → Fin m → Prop} {d : ℕ}
    (f : Fin d ↪ Fin m) (hf : IsPath R d f) (hd : 0 < d) (v : Fin m)
    (hv : v ∉ range f) (hedge : R (f ⟨d - 1, by omega⟩) v) :
    ∃ g : Fin (d + 1) ↪ Fin m, IsPath R (d + 1) g := by
  refine ⟨Fin.Embedding.snoc f hv, ?_⟩
  intro i hi
  by_cases hj : i + 1 < d
  · have eq₁ : (⟨i, by omega⟩ : Fin (d + 1)) = Fin.castSucc ⟨i, by omega⟩ := rfl
    have eq₂ : (⟨i + 1, hi⟩ : Fin (d + 1)) = Fin.castSucc ⟨i + 1, hj⟩ := rfl
    rw [eq₁, eq₂, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]
    exact hf i hj
  · have eq₁ : (⟨i, by omega⟩ : Fin (d + 1)) = Fin.castSucc ⟨d - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have eq₂ : (⟨i + 1, hi⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp; omega)
    rwa [eq₁, eq₂, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]

private theorem reverse_path {R : Fin m → Fin m → Prop} {d : ℕ}
    (hR : ∀ ⦃a b⦄, R a b → R b a) (f : Fin d ↪ Fin m) (hf : IsPath R d f) :
    IsPath R d (f ∘ Fin.rev) := by
  intro i hi
  apply hR
  apply index_left hf
  simp only [Fin.val_rev]
  omega

private theorem analyze {R : Fin m → Fin m → Prop}
    (hsym : ∀ ⦃a b⦄, R a b → R b a) (hloop : ∀ a, ¬R a a)
    (hdeg : ∀ a b c d, R a b → R a c → R a d → b ≠ c → d = b ∨ d = c)
    (hcut : ∀ S : Set (Fin m), (∃ a b, R a b ∧ a ∈ S) → (∃ a b, R a b ∧ a ∉ S) →
      ∃ a b, R a b ∧ a ∈ S ∧ b ∉ S)
    (hedge : ∃ a b, R a b) :
    ∃ (d : ℕ) (_hd : 2 ≤ d) (f : Fin d ↪ Fin m),
      (∀ a, (∃ b, R a b) → a ∈ range f) ∧ IsPath R d f ∧
      (∀ i j : Fin d, R (f i) (f j) →
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val + 1 = d) ∨ (j.val = 0 ∧ i.val + 1 = d)) := by
  classical
  let P (d : ℕ) := ∃ f : Fin d ↪ Fin m, IsPath R d f
  have hPm (d : ℕ) (h : P d) : d ≤ m := by
    obtain ⟨f, _⟩ := h
    simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨a, b, hab⟩ := hedge
  have hab' : a ≠ b := fun he => (hloop a) (he ▸ hab)
  have hP2 : P 2 := by
    let f : Fin 2 → Fin m := ![a, b]
    have hf : Injective f := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f, hab'.symm]
    refine ⟨⟨f, hf⟩, fun i hi => ?_⟩
    have h : i = 0 := by omega
    subst i
    exact hab
  let d := Nat.findGreatest P m
  have hd : 2 ≤ d := Nat.le_findGreatest (hPm 2 hP2) hP2
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (hPm 2 hP2) hP2
  have hmax : ¬ P (d + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (hPm _ h) h
  have hEnds : ∀ (i : Fin d) (v : Fin m), R (f i) v → v ∈ range f := by
    intro i v hiv
    by_contra hv
    by_cases h₀ : i.val = 0
    · let g : Fin d ↪ Fin m := Fin.revPerm.toEmbedding.trans f
      have hg : IsPath R d g := reverse_path hsym f hf
      have heq : Fin.rev (⟨d - 1, by omega⟩ : Fin d) = i := Fin.ext (by
        rw [Fin.val_rev, Fin.val_mk, h₀]
        omega)
      apply hmax
      refine end_extension g hg (by omega) v ?_ ?_
      · rintro ⟨j, hj⟩
        exact hv ⟨Fin.rev j, hj⟩
      · change R (f (Fin.rev ⟨d - 1, by omega⟩)) v
        rwa [heq]
    · by_cases h₁ : i.val + 1 = d
      · have heq : (⟨d - 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
        apply hmax
        exact end_extension f hf (by omega) v hv (heq.symm ▸ hiv)
      · let j : Fin d := ⟨i.val - 1, by omega⟩
        let k : Fin d := ⟨i.val + 1, by omega⟩
        have e₁ : R (f i) (f j) := hsym (index_left hf (by dsimp [j]; omega))
        have e₂ : R (f i) (f k) := index_left hf rfl
        have ne : f j ≠ f k := f.injective.ne (fun h => by
          have h := congrArg Fin.val h
          dsimp [j, k] at h
          omega)
        rcases hdeg _ _ _ _ e₁ e₂ hiv ne with h | h
        · exact hv ⟨j, h.symm⟩
        · exact hv ⟨k, h.symm⟩
  have hcover : ∀ a, (∃ b, R a b) → a ∈ range f := by
    rintro x ⟨y, hxy⟩
    by_contra hn
    have h01 := hf 0 (by omega)
    obtain ⟨u, w, huw, ⟨i, rfl⟩, hw⟩ :=
      hcut (range f) ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, h01, mem_range_self _⟩ ⟨x, y, hxy, hn⟩
    exact hw (hEnds i w huw)
  refine ⟨d, hd, f, hcover, hf, fun i j hij => ?_⟩
  by_cases h₀ : i.val = 0 ∨ i.val + 1 = d
  · by_cases h₁ : j.val = 0 ∨ j.val + 1 = d
    · have hne : i.val ≠ j.val := fun h => hloop (f i) (show R (f i) (f i) from (Fin.ext h).symm ▸ hij)
      omega
    · let a : Fin d := ⟨j.val - 1, by omega⟩
      let b : Fin d := ⟨j.val + 1, by omega⟩
      have ha : R (f j) (f a) := hsym (index_left hf (by dsimp [a]; omega))
      have hb : R (f j) (f b) := index_left hf rfl
      have hne : f a ≠ f b := f.injective.ne (fun h => by
        have h := congrArg Fin.val h
        dsimp [a, b] at h
        omega)
      rcases hdeg _ _ _ _ ha hb (hsym hij) hne with h | h
      · left
        have h := congrArg Fin.val (f.injective h)
        dsimp [a] at h
        omega
      · right; left
        exact congrArg Fin.val (f.injective h.symm)
  · let a : Fin d := ⟨i.val - 1, by omega⟩
    let b : Fin d := ⟨i.val + 1, by omega⟩
    have ha : R (f i) (f a) := hsym (index_left hf (by dsimp [a]; omega))
    have hb : R (f i) (f b) := index_left hf rfl
    have hne : f a ≠ f b := f.injective.ne (fun h => by
      have h := congrArg Fin.val h
      dsimp [a, b] at h
      omega)
    rcases hdeg _ _ _ _ ha hb hij hne with h | h
    · right; left
      have h := congrArg Fin.val (f.injective h)
      dsimp [a] at h
      omega
    · left
      exact congrArg Fin.val (f.injective h.symm)

end LinkGraph

open Set Function Topology
open scoped BigOperators

namespace LinkGeometry

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Points of `GeomReal m T` supported on a simplex `t`. -/
private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) :=
  {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

/-- A vertex whose link in `T` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- A vertex whose link in `T` is a simple path of length at least 1 (at least 2 neighbors). -/
private abbrev IsBoundaryVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 2 ≤ d) (pth : Fin d → Fin m),
    Function.Injective pth ∧ (∀ k, pth k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ (k : ℕ) (hk : k + 1 < d),
        t = {v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩})

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private lemma isClosed_simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    IsClosed (simplexSet (T := T) t) := by
  have heq : simplexSet (T := T) t = ⋂ (v : Fin m) (_ : v ∉ t), {x : GeomReal m T | x.1 v = 0} := by
    ext x
    simp only [simplexSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx v hv
      by_contra hne
      exact hv (hx v hne)
    · intro hx v hne
      by_contra hv
      exact hne (hx v hv)
  rw [heq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

private lemma isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  have hS_comp : IsCompact S := (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub
  exact isCompact_iff_compactSpace.mp hS_comp

private lemma continuous_affineMap {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    Continuous (affineMap (T := T) p) := by
  unfold affineMap
  exact continuous_finsetSum Finset.univ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

private noncomputable def vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) : GeomReal m T := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_, ?_, ?_⟩
  · intro w
    dsimp only
    split_ifs <;> norm_num
  · simp
  · obtain ⟨t, ht, hvt⟩ := hv
    refine ⟨t, ht, fun w hw => ?_⟩
    by_cases h : w = v
    · exact h ▸ hvt
    · simp [h] at hw

private lemma affineMap_vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) :
    affineMap p (vertexPoint v hv) = p v := by
  classical
  unfold affineMap vertexPoint
  simp


private abbrev det (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma smul_of_det_zero {x y : E2} (hx : x ≠ 0) (h : det x y = 0) :
    ∃ c : ℝ, y = c • x := by
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro h₁
      apply hx
      apply PiLp.ext
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    have hy₀ : y 0 = 0 := by
      have hh : x 1 * y 0 = 0 := by simpa only [det, h₀, zero_mul, zero_sub, neg_eq_zero] using h
      exact (mul_eq_zero.mp hh).resolve_left h₁
    refine ⟨y 1 / x 1, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change y 0 = (y 1 / x 1) * x 0
      simp [h₀, hy₀]
    · change y 1 = (y 1 / x 1) * x 1
      rw [div_mul_cancel₀ _ h₁]
  · refine ⟨y 0 / x 0, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change y 0 = (y 0 / x 0) * x 0
      rw [div_mul_cancel₀ _ h₀]
    · change y 1 = (y 0 / x 0) * x 1
      apply (eq_div_iff h₀).mpr (show y 1 * x 0 = y 0 * x 1 by
        dsimp only [det] at h
        linear_combination h) |>.trans
      ring

private lemma used_injective {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {a b : Fin m}
    (ha : ∃ t ∈ T, a ∈ t) (hb : ∃ t ∈ T, b ∈ t) (h : p a = p b) : a = b := by
  classical
  by_contra hne
  have he : vertexPoint a ha = vertexPoint b hb :=
    hp ((affineMap_vertexPoint p a ha).trans (h.trans (affineMap_vertexPoint p b hb).symm))
  have hh := congrArg (fun z : GeomReal m T => z.1 a) he
  norm_num [vertexPoint, hne] at hh

private noncomputable def weights {m : ℕ} {T : Finset (Finset (Fin m))} {v w a : Fin m}
    (ht : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (s t : ℝ) (hs : 0 ≤ s) (ht' : 0 ≤ t) (hst : s + t ≤ 1) : GeomReal m T := by
  classical
  let f (i : Fin m) := if i = v then 1 - s - t else if i = w then s else if i = a then t else 0
  have hmem (i : Fin m) (hi : i ∉ ({v, w, a} : Finset (Fin m))) : f i = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [f, hi.1, hi.2.1, hi.2.2]
  refine ⟨f, fun i => ?_, ?_, {v, w, a}, ht, fun i hi => by
    by_contra hn
    exact hi (hmem i hn)⟩
  · dsimp only [f]
    split_ifs <;> linarith
  · rw [← Finset.sum_subset (Finset.subset_univ ({v, w, a} : Finset (Fin m)))
        (fun i _ hi => hmem i hi),
        Finset.sum_insert (by simp [hvw, hva]), Finset.sum_insert (by simp [hwa]), Finset.sum_singleton]
    simp only [f, hwa.symm, hva.symm, hvw.symm, ↓reduceIte]
    ring

private theorem affine_weights {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    {v w a : Fin m} (ht : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (s t : ℝ) (hs : 0 ≤ s) (ht' : 0 ≤ t) (hst : s + t ≤ 1) :
    affineMap p (weights ht hvw hva hwa s t hs ht' hst) =
      p v + s • (p w - p v) + t • (p a - p v) := by
  classical
  unfold affineMap
  rw [← Finset.sum_subset (Finset.subset_univ ({v, w, a} : Finset (Fin m))) (fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [weights, hi.1, hi.2.1, hi.2.2]),
    Finset.sum_insert (by simp [hvw, hva]), Finset.sum_insert (by simp [hwa]), Finset.sum_singleton]
  simp only [weights, hwa.symm, hva.symm, hvw.symm, ↓reduceIte]
  module

private theorem collision {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a b : Fin m}
    (ha : {v, w, a} ∈ T) (hb : {v, w, b} ∈ T) (hvw : v ≠ w)
    (hva : v ≠ a) (hwa : w ≠ a) (hvb : v ≠ b) (hwb : w ≠ b)
    {l u : ℝ} (hl : 0 ≤ l)
    (h : p b - p v = l • (p a - p v) + u • (p w - p v)) :
    a = b ∧ l ≠ 0 := by
  classical
  let e : ℝ := 1 / (4 * (|u| + l + 1))
  have hden : 0 < 4 * (|u| + l + 1) := by linarith [abs_nonneg u]
  have he : 0 < e := by exact div_pos zero_lt_one hden
  have hprod : e * (|u| + l + 1) = 1/4 := by
    dsimp [e]
    have hne : |u| + l + 1 ≠ 0 := by linarith
    field_simp
  have hₒ : -(e * |u|) ≤ e*u ∧ e*u ≤ e*|u| := by
    constructor
    · simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le u) he.le
    · exact mul_le_mul_of_nonneg_left (le_abs_self u) he.le
  have hal : 0 ≤ e*l := mul_nonneg he.le hl
  have hau : 0 ≤ 1/2+e*u := by nlinarith [hₒ.1]
  have hasum : (1/2+e*u)+e*l ≤ 1 := by nlinarith [hₒ.2]
  have hbsum : 1/2+e ≤ 1 := by nlinarith [mul_nonneg he.le (abs_nonneg u)]
  let za := weights ha hvw hva hwa (1/2+e*u) (e*l) hau hal hasum
  let zb := weights hb hvw hvb hwb (1/2) e (by norm_num) he.le hbsum
  have heq : affineMap p za = affineMap p zb := by
    rw [affine_weights, affine_weights, h]
    module
  have hc : za = zb := hp heq
  have hcoord := congrArg (fun z : GeomReal m T => z.1 b) hc
  simp only [za, zb, weights, hvb.symm, hwb.symm, ↓reduceIte] at hcoord
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl] at hcoord
    exact ⟨rfl, fun hlz => by rw [hlz, mul_zero] at hcoord; linarith⟩
  · rw [if_neg (Ne.symm hab)] at hcoord
    linarith

private theorem det_ne {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a : Fin m}
    (ha : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a) :
    det (p w - p v) (p a - p v) ≠ 0 := by
  classical
  intro h
  have hpwv : p w - p v ≠ 0 := by
    intro hh
    exact hvw.symm (used_injective hp ⟨_, ha, by simp⟩ ⟨_, ha, by simp⟩ (sub_eq_zero.mp hh))
  obtain ⟨u, hu⟩ := smul_of_det_zero hpwv h
  exact (collision hp ha ha hvw hva hwa hva hwa le_rfl (by simpa using hu)).2 rfl

private theorem same_side {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a b : Fin m}
    (ha : {v, w, a} ∈ T) (hb : {v, w, b} ∈ T) (hvw : v ≠ w)
    (hva : v ≠ a) (hwa : w ≠ a) (hvb : v ≠ b) (hwb : w ≠ b)
    (h : 0 < det (p w - p v) (p b - p v) / det (p w - p v) (p a - p v)) : a = b := by
  classical
  let x := p w - p v
  let y := p a - p v
  let z := p b - p v
  let l : ℝ := det x z / det x y
  have hn := det_ne hp ha hvw hva hwa
  have he : l * det x y = det x z := div_mul_cancel₀ _ hn
  have hlin : det x (z - l • y) = 0 := by
    dsimp only [det] at he ⊢
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -he
  have hxn : x ≠ 0 := by
    intro hzero
    exact hvw.symm (used_injective hp ⟨_, ha, by simp⟩ ⟨_, ha, by simp⟩ (sub_eq_zero.mp hzero))
  obtain ⟨u, hu⟩ := smul_of_det_zero hxn hlin
  have hh : z = l • y + u • x := by
    rw [← hu]
    abel
  exact (collision hp ha hb hvw hva hwa hvb hwb h.le hh).1


private def Link {m : ℕ} (T : Finset (Finset (Fin m))) (v a b : Fin m) : Prop :=
  v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ {v, a, b} ∈ T

private lemma link_symm {m : ℕ} {T : Finset (Finset (Fin m))} {v a b : Fin m}
    (h : Link T v a b) : Link T v b a := by
  classical
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  have he : ({v, b, a} : Finset (Fin m)) = {v, a, b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact he.symm ▸ h.2.2.2

private lemma triangle_link {m : ℕ} {T : Finset (Finset (Fin m))}
    {t : Finset (Fin m)} {v : Fin m} (ht : t ∈ T) (hc : t.card = 3) (hv : v ∈ t) :
    ∃ a b, Link T v a b ∧ t = {v, a, b} := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, c, ⟨hab, hac, hbc, ht⟩, rfl⟩
  · have he : ({a, v, c} : Finset (Fin m)) = {v, a, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨a, c, ⟨hab.symm, hbc, hac, he ▸ ht⟩, he⟩
  · have he : ({a, b, v} : Finset (Fin m)) = {v, a, b} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨a, b, ⟨hac.symm, hbc.symm, hab, he ▸ ht⟩, he⟩

private lemma link_degree {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v a b c d : Fin m}
    (hb : Link T v a b) (hc : Link T v a c) (hd : Link T v a d) (hbc : b ≠ c) :
    d = b ∨ d = c := by
  let F (w : Fin m) := det (p a - p v) (p w - p v)
  have hsame {w w' : Fin m} (hw : Link T v a w) (hw' : Link T v a w')
      (h : 0 < F w' / F w) : w = w' :=
    same_side hp hw.2.2.2 hw'.2.2.2 hw.1 hw.2.1 hw.2.2.1 hw'.2.1 hw'.2.2.1 h
  have hn {w : Fin m} (hw : Link T v a w) : F w ≠ 0 :=
    det_ne hp hw.2.2.2 hw.1 hw.2.1 hw.2.2.1
  rcases (hn hb).lt_or_gt with hbn | hbp
  · have hcp : 0 < F c := by
      rcases (hn hc).lt_or_gt with hcn | hcp
      · exact False.elim (hbc (hsame hb hc (div_pos_of_neg_of_neg hcn hbn)))
      · exact hcp
    rcases (hn hd).lt_or_gt with hdn | hdp
    · exact Or.inl (hsame hd hb (div_pos_of_neg_of_neg hbn hdn))
    · exact Or.inr (hsame hd hc (div_pos hcp hdp))
  · have hcn : F c < 0 := by
      rcases (hn hc).lt_or_gt with hcn | hcp
      · exact hcn
      · exact False.elim (hbc (hsame hb hc (div_pos hcp hbp)))
    rcases (hn hd).lt_or_gt with hdn | hdp
    · exact Or.inr (hsame hd hc (div_pos_of_neg_of_neg hcn hdn))
    · exact Or.inl (hsame hd hb (div_pos hbp hdp))

private def carrier {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    (F : Finset (Finset (Fin m))) : Set E2 :=
  ⋃ t ∈ (F : Set (Finset (Fin m))), affineMap (T := T) p '' simplexSet (T := T) t

private lemma carrier_closed {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    (F : Finset (Finset (Fin m))) : IsClosed (carrier (T := T) p F) := by
  have : CompactSpace (GeomReal m T) := isCompact_geomReal m T
  exact F.finite_toSet.isClosed_biUnion fun t _ =>
    ((isClosed_simplexSet (T := T) t).isCompact.image (continuous_affineMap p)).isClosed

private theorem local_cut {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2} {v : Fin m}
    (hcard : ∀ t ∈ T, t.card = 3) (hp : Injective (affineMap (T := T) p))
    (hr : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      IsPreconnected (range (affineMap (T := T) p) ∩ (Metric.ball (p v) s \ {p v})))
    (S : Set (Fin m))
    (hpos : ∃ a b, Link T v a b ∧ a ∈ S) (hneg : ∃ a b, Link T v a b ∧ a ∉ S) :
    ∃ a b, Link T v a b ∧ a ∈ S ∧ b ∉ S := by
  classical
  by_contra! hn
  have hh (a b : Fin m) (h : Link T v a b) : a ∈ S ↔ b ∈ S :=
    ⟨fun ha => hn a b h ha, fun hb => hn b a (link_symm h) hb⟩
  let other := T.filter (fun t => v ∉ t)
  let F (U : Set (Fin m)) := T.filter (fun t => v ∈ t ∧ ∀ a ∈ t, a ≠ v → a ∈ U)
  let K (U : Set (Fin m)) := carrier (T := T) p (F U)
  have hused : ∃ t ∈ T, v ∈ t := by
    obtain ⟨a, b, hab, _⟩ := hpos
    exact ⟨_, hab.2.2.2, by simp⟩
  have hvother : p v ∉ carrier (T := T) p other := by
    simp only [carrier, mem_iUnion, Finset.mem_coe, Finset.mem_filter, other, mem_image]
    rintro ⟨t, ⟨ht, hvt⟩, x, hx, heq⟩
    have he := hp (heq.trans (affineMap_vertexPoint p v hused).symm)
    subst x
    have hnonzero : (vertexPoint v hused).val v ≠ 0 := by simp [vertexPoint]
    exact hvt (hx v hnonzero)
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.mp (carrier_closed p other).isOpen_compl _ hvother
  obtain ⟨r, hr, hpre⟩ := hr
  let s := min r₀ r
  have hs : 0 < s := lt_min hr₀ hr
  let Y := range (affineMap (T := T) p) ∩ (Metric.ball (p v) s \ {p v})
  have hy : IsPreconnected Y := hpre s hs (min_le_right _ _)
  have hfilter (U : Set (Fin m)) {a b : Fin m} (h : Link T v a b)
      (ha : a ∈ U) (hb : b ∈ U) : {v, a, b} ∈ F U := by
    apply Finset.mem_filter.mpr
    refine ⟨h.2.2.2, by simp, ?_⟩
    intro c hc hcv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact (hcv rfl).elim
    · exact ha
    · exact hb
  have hsubset : Y ⊆ K S ∪ K Sᶜ := by
    rintro y ⟨⟨x, rfl⟩, hy, _⟩
    obtain ⟨t, ht, hx⟩ := x.2.2.2
    have hvt : v ∈ t := by
      by_contra hvt
      exact hb₀ (Metric.ball_subset_ball (min_le_left _ _) hy)
        (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨ht, hvt⟩, ⟨x, hx, rfl⟩⟩⟩)
    obtain ⟨a, b, hab, rfl⟩ := triangle_link ht (hcard t ht) hvt
    by_cases ha : a ∈ S
    · exact Or.inl (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hfilter S hab ha ((hh a b hab).mp ha), ⟨x, hx, rfl⟩⟩⟩)
    · have hb : b ∉ S := fun hb => ha ((hh a b hab).mpr hb)
      exact Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hfilter Sᶜ hab ha hb, ⟨x, hx, rfl⟩⟩⟩)
  have hinter (U : Set (Fin m)) {a b : Fin m} (h : Link T v a b)
      (ha : a ∈ U) (hb : b ∈ U) : (Y ∩ K U).Nonempty := by
    let u := p a - p v
    have hne : u ≠ 0 := fun he =>
      h.1.symm (used_injective hp ⟨_, h.2.2.2, by simp⟩ ⟨_, h.2.2.2, by simp⟩ (sub_eq_zero.mp he))
    let e : ℝ := min (1/2) (s / (2 * (‖u‖ + 1)))
    have he : 0 < e := lt_min (by norm_num) (div_pos hs (by positivity))
    have he₁ : e + 0 ≤ 1 := by
      have h := min_le_left (1/2 : ℝ) (s / (2 * (‖u‖ + 1)))
      dsimp [e]
      linarith
    let x := weights h.2.2.2 h.1 h.2.1 h.2.2.1 e 0 he.le le_rfl he₁
    have hpof : affineMap p x = p v + e • u := by simp [x, affine_weights, u]
    have hball : affineMap p x ∈ Metric.ball (p v) s := by
      rw [Metric.mem_ball, hpof, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
      calc
        e * ‖u‖ ≤ e * (‖u‖+1) := by nlinarith
        _ ≤ (s / (2 * (‖u‖+1))) * (‖u‖+1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = s/2 := by field_simp
        _ < s := half_lt_self hs
    have hne' : affineMap p x ≠ p v := by
      rw [hpof]
      exact fun h => smul_ne_zero he.ne' hne (add_right_injective (p v) (h.trans (add_zero _).symm))
    have hxs : x ∈ simplexSet {v, a, b} := by
      intro w hw
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hw (by simp [x, weights, hn.1, hn.2.1])
    refine ⟨affineMap p x, ⟨mem_range_self x, hball, ?_⟩, ?_⟩
    · exact hne'
    · exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hfilter U h ha hb, ⟨x, hxs, rfl⟩⟩⟩
  obtain ⟨a, b, hab, ha⟩ := hpos
  obtain ⟨c, d, hcd, hc⟩ := hneg
  have hd : d ∈ Sᶜ := fun hd => hc ((hh c d hcd).mpr hd)
  obtain ⟨y, hyY, hyK, hyK'⟩ :=
    isPreconnected_closed_iff.mp hy (K S) (K Sᶜ) (carrier_closed p _) (carrier_closed p _)
      hsubset (hinter S hab ha ((hh a b hab).mp ha)) (hinter Sᶜ hcd hc hd)
  obtain ⟨t, ht, x₁, hx₁, he₁⟩ := by
    simpa only [K, carrier, mem_iUnion, mem_image, Finset.mem_coe] using hyK
  obtain ⟨u, hu, x₂, hx₂, he₂⟩ := by
    simpa only [K, carrier, mem_iUnion, mem_image, Finset.mem_coe] using hyK'
  have xe := hp (he₁.trans he₂.symm)
  subst x₂
  have hpart (U : Set (Fin m)) {t : Finset (Fin m)} (ht : t ∈ F U) :
      ∀ a ∈ t, a ≠ v → a ∈ U := (Finset.mem_filter.mp ht).2.2
  have hone (w : Fin m) (hw : w ≠ v) : x₁.val w = 0 := by
    by_contra hnon
    have h₁ := hpart S ht w (hx₁ w hnon) hw
    have h₂ := hpart Sᶜ hu w (hx₂ w hnon) hw
    exact h₂ h₁
  have hval : x₁.val v = 1 := by
    have h := x₁.2.2.1
    rwa [Finset.sum_eq_single v (fun w _ hw => hone w hw) (by simp)] at h
  have hxe : x₁ = vertexPoint v hused := by
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · subst w
      simpa [vertexPoint] using hval
    · simpa [vertexPoint, hw] using hone w hw
  rw [hxe, affineMap_vertexPoint] at he₁
  exact hyY.2.2 he₁.symm

open LinkGraph

private theorem link_shape {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2} {v : Fin m}
    (hcard : ∀ t ∈ T, t.card = 3) (hv : ∃ t ∈ T, v ∈ t)
    (hp : Injective (affineMap (T := T) p))
    (hr : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      IsPreconnected (range (affineMap (T := T) p) ∩ (Metric.ball (p v) s \ {p v}))) :
    IsInteriorVertex T v ∨ IsBoundaryVertex T v := by
  classical
  obtain ⟨t, ht, hvt⟩ := hv
  obtain ⟨a, b, hab, _⟩ := triangle_link ht (hcard t ht) hvt
  obtain ⟨d, hd, f, hcover, hpath, hedge⟩ := analyze
    (R := Link T v) (fun _ _ h => link_symm h) (fun _ h => h.2.2.1 rfl)
    (fun _ _ _ _ => link_degree hp) (local_cut hcard hp hr) ⟨a, b, hab⟩
  let first : Fin d := ⟨0, by omega⟩
  let last : Fin d := ⟨d-1, by omega⟩
  have hfv (i : Fin d) : f i ≠ v := by
    by_cases hi : i.val + 1 < d
    · exact (index_left hpath (j := ⟨i.val + 1, hi⟩) rfl).1.symm
    · have hj : (i.val - 1) + 1 = i.val := by have := i.isLt; omega
      exact (index_left hpath (i := ⟨i.val - 1, by have := i.isLt; omega⟩) hj).2.1.symm
  have htri (s : Finset (Fin m)) (hs : s ∈ T ∧ v ∈ s) :
      ∃ i j, Link T v (f i) (f j) ∧ s = {v, f i, f j} := by
    obtain ⟨a, b, hab, he⟩ := triangle_link hs.1 (hcard s hs.1) hs.2
    obtain ⟨i, rfl⟩ := hcover a ⟨b, hab⟩
    obtain ⟨j, rfl⟩ := hcover b ⟨f i, link_symm hab⟩
    exact ⟨i, j, hab, he⟩
  have hswap (i j : Fin d) : ({v, f i, f j} : Finset (Fin m)) = {v, f j, f i} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases hcyc : 3 ≤ d ∧ Link T v (f first) (f last)
  · left
    let nxt (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    have nn (i j : Fin d) (h : i.val + 1 = j.val) : nxt i = j :=
      Fin.ext (by dsimp [nxt]; rw [h, Nat.mod_eq_of_lt j.isLt])
    have wrap : nxt last = first := Fin.ext (by
      dsimp [nxt, first, last]
      rw [show d - 1 + 1 = d by omega, Nat.mod_self])
    refine ⟨d, hcyc.1, f, f.injective, hfv, fun s => ?_⟩
    constructor
    · intro hs
      obtain ⟨i, j, hij, rfl⟩ := htri s hs
      rcases hedge i j hij with h | h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact ⟨i, by change _ = {v, f i, f (nxt i)}; rw [nn i j h]⟩
      · exact ⟨j, by change _ = {v, f j, f (nxt j)}; rw [nn j i h, hswap i j]⟩
      · have hi : i = first := Fin.ext h₀
        have hj : j = last := Fin.ext (by dsimp [last]; omega)
        exact ⟨last, by change _ = {v, f last, f (nxt last)}; rw [hi, hj, wrap, hswap first last]⟩
      · have hj : j = first := Fin.ext h₀
        have hi : i = last := Fin.ext (by dsimp [last]; omega)
        exact ⟨last, by change _ = {v, f last, f (nxt last)}; rw [hi, hj, wrap]⟩
    · rintro ⟨i, rfl⟩
      change {v, f i, f (nxt i)} ∈ T ∧ v ∈ ({v, f i, f (nxt i)} : Finset (Fin m))
      have H : Link T v (f i) (f (nxt i)) := by
        by_cases hi : i.val + 1 < d
        · have he : i.val + 1 = (nxt i).val := (Nat.mod_eq_of_lt hi).symm
          exact index_left hpath he
        · have he : i = last := Fin.ext (by dsimp [last]; have := i.isLt; omega)
          rw [he, wrap]
          exact link_symm hcyc.2
      exact ⟨H.2.2.2, by simp⟩
  · right
    refine ⟨d, hd, f, f.injective, hfv, fun s => ?_⟩
    constructor
    · intro hs
      obtain ⟨i, j, hij, rfl⟩ := htri s hs
      have hnext : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        rcases hedge i j hij with h | h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact Or.inl h
        · exact Or.inr h
        · have hi : i = first := Fin.ext h₀
          have hj : j = last := Fin.ext (by dsimp [last]; omega)
          rw [hi, hj] at hij
          have hm : ¬3 ≤ d := fun h => hcyc ⟨h, hij⟩
          exact Or.inl (by omega)
        · have hj : j = first := Fin.ext h₀
          have hi : i = last := Fin.ext (by dsimp [last]; omega)
          rw [hi, hj] at hij
          have hm : ¬3 ≤ d := fun h => hcyc ⟨h, link_symm hij⟩
          exact Or.inr (by omega)
      rcases hnext with h | h
      · have hj : i.val + 1 < d := h ▸ j.isLt
        exact ⟨i.val, hj, by have eq : (⟨i.val + 1, hj⟩ : Fin d) = j := Fin.ext h; rw [eq]⟩
      · have hi : j.val + 1 < d := h ▸ i.isLt
        exact ⟨j.val, hi, by have eq : (⟨j.val + 1, hi⟩ : Fin d) = i := Fin.ext h; rw [eq, hswap i j]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hpath i hi).2.2.2, by simp⟩

end LinkGeometry

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4

open OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4.LinkGeometry

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro m T p v hcard hv hp hr
  exact link_shape hcard hv hp hr
