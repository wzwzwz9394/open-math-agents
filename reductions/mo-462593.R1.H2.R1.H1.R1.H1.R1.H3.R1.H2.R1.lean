import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Recursive reduction `mo-462593.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1` of
`mo-462593.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2` (Bader-Shalom 2006 amenability half of the
Normal Subgroup Theorem for lattices on products of two locally finite trees).

We separate the proof into three canonical pillars while formally proving countability of
finitely generated groups and Namioka's finite-sum layer-cake theorem (Reiter's P1 condition
implies the Folner condition) directly inside `theorem main`:

1. `H1`: Topological uniform lattice realization: taking pointwise-convergence closures
   `H i = closure (range (ρ i))` in `Aut(T i)` and `M i = closure (ρ i '' N)` realizes `G` as
   a discrete cocompact lattice with dense projections in a product `H 0 × H 1` of two locally
   compact, second countable, Hausdorff topological groups, with cocompact closed normal
   subgroups `M i` of `H i`.
2. `H2`: Bader-Shalom (2006) Factor and Fixed-Point Theorem: for any countable group `G`,
   normal subgroup `N`, and uniform lattice embedding `G → H 0 × H 1` with dense projections
   and cocompact normal closures `M i = closure (ι i '' N)`, every continuous action of
   `G ⧸ N` on a nonempty compact metrizable space `K` admits a `(G ⧸ N)`-invariant Borel
   probability measure.
3. `H3`: Day-Namioka Hahn-Banach Theorem: for any countable group `Q`, the fixed-point
   property on nonempty compact metrizable `Q`-spaces implies Reiter's P1 condition.
-/

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Function Equiv MeasureTheory

/-- Every finitely generated group is countable. -/
private lemma countable_of_fg {G : Type} [Group G] [Group.FG G] : Countable G := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  have _ : Countable (FreeGroup (S : Set G)) :=
    Function.Injective.countable (f := fun w : FreeGroup (S : Set G) => w.toWord)
      (fun a b h => by
        dsimp only at h
        rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), h])
  let φ : FreeGroup (S : Set G) →* G := FreeGroup.lift Subtype.val
  have hsurj : Surjective φ := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := by
      rw [hS]
      trivial
    refine Subgroup.closure_induction (p := fun x _ => x ∈ Set.range φ) ?_ ?_ ?_ ?_ hg
    · intro x hx
      exact ⟨FreeGroup.of ⟨x, hx⟩, by simp [φ]⟩
    · exact ⟨1, map_one φ⟩
    · rintro x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * b, map_mul φ a b⟩
    · rintro x _ ⟨a, rfl⟩
      exact ⟨a⁻¹, map_inv φ a⟩
  exact hsurj.countable

/-- Telescoping sum along a strictly increasing list of positive reals. -/
private lemma telescope_sum_fin {m : ℕ} (v : Fin m → ℝ) (j : Fin m) :
    (∑ i : Fin m,
      (v i - (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)) *
        (if i.1 ≤ j.1 then (1 : ℝ) else 0)) = v j := by
  have hsum :
      ∀ n (hn : n < m),
        (∑ i : Fin m,
          (v i - (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)) *
            (if i.1 ≤ n then (1 : ℝ) else 0)) = v ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin m)]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        have hnotle : ¬ i.1 ≤ 0 := by omega
        simp [hnotle]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have hsplit :
          ∀ i : Fin m,
            (if i.1 ≤ k + 1 then (1 : ℝ) else 0) =
              (if i.1 ≤ k then (1 : ℝ) else 0) + (if i.1 = k + 1 then (1 : ℝ) else 0) := by
        intro i
        by_cases h1 : i.1 ≤ k
        · have h2 : i.1 ≤ k + 1 := by omega
          have h3 : i.1 ≠ k + 1 := by omega
          simp [h1, h2, h3]
        · by_cases h2 : i.1 = k + 1
          · simp [h2]
          · have h3 : ¬ i.1 ≤ k + 1 := by omega
            simp [h1, h2, h3]
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      rw [ih hk']
      rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin m)]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ k + 1 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
  exact hsum j.1 j.2

/-- For any finite subset `B` of a group `Q` and `s : Q`, the symmetric difference L1 indicator
sum equals `2 * (B \ s B).card`. -/
private lemma indicator_l1_eq_two_mul_sdiff {Q : Type} [Group Q] [DecidableEq Q]
    (B U : Finset Q) (s : Q) (hBU : B ⊆ U) (hsBU : B.image (s * ·) ⊆ U) :
    (∑ x ∈ U, |(if s⁻¹ * x ∈ B then (1 : ℝ) else 0) - (if x ∈ B then (1 : ℝ) else 0)|) =
      2 * ((B \ B.image (s * ·)).card : ℝ) := by
  let sB : Finset Q := B.image (s * ·)
  have hmem_sB : ∀ x : Q, s⁻¹ * x ∈ B ↔ x ∈ sB := by
    intro x
    simp only [sB, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨s⁻¹ * x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hterm : ∀ x : Q,
      |(if s⁻¹ * x ∈ B then (1 : ℝ) else 0) - (if x ∈ B then (1 : ℝ) else 0)| =
        (if x ∈ sB \ B then (1 : ℝ) else 0) + (if x ∈ B \ sB then (1 : ℝ) else 0) := by
    intro x
    simp only [hmem_sB x]
    by_cases h1 : x ∈ sB <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
  have hf1 : U.filter (· ∈ sB \ B) = sB \ B := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hx
    exact hsBU (Finset.mem_sdiff.mp hx).1
  have hf2 : U.filter (· ∈ B \ sB) = B \ sB := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hx
    exact hBU (Finset.mem_sdiff.mp hx).1
  rw [hf1, hf2]
  have hsB_card : sB.card = B.card :=
    Finset.card_image_of_injective B (mul_right_injective s)
  have h1 := Finset.card_sdiff_add_card_inter sB B
  have h2 := Finset.card_sdiff_add_card_inter B sB
  rw [Finset.inter_comm] at h1
  have hcard_eq : (sB \ B).card = (B \ sB).card := by omega
  rw [hcard_eq]
  ring

/-- Namioka's finite-sum layer-cake theorem: Reiter's P1 condition implies the Folner
condition. -/
private lemma folner_of_reiter {Q : Type} [Group Q] [DecidableEq Q]
    (hReiter : ∀ (S : Finset Q) (ε : ℝ), 0 < ε →
      ∃ p : Q →₀ ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x ∈ p.support, p x = 1) ∧
        ∀ s ∈ S, ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x| < ε)
    (S : Finset Q) (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset Q, A.Nonempty ∧ ∀ s ∈ S, k * (A \ A.image (s * ·)).card < A.card := by
  by_cases hS : S.Nonempty
  · let ε : ℝ := 1 / ((k * S.card : ℕ) : ℝ)
    have hkS_pos : 0 < k * S.card := Nat.mul_pos hk hS.card_pos
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    obtain ⟨p, hp_nonneg, hp_sum, hp_diff⟩ := hReiter S ε hε
    have hsupp_ne : p.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hp_sum
      norm_num at hp_sum
    let V : Finset ℝ := p.support.image p
    have hV_ne : V.Nonempty := hsupp_ne.image p
    let L : List ℝ := V.sort (· ≤ ·)
    let m : ℕ := L.length
    have hm_pos : 0 < m := by
      dsimp [m, L]
      rw [Finset.length_sort]
      exact hV_ne.card_pos
    let val : Fin m → ℝ := fun i => L[i]
    let prev : Fin m → ℝ := fun i => if h : 0 < i.1 then L[i.1 - 1] else 0
    let w : Fin m → ℝ := fun i => val i - prev i
    let A : Fin m → Finset Q := fun i => p.support.filter (fun x => val i ≤ p x)
    have hL_nodup : L.Nodup := V.sort_nodup (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := V.pairwise_sort (· ≤ ·)
    have hL_strict : ∀ i j : Fin m, i.1 < j.1 → val i < val j := by
      intro i j hij
      have hle : val i ≤ val j := List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 i.2 j.2 hij
      have hne : val i ≠ val j := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
        have hidx : i.1 = j.1 := by
          have := @hinj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ heq
          exact congrArg Fin.val this
        omega
      exact lt_of_le_of_ne hle hne
    have hL_mono_iff : ∀ i j : Fin m, val i ≤ val j ↔ i.1 ≤ j.1 := by
      intro i j
      constructor
      · intro hle
        by_contra hgt
        have hlt : j.1 < i.1 := by omega
        linarith [hL_strict j i hlt]
      · intro hle
        by_cases heq : i.1 = j.1
        · have : i = j := Fin.ext heq
          rw [this]
        · exact le_of_lt (hL_strict i j (by omega))
    have hval_mem : ∀ i : Fin m, val i ∈ V := fun i =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
    have hval_pos : ∀ i : Fin m, 0 < val i := by
      intro i
      obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp (hval_mem i)
      have hxne : p x ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hxnn : 0 ≤ p x := hp_nonneg x
      rw [← hpx]
      exact lt_of_le_of_ne hxnn (Ne.symm hxne)
    have hw_pos : ∀ i : Fin m, 0 < w i := by
      intro i
      dsimp [w, prev]
      split_ifs with hi
      · have hlt : val ⟨i.1 - 1, by omega⟩ < val i := hL_strict ⟨i.1 - 1, by omega⟩ i (by dsimp; omega)
        change L[i.1 - 1] < val i at hlt
        linarith
      · linarith [hval_pos i]
    have hA_ne : ∀ i : Fin m, (A i).Nonempty := by
      intro i
      obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp (hval_mem i)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, le_of_eq hpx.symm⟩⟩
    have hA_sub : ∀ i : Fin m, A i ⊆ p.support := fun i => Finset.filter_subset _ _
    have hlayer : ∀ x : Q, p x = ∑ i : Fin m, w i * (if x ∈ A i then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : x ∈ p.support
      · have hmemL : p x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem p hx)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp hmemL
        let jf : Fin m := ⟨j, hj.1⟩
        have hjval : val jf = p x := hj.2
        have hcond : ∀ i : Fin m, x ∈ A i ↔ i.1 ≤ jf.1 := by
          intro i
          simp only [A, Finset.mem_filter, hx, true_and, ← hjval]
          exact hL_mono_iff i jf
        have heq_sum :
            (∑ i : Fin m, w i * (if x ∈ A i then (1 : ℝ) else 0)) =
              ∑ i : Fin m,
                (val i - (if h : 0 < i.1 then val ⟨i.1 - 1, by omega⟩ else 0)) *
                  (if i.1 ≤ jf.1 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [if_congr (hcond i) rfl rfl]
          rfl
        rw [heq_sum, telescope_sum_fin val jf, hjval]
      · have hpx0 : p x = 0 := Finsupp.notMem_support_iff.mp hx
        have hnotA : ∀ i : Fin m, x ∉ A i := fun i h => hx (hA_sub i h)
        simp [hpx0, hnotA]
    have hlayer_abs : ∀ x y : Q,
        |p y - p x| =
          ∑ i : Fin m, w i * |(if y ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0)| := by
      have hle_case : ∀ x y : Q, p x ≤ p y →
          p y - p x =
            ∑ i : Fin m, w i * |(if y ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0)| := by
        intro x y hxy
        have hsub_ind : ∀ i : Fin m,
            |(if y ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0)| =
              (if y ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0) := by
          intro i
          by_cases hx : x ∈ A i
          · have hy : y ∈ A i := by
              have hx' := Finset.mem_filter.mp hx
              have hpy_pos : 0 < p y := lt_of_lt_of_le (hval_pos i) (le_trans hx'.2 hxy)
              exact Finset.mem_filter.mpr
                ⟨Finsupp.mem_support_iff.mpr (ne_of_gt hpy_pos), le_trans hx'.2 hxy⟩
            simp [hx, hy]
          · by_cases hy : y ∈ A i <;> simp [hx, hy]
        simp_rw [hsub_ind, mul_sub, Finset.sum_sub_distrib, ← hlayer]
      intro x y
      rcases le_total (p x) (p y) with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hle_case x y hxy
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
        have h := hle_case y x hyx
        rw [h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_sub_comm]
    have hsum_card : (∑ i : Fin m, w i * ((A i).card : ℝ)) = 1 := by
      calc
        (∑ i : Fin m, w i * ((A i).card : ℝ))
            = ∑ i : Fin m, ∑ x ∈ p.support, w i * (if x ∈ A i then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum, Finset.sum_boole]
              have hf : p.support.filter (· ∈ A i) = A i := by
                ext x
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun h => hA_sub i h
              rw [hf]
        _ = ∑ x ∈ p.support, ∑ i : Fin m, w i * (if x ∈ A i then (1 : ℝ) else 0) :=
              Finset.sum_comm
        _ = ∑ x ∈ p.support, p x := Finset.sum_congr rfl fun x _ => (hlayer x).symm
        _ = 1 := hp_sum
    have hdiff_layer : ∀ s ∈ S,
        (∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x|) =
          ∑ i : Fin m, w i * (2 * ((A i \ (A i).image (s * ·)).card : ℝ)) := by
      intro s _
      calc
        (∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x|)
            = ∑ x ∈ p.support ∪ p.support.image (s * ·),
                ∑ i : Fin m,
                  w i * |(if s⁻¹ * x ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0)| :=
              Finset.sum_congr rfl fun x _ => hlayer_abs x (s⁻¹ * x)
        _ = ∑ i : Fin m, ∑ x ∈ p.support ∪ p.support.image (s * ·),
                w i * |(if s⁻¹ * x ∈ A i then (1 : ℝ) else 0) - (if x ∈ A i then (1 : ℝ) else 0)| :=
              Finset.sum_comm
        _ = ∑ i : Fin m, w i * (2 * ((A i \ (A i).image (s * ·)).card : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              exact indicator_l1_eq_two_mul_sdiff (A i) (p.support ∪ p.support.image (s * ·)) s
                (Finset.Subset.trans (hA_sub i) Finset.subset_union_left)
                (Finset.Subset.trans (Finset.image_subset_image (hA_sub i)) Finset.subset_union_right)
    have htotal_lt :
        (∑ i : Fin m, w i * (∑ s ∈ S, 2 * ((A i \ (A i).image (s * ·)).card : ℝ))) <
          ∑ i : Fin m, w i * ((1 / (k : ℝ)) * ((A i).card : ℝ)) := by
      have h1 :
          (∑ i : Fin m, w i * (∑ s ∈ S, 2 * ((A i \ (A i).image (s * ·)).card : ℝ))) =
            ∑ s ∈ S, ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x| := by
        calc
          (∑ i : Fin m, w i * (∑ s ∈ S, 2 * ((A i \ (A i).image (s * ·)).card : ℝ)))
              = ∑ i : Fin m, ∑ s ∈ S, w i * (2 * ((A i \ (A i).image (s * ·)).card : ℝ)) :=
                Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ s ∈ S, ∑ i : Fin m, w i * (2 * ((A i \ (A i).image (s * ·)).card : ℝ)) :=
                Finset.sum_comm
          _ = ∑ s ∈ S, ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x| :=
                Finset.sum_congr rfl fun s hs => (hdiff_layer s hs).symm
      have h2 :
          (∑ s ∈ S, ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x|) <
            ∑ _s ∈ S, ε := Finset.sum_lt_sum_of_nonempty hS hp_diff
      have h3 : (∑ _s ∈ S, ε) = (1 / (k : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [ε]
        have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hS.card_pos)
        have hkc : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
        push_cast
        field_simp
      have h4 : (∑ i : Fin m, w i * ((1 / (k : ℝ)) * ((A i).card : ℝ))) = 1 / (k : ℝ) := by
        calc
          (∑ i : Fin m, w i * ((1 / (k : ℝ)) * ((A i).card : ℝ)))
              = (1 / (k : ℝ)) * ∑ i : Fin m, w i * ((A i).card : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = 1 / (k : ℝ) := by rw [hsum_card, mul_one]
      rw [h1, h4, ← h3]
      exact h2
    obtain ⟨i, _, hi_lt⟩ := Finset.exists_lt_of_sum_lt htotal_lt
    have hi_cancel :
        (∑ s ∈ S, 2 * ((A i \ (A i).image (s * ·)).card : ℝ)) < (1 / (k : ℝ)) * ((A i).card : ℝ) :=
      lt_of_mul_lt_mul_left hi_lt (le_of_lt (hw_pos i))
    refine ⟨A i, hA_ne i, fun s hs => ?_⟩
    have hterm_le :
        ((A i \ (A i).image (s * ·)).card : ℝ) ≤
          ∑ s' ∈ S, 2 * ((A i \ (A i).image (s' * ·)).card : ℝ) := by
      have hle1 :
          2 * ((A i \ (A i).image (s * ·)).card : ℝ) ≤
            ∑ s' ∈ S, 2 * ((A i \ (A i).image (s' * ·)).card : ℝ) :=
        Finset.single_le_sum (f := fun s' => 2 * ((A i \ (A i).image (s' * ·)).card : ℝ))
          (fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hs
      have hnn : (0 : ℝ) ≤ ((A i \ (A i).image (s * ·)).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hlt_r : ((A i \ (A i).image (s * ·)).card : ℝ) < (1 / (k : ℝ)) * ((A i).card : ℝ) :=
      lt_of_le_of_lt hterm_le hi_cancel
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul_lt : (k : ℝ) * ((A i \ (A i).image (s * ·)).card : ℝ) < ((A i).card : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt_r hk_pos_r
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hk_pos_r), one_mul] at this
    exact Nat.cast_lt (α := ℝ).mp (by rw [Nat.cast_mul]; exact hmul_lt)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨{1}, Finset.singleton_nonempty 1, fun s hs => False.elim (Finset.notMem_empty s hs)⟩

/-- `H1`: Topological uniform lattice realization of the tree lattice `G` inside a product
`H 0 × H 1` of two locally compact, second countable, Hausdorff topological groups, with dense
projections and cocompact closed normal closures `M i = closure (ι i '' N)`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    (∀ i : Fin 2,
      (∃ b : Bool, ∀ u v : V i, c i u = b → c i v = b → ∃ n ∈ N, ρ i n u = v) ∧
      (∃ E : Finset (V i), ∀ v : V i, ∃ n ∈ N, ρ i n v ∈ E) ∧
      (∀ v : V i, Infinite (Set.range (fun n : {n : N // ρ i n.1 v = v} => ρ i n.1.1)))) →
    ∃ (H : Fin 2 → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, TopologicalSpace (H i))
      (_ : ∀ i, IsTopologicalGroup (H i)) (_ : ∀ i, LocallyCompactSpace (H i))
      (_ : ∀ i, SecondCountableTopology (H i)) (_ : ∀ i, T2Space (H i))
      (ι : ∀ i, G →* H i) (M : ∀ i, Subgroup (H i)),
      (∀ i, DenseRange (ι i)) ∧
      (∀ i, (M i).Normal ∧ IsClosed (M i : Set (H i)) ∧
        closure (ι i '' (N : Set G)) = (M i : Set (H i)) ∧
        CompactSpace (H i ⧸ M i)) ∧
      Function.Injective (MonoidHom.prod (ι 0) (ι 1)) ∧
      IsClosed ((MonoidHom.prod (ι 0) (ι 1)).range : Set (H 0 × H 1)) ∧
      DiscreteTopology (MonoidHom.prod (ι 0) (ι 1)).range ∧
      CompactSpace ((H 0 × H 1) ⧸ (MonoidHom.prod (ι 0) (ι 1)).range)

/-- `H2`: Bader-Shalom (2006) Factor and Fixed-Point Theorem: for any countable uniform
lattice `G` in a product `H 0 × H 1` of two locally compact, second countable, Hausdorff
topological groups with dense projections, and any normal subgroup `N` whose closures
`M i = closure (ι i '' N)` are cocompact in `H i`, every continuous action of `G ⧸ N` on a
nonempty compact metrizable space `K` preserves a Borel probability measure. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (N : Subgroup G) [N.Normal]
    (H : Fin 2 → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, T2Space (H i)]
    (ι : ∀ i, G →* H i) (M : ∀ i, Subgroup (H i)),
    (∀ i, DenseRange (ι i)) →
    (∀ i, (M i).Normal ∧ IsClosed (M i : Set (H i)) ∧
      closure (ι i '' (N : Set G)) = (M i : Set (H i)) ∧
      CompactSpace (H i ⧸ M i)) →
    Function.Injective (MonoidHom.prod (ι 0) (ι 1)) →
    IsClosed ((MonoidHom.prod (ι 0) (ι 1)).range : Set (H 0 × H 1)) →
    DiscreteTopology (MonoidHom.prod (ι 0) (ι 1)).range →
    CompactSpace ((H 0 × H 1) ⧸ (MonoidHom.prod (ι 0) (ι 1)).range) →
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
      [Nonempty K] [MeasurableSpace K] [BorelSpace K]
      [MulAction (G ⧸ N) K] [ContinuousConstSMul (G ⧸ N) K],
      ∃ ν : ProbabilityMeasure K, ∀ q : G ⧸ N, (ν : Measure K).map (q • ·) = (ν : Measure K)

/-- `H3`: Day-Namioka Hahn-Banach Theorem: for any countable discrete group `Q`, the
fixed-point property on nonempty compact metrizable `Q`-spaces implies Reiter's P1 condition. -/
def H3 : Prop :=
  ∀ (Q : Type) [Group Q] [Countable Q] [DecidableEq Q],
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
      [Nonempty K] [MeasurableSpace K] [BorelSpace K]
      [MulAction Q K] [ContinuousConstSMul Q K],
      ∃ ν : ProbabilityMeasure K, ∀ q : Q, (ν : Measure K).map (q • ·) = (ν : Measure K)) →
    ∀ (S : Finset Q) (ε : ℝ), 0 < ε →
      ∃ p : Q →₀ ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x ∈ p.support, p x = 1) ∧
        ∀ s ∈ S, ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x| < ε

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 G hG hFG V T c ρ hTrees hFaith hFinStab hCoc N hN_norm hN_ne hN_global hDec S k hk
  have hCountG : Countable G := @countable_of_fg G hG hFG
  have hCountQ : Countable (G ⧸ N) := QuotientGroup.mk_surjective.countable
  obtain ⟨H, hHgrp, hHtop, hHtg, hHlc, hHsc, hHt2, ι, M, hDense, hM, hInj, hClosed, hDisc, hComp⟩ :=
    @h1 G hG hFG V T c ρ hTrees hFaith hFinStab hCoc N hN_norm hN_ne hN_global
  have hFPP :
      ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
        [Nonempty K] [MeasurableSpace K] [BorelSpace K]
        [MulAction (G ⧸ N) K] [ContinuousConstSMul (G ⧸ N) K],
        ∃ ν : ProbabilityMeasure K, ∀ q : G ⧸ N, (ν : Measure K).map (q • ·) = (ν : Measure K) :=
    @h2 G hG hCountG N hN_norm H hHgrp hHtop hHtg hHlc hHsc hHt2 ι M
      hDense hM hInj hClosed hDisc hComp
  have hReiter := @h3 (G ⧸ N) _ hCountQ hDec hFPP
  exact folner_of_reiter hReiter S k hk

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
