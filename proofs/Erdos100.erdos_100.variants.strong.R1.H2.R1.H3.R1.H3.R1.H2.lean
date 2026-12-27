import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://www.erdosproblems.com/100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348633
-- Use an endpoint of the rich line to realize many distinct distances. Distances
-- from an off-line point strictly contract line distances. Overlap between the
-- two collections forces gaps of at least two on each side of its projection.

section
namespace RichLine

open Finset
open scoped Classical

-- Removing the greatest point shortens the available interval by at least r.
private lemma pack_interval (S : Finset ℝ) (r a : ℝ) (hr : 0 ≤ r) :
    ∀ b : ℝ, a ≤ b → (∀ x ∈ S, a ≤ x ∧ x ≤ b) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|) →
      r * ((S.card : ℝ) - 1) ≤ b - a := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro b hab _ _
    simp only [card_empty, Nat.cast_zero]
    linarith only [hr, hab]
  | insert x S hx ih =>
    intro b hab hbox hsep
    have hnot : x ∉ S := fun h => (lt_irrefl x) (hx x h)
    have htop : x ≤ b := (hbox x (mem_insert_self _ _)).2
    rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp only [card_empty, Nat.cast_zero]
      linarith only [hab]
    have hsub : S ⊆ insert x S := subset_insert _ _
    have hbox' : ∀ z ∈ S, a ≤ z ∧ z ≤ x - r := by
      intro z hz
      have hgap := hsep x (mem_insert_self _ _) z (hsub hz) (hx z hz).ne'
      rw [abs_of_pos (sub_pos.mpr (hx z hz))] at hgap
      exact ⟨(hbox z (hsub hz)).1, by linarith only [hgap]⟩
    have hstep := ih (x - r) ((hbox' y hy).1.trans (hbox' y hy).2) hbox'
      (fun z hz w hw => hsep z (hsub hz) w (hsub hw))
    linarith only [hstep, htop]

lemma pack (S : Finset ℝ) (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ d) :
    r * ((S.card : ℝ) - 1) ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp only [card_empty, Nat.cast_zero]
    linarith only [hr, hd]
  have hspan : S.max' hs - S.min' hs ≤ d :=
    (le_abs_self _).trans (hdiam _ (S.max'_mem hs) _ (S.min'_mem hs))
  exact (pack_interval S r (S.min' hs) hr (S.max' hs) (S.min'_le_max' hs)
    (fun z hz => ⟨S.min'_le z hz, S.le_max' z hz⟩) hsep).trans hspan

-- Split the span at c, clamped to the span if one side is empty.
-- The two widths add to at most d even if the two closest points straddle c.
lemma pack_sides (S : Finset ℝ) (c d : ℝ) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ((x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y)) → 2 ≤ |x-y|)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ d) :
    2 * ((S.card : ℝ) - 2) ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp only [card_empty, Nat.cast_zero]
    linarith only [hd]
  let a := S.min' hs
  let b := S.max' hs
  let t := max a (min c b)
  let L := S.filter fun x => x ≤ c
  let R := S.filter fun x => ¬ x ≤ c
  have hat : a ≤ t := le_max_left _ _
  have htb : t ≤ b := max_le (S.min'_le_max' hs) (min_le_right _ _)
  have hspan : b - a ≤ d :=
    (le_abs_self _).trans (hdiam _ (S.max'_mem hs) _ (S.min'_mem hs))
  have hl : 2 * ((L.card : ℝ) - 1) ≤ t - a := by
    apply pack_interval L 2 a (by norm_num) t hat
    · intro x hx
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      exact ⟨S.min'_le x hxS, (le_min hxc (S.le_max' x hxS)).trans (le_max_right _ _)⟩
    · intro x hx y hy hxy
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyc⟩ := mem_filter.mp hy
      exact hsep x hxS y hyS hxy (.inl ⟨hxc, hyc⟩)
  have hr : 2 * ((R.card : ℝ) - 1) ≤ b - t := by
    apply pack_interval R 2 t (by norm_num) b htb
    · intro x hx
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      exact ⟨max_le (S.min'_le x hxS) ((min_le_left c b).trans (lt_of_not_ge hxc).le),
        S.le_max' x hxS⟩
    · intro x hx y hy hxy
      obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyc⟩ := mem_filter.mp hy
      exact hsep x hxS y hyS hxy (.inr ⟨lt_of_not_ge hxc, lt_of_not_ge hyc⟩)
  have hcard : L.card + R.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun x => x ≤ c)
  rw [← hcard, Nat.cast_add]
  linarith only [hl, hr, hspan]

end RichLine
end

section
namespace RichLine

open Finset
open scoped Classical EuclideanGeometry

/-- On a line, the squared distance to a fixed point is a translated quadratic. -/
private lemma parameterize (B : Finset ℝ²) (hb : 1 < B.card)
    (hline : Collinear ℝ (B : Set ℝ²)) :
    ∃ f : ℝ → ℝ², (∀ x y, dist (f x) (f y) = |x - y|) ∧
      (∀ p ∈ B, p ∈ Set.range f) ∧
      ∀ p : ℝ², p ∉ Set.range f → ∃ c h : ℝ, 0 < h ∧
        ∀ x : ℝ, dist (f x) p ^ 2 = (x-c)^2 + h := by
  obtain ⟨a, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hline
  have hv0 : v ≠ 0 := by
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hb
    obtain ⟨s, hs⟩ := hv x hx
    obtain ⟨t, ht⟩ := hv y hy
    apply hxy
    rw [hs, ht, hz]
    simp
  have hn := norm_ne_zero_iff.mpr hv0
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
  let f : ℝ → ℝ² := fun x => x • u + a
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    show dist (x • u + a) (y • u + a) = _
    rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
  · intro p hp
    obtain ⟨t, ht⟩ := hv p hp
    refine ⟨t * ‖v‖, ?_⟩
    change (t * ‖v‖) • (‖v‖⁻¹ • v) + a = p
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    exact ht.symm
  · intro p hp
    let c := inner ℝ u (p-a)
    have hpos : 0 < dist (f c) p := dist_pos.mpr fun h => hp ⟨c, h⟩
    refine ⟨c, dist (f c) p ^ 2, pow_pos hpos _, ?_⟩
    have formula (t : ℝ) : dist (f t) p ^ 2 = t^2 - 2*t*c + ‖p-a‖^2 := by
      have hs : f t - p = t • u - (p-a) := by
        change t • u + a - p = _
        abel
      rw [dist_eq_norm, hs, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        hu, mul_one, sq_abs, real_inner_smul_left]
      dsimp [c]
      ring
    intro x
    rw [formula x, formula c]
    ring

/-- Off the line the distance function contracts strictly. It is injective
on each side of the foot of the perpendicular. -/
private lemma distance_properties (u : ℝ → ℝ) (c h : ℝ) (hh : 0 < h)
    (hu : ∀ t, 0 ≤ u t) (hf : ∀ t, u t ^ 2 = (t-c)^2 + h) :
    (∀ x y, x ≠ y → |u x - u y| < |x-y|) ∧
    ∀ x y, ((x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y)) → u x = u y → x = y := by
  have hlt (x : ℝ) : |x - c| < u x := by
    by_contra! h
    have hh' := pow_le_pow_left₀ (hu x) h 2
    rw [sq_abs, hf x] at hh'
    linarith
  constructor
  · intro x y hxy
    have hsum : |(x-c) + (y-c)| < u x + u y :=
      lt_of_le_of_lt (abs_add_le _ _) (add_lt_add (hlt x) (hlt y))
    have hmul : |u x-u y| * (u x + u y) < |x-y| * (u x + u y) := by
      calc
        _ = |(u x-u y) * (u x+u y)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (hu x) (hu y))]
        _ = |(x-y) * ((x-c) + (y-c))| := by
          congr 1
          linarith only [hf x, hf y]
        _ < _ := by
          rw [abs_mul]
          exact mul_lt_mul_of_pos_left hsum (abs_pos.mpr (sub_ne_zero.mpr hxy))
    exact lt_of_mul_lt_mul_right hmul (add_nonneg (hu x) (hu y))
  · intro x y hs he
    have hz : (x-y) * ((x-c) + (y-c)) = 0 := by
      have hx := hf x
      rw [he] at hx
      linarith only [hx, hf y]
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · exact sub_eq_zero.mp h₁
    · rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith

end RichLine
end

section
namespace RichLine

open Finset
open scoped Classical

/-- Each distance not already measured from the left endpoint can account
for at most two points, one on each side of the perpendicular. -/
private lemma count_good (S D C : Finset ℝ) (u : ℝ → ℝ) (c : ℝ)
    (hC : C ⊆ D) (hc : C.card = S.card)
    (hu : ∀ x ∈ S, u x ∈ D)
    (hi : ∀ x y, ((x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y)) → u x = u y → x = y) :
    3 * S.card ≤ (S.filter fun x => u x ∈ C).card + 2 * D.card := by
  let G := S.filter fun x => u x ∈ C
  let X := S \ G
  have hb : ∀ x ∈ X, u x ∈ D \ C := by
    intro x hx
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu x hs, fun h => hn (mem_filter.mpr ⟨hs, h⟩)⟩
  have hleft : (X.filter (fun x => x ≤ c)).card ≤ (D \ C).card := by
    refine Finset.card_le_card_of_injOn u (fun x hx => hb x (mem_filter.mp hx).1) ?_
    intro x hx y hy
    exact hi x y (.inl ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)
  have hright : (X.filter (fun x => ¬ x ≤ c)).card ≤ (D \ C).card := by
    refine Finset.card_le_card_of_injOn u (fun x hx => hb x (mem_filter.mp hx).1) ?_
    intro x hx y hy
    exact hi x y (.inr ⟨lt_of_not_ge (mem_filter.mp hx).2, lt_of_not_ge (mem_filter.mp hy).2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun x => x ≤ c)
  have hX : X.card + G.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hD := card_sdiff_add_card_eq_card hC
  change 3 * S.card ≤ G.card + 2 * D.card
  omega

/-- Good points on the same side are separated by two. The difference
of their distances is itself a line distance, and is strictly shorter. -/
private lemma good_subset (S D : Finset ℝ) (u : ℝ → ℝ) (c : ℝ)
    (hs : S.Nonempty) (hD : ∀ x ∈ S, ∀ y ∈ S, |x-y| ∈ D)
    (h0 : 0 ∈ D) (hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x-y|)
    (hu : ∀ x ∈ S, u x ∈ D)
    (hlt : ∀ x y, x ≠ y → |u x - u y| < |x-y|)
    (hi : ∀ x y, ((x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y)) → u x = u y → x = y) :
    ∃ G ⊆ S, 3 * S.card ≤ G.card + 2 * D.card ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ((x ≤ c ∧ y ≤ c) ∨ (c < x ∧ c < y)) → 2 ≤ |x-y| := by
  let a := S.min' hs
  let C := S.image fun t => t - a
  have hc : C.card = S.card :=
    Finset.card_image_of_injective S fun x y h => by
      change x - a = y - a at h
      linarith
  have hC : C ⊆ D := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    have h := hD t ht a (Finset.min'_mem S hs)
    rwa [abs_of_nonneg (sub_nonneg.mpr (Finset.min'_le S t ht))] at h
  refine ⟨S.filter fun x => u x ∈ C, filter_subset _ _, count_good S D C u c hC hc hu hi, ?_⟩
  intro x hx y hy hxy hside
  obtain ⟨hxs, hxc⟩ := mem_filter.mp hx
  obtain ⟨hys, hyc⟩ := mem_filter.mp hy
  have hdelta : |u x - u y| ∈ D := by
    obtain ⟨s, hs', h₁⟩ := mem_image.mp hxc
    obtain ⟨t, ht', h₂⟩ := mem_image.mp hyc
    rw [← h₁, ← h₂, sub_sub_sub_cancel_right]
    exact hD s hs' t ht'
  have hpos : 0 < |u x-u y| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h => hxy (hi x y hside h))
  have hshort := hlt x y hxy
  have h₁ := hsep _ hdelta 0 h0 hpos.ne'
  have h₂ := hsep _ (hD x hxs y hys) _ hdelta hshort.ne'
  rw [sub_zero, abs_of_pos hpos] at h₁
  rw [abs_of_pos (sub_pos.mpr hshort)] at h₂
  linarith

end RichLine
end

section
namespace RichLine

open Finset
open scoped Classical EuclideanGeometry

/-- If the diameter is too small, there are fewer than n distances including zero. -/
private lemma few_distances (A : Finset ℝ²) (n : ℕ) (ha : A.Nonempty)
    (hsep : Erdos100.DistancesSeparated A)
    (hsmall : Metric.diam (A : Set ℝ²) < (n : ℝ) - 1) :
    ∃ D : Finset ℝ, D.card < n ∧ 0 ∈ D ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x-y|) ∧
      ∀ x ∈ D, x ≤ Metric.diam (A : Set ℝ²) := by
  let D := (A ×ˢ A).image fun z => dist z.1 z.2
  have hD (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ∈ D :=
    mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, rfl⟩
  have hrange (x) (hx : x ∈ D) : 0 ≤ x ∧ x ≤ Metric.diam (A : Set ℝ²) := by
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    exact ⟨dist_nonneg, Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq⟩
  have hs : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨r,s⟩, hrs, rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    exact hsep p q r s hp hq hr hs
  refine ⟨D, ?_, ?_, hD, hs, fun x hx => (hrange x hx).2⟩
  · have hb := pack D 1 (Metric.diam (A : Set ℝ²)) zero_le_one Metric.diam_nonneg hs
      (fun x hx y hy => by
        obtain ⟨hx0, hxd⟩ := hrange x hx
        obtain ⟨hy0, hyd⟩ := hrange y hy
        exact abs_le.mpr ⟨by linarith only [hx0, hyd], by linarith only [hy0, hxd]⟩)
    have hlt : (D.card : ℝ) < n := by linarith only [hb, hsmall]
    exact_mod_cast hlt
  · obtain ⟨p,hp⟩ := ha
    simpa only [dist_self] using hD p hp p hp

theorem rich :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      (∃ B ⊆ A, 9 * n ≤ 10 * B.card ∧ Collinear ℝ (B : Set ℝ²)) →
      (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with n hn
  rintro A hA hsep ⟨B,hBA,hsize,hcol⟩
  by_contra! hsmall
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D,hDn,hzero,hdist,hgap,hbound⟩ := few_distances A n ha hsep hsmall
  obtain ⟨f,hf,hB,hquad⟩ := parameterize B (by omega) hcol
  have hi : Function.Injective f := by
    intro x y he
    have h := hf x y
    rw [he, dist_self] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp h.symm)
  let S := A.preimage f hi.injOn
  have hcard : S.card = (A.filter fun p => p ∈ Set.range f).card :=
    Finset.card_preimage A f hi.injOn
  have hBS : B.card ≤ S.card := by
    rw [hcard]
    exact card_le_card fun p hp => mem_filter.mpr ⟨hBA hp, hB p hp⟩
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : ∀ x ∈ S, f x ∈ A := fun _ hx => mem_preimage.mp hx
  have hD : ∀ x ∈ S, ∀ y ∈ S, |x-y| ∈ D := by
    intro x hx y hy
    rw [← hf]
    exact hdist _ (hmem x hx) _ (hmem y hy)
  have hoff : ∃ p ∈ A, p ∉ Set.range f := by
    by_contra! hall
    rw [filter_true_of_mem hall, hA] at hcard
    have hp := pack S 1 (Metric.diam (A : Set ℝ²)) zero_le_one Metric.diam_nonneg
      (fun x hx y hy hxy => by
        have h := hgap _ (hD x hx y hy) 0 hzero (abs_pos.mpr (sub_ne_zero.mpr hxy)).ne'
        simpa only [sub_zero, abs_abs] using h)
      (fun x hx y hy => hbound _ (hD x hx y hy))
    rw [hcard] at hp
    linarith only [hp, hsmall]
  obtain ⟨p, hp, hoff⟩ := hoff
  obtain ⟨c,h,hh,hq⟩ := hquad p hoff
  let u := fun x => dist (f x) p
  obtain ⟨hlt,hinj⟩ := distance_properties u c h hh (fun _ => dist_nonneg) hq
  obtain ⟨G,hGS,hcount,hgood⟩ := good_subset S D u c hs hD hzero hgap
    (fun x hx => hdist _ (hmem x hx) p hp) hlt hinj
  have hpck := pack_sides G c (Metric.diam (A : Set ℝ²)) Metric.diam_nonneg hgood
    (fun x hx y hy => hbound _ (hD x (hGS hx) y (hGS hy)))
  have hb : n + 3 ≤ 2 * G.card := by omega
  have hb' : (n : ℝ) + 3 ≤ 2 * G.card := by exact_mod_cast hb
  linarith only [hpck, hb', hsmall]

end RichLine
end
theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1.H2 := by
  exact RichLine.rich
