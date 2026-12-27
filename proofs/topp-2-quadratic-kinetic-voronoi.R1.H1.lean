-- Credit: @bigdegenenergy
-- Credit: @longvvy
import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1

open OMA.S_topp_2_quadratic_kinetic_voronoi
open Set Filter Topology

namespace KineticBisectors

noncomputable section

variable {n : ℕ}

def gap (x a b : Pt) : ℝ := dist x b ^ 2 - dist x a ^ 2

lemma gap_zero {x a b : Pt} : gap x a b = 0 ↔ dist x b = dist x a := by
  rw [gap, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

lemma gap_pos {x a b : Pt} : 0 < gap x a b ↔ dist x a < dist x b := by
  rw [gap, sub_pos, sq_lt_sq₀ dist_nonneg dist_nonneg]

lemma d2 (x a : Pt) : dist x a ^ 2 = (x 0 - a 0)^2 + (x 1 - a 1)^2 := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

def normal (a b : Pt) : Pt := !₂[a 1 - b 1, b 0 - a 0]

def mid (a b : Pt) : Pt := (1/2 : ℝ) • (a + b)

def bis (a b : Pt) (u : ℝ) : Pt := mid a b + u • normal a b

lemma normal_ne {a b : Pt} (h : a ≠ b) : normal a b ≠ 0 := by
  intro e
  have e0 := congrArg (fun p : Pt => p 0) e
  have e1 := congrArg (fun p : Pt => p 1) e
  simp [normal] at e0 e1
  exact h (by ext l; fin_cases l <;> simp [sub_eq_zero.mp e0, sub_eq_zero.mp e1])

lemma shift_gap (x a b c : Pt) (u : ℝ) :
    gap (x + u • normal a b) a c = gap x a c - u * (2 * orient a b c) := by
  simp [gap, d2, normal, orient]
  ring

lemma bis_gap (a b c : Pt) (u : ℝ) :
    gap (bis a b u) a c = gap (mid a b) a c - u * (2 * orient a b c) :=
  shift_gap _ _ _ _ _

lemma bis_zero (a b : Pt) (u : ℝ) : gap (bis a b u) a b = 0 := by
  rw [bis_gap]
  simp [gap, d2, mid, orient]
  ring

lemma swap (a b c : Pt) : orient b a c = -orient a b c := by
  unfold orient
  ring


lemma on_bis {x a b : Pt} (h : a ≠ b) (e : gap x a b = 0) :
    ∃ u, x = bis a b u := by
  have eq : (x 0 - mid a b 0) * (b 0 - a 0) +
      (x 1 - mid a b 1) * (b 1 - a 1) = 0 := by
    simp [gap, d2, mid] at e ⊢
    linear_combination -e / 2
  by_cases hn : b 0 - a 0 = 0
  · have hv : a 1 - b 1 ≠ 0 := by
      intro hv
      apply h
      ext l
      fin_cases l <;> simp [sub_eq_zero.mp hn, sub_eq_zero.mp hv]
    have he := (mul_eq_zero.mp (by simpa [hn] using eq :
        (x 1 - mid a b 1) * (b 1 - a 1) = 0)).resolve_right (sub_ne_zero.mpr (sub_ne_zero.mp hv).symm)
    refine ⟨(x 0 - mid a b 0) / (a 1 - b 1), ?_⟩
    ext l
    fin_cases l <;> simp [bis, normal, hn, div_mul_cancel₀ _ hv]
    linarith
  · refine ⟨(x 1 - mid a b 1) / (b 0 - a 0), ?_⟩
    ext l
    fin_cases l <;> simp [bis, normal, div_mul_cancel₀ _ hn]
    field_simp
    linear_combination eq

def center (a b c : Pt) : Pt :=
  bis a b (gap (mid a b) a c / (2 * orient a b c))

lemma center_left (a b c : Pt) : gap (center a b c) a b = 0 := bis_zero _ _ _

lemma center_right {a b c : Pt} (ho : orient a b c ≠ 0) :
    gap (center a b c) a c = 0 := by
  rw [center, bis_gap, div_mul_cancel₀ _ (by exact mul_ne_zero two_ne_zero ho), sub_self]

lemma center_unique {x a b c : Pt} (hab : a ≠ b) (ho : orient a b c ≠ 0)
    (eb : gap x a b = 0) (ec : gap x a c = 0) : x = center a b c := by
  obtain ⟨u, rfl⟩ := on_bis hab eb
  rw [bis_gap] at ec
  exact congrArg (bis a b) ((eq_div_iff (mul_ne_zero two_ne_zero ho)).mpr
    (sub_eq_zero.mp ec).symm)

def Near (P : Fin n → Pt) (i : Fin n) (x : Pt) : Prop :=
  ∀ k, 0 ≤ gap x (P i) (P k)

def Triple (i j k : Fin n) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

def Clean (P : Fin n → Pt) : Prop :=
  ∀ i j k, Triple i j k → ∀ x, Near P i x →
    gap x (P i) (P j) = 0 → gap x (P i) (P k) = 0 →
    ∀ l, l ≠ i → l ≠ j → l ≠ k → 0 < gap x (P i) (P l)

structure Regular (P : Fin n → Pt) : Prop where
  inj : Function.Injective P
  flat : ∀ i j k, Triple i j k → orient (P i) (P j) (P k) ≠ 0
  clean : Clean P

def RaySide (P : Fin n → Pt) (i j : Fin n) : Prop :=
  ∀ k, k ≠ i → k ≠ j → orient (P i) (P j) (P k) < 0

def Vertex (P : Fin n → Pt) (i j k : Fin n) : Prop :=
  Near P i (center (P i) (P j) (P k))

variable {P : Fin n → Pt} {i j k : Fin n} {x : Pt}

lemma near_swap (hx : Near P i x) (e : gap x (P i) (P j) = 0) : Near P j x := by
  intro k
  unfold gap at e ⊢
  rw [sub_eq_zero.mp e]
  exact hx k

lemma not_side (h : Regular P) (ij : i ≠ j) (hs : ¬ RaySide P i j) :
    ∃ k, 0 < 2 * orient (P i) (P j) (P k) := by
  unfold RaySide at hs
  push Not at hs
  obtain ⟨k, ki, kj, hk⟩ := hs
  exact ⟨k, mul_pos zero_lt_two (lt_of_le_of_ne hk (h.flat i j k ⟨ij, ki.symm, kj.symm⟩).symm)⟩


/-- Follow a line in the closed cell to its first blocking inequality. -/
lemma reach (hx : Near P i x) (j : Fin n) (s : ℝ)
    (hd : ∃ k, 0 < s * (2 * orient (P i) (P j) (P k))) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ k, Triple i j k ∧
      Near P i (x + (t*s) • normal (P i) (P j)) ∧
      gap (x + (t*s) • normal (P i) (P j)) (P i) (P k) = 0 := by
  let b := fun k => s * (2 * orient (P i) (P j) (P k))
  let a := fun k => gap x (P i) (P k)
  let S := Finset.univ.filter fun k => 0 < b k
  have mem (k) : k ∈ S ↔ 0 < b k := by simp [S]
  obtain ⟨l, hl⟩ := hd
  obtain ⟨k, hk, hm⟩ := Finset.exists_min_image S (fun k => a k / b k)
    ⟨l, (mem l).2 hl⟩
  have hb := (mem k).1 hk
  have ht : 0 ≤ a k / b k := div_nonneg (hx k) hb.le
  have tri : Triple i j k := by
    unfold Triple
    refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> subst_vars <;>
      simp [b, orient, mul_comm] at hb
  refine ⟨_, ht, k, tri, ?_, ?_⟩
  · intro m
    rw [shift_gap, mul_assoc, sub_nonneg]
    change a k / b k * b m ≤ a m
    by_cases hp : 0 < b m
    · exact (le_div_iff₀ hp).mp (hm m ((mem m).2 hp))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (hx m)
  · rw [shift_gap, mul_assoc]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (a k) hb.ne').symm

def Hull (P : Fin n → Pt) (i j : Fin n) := RaySide P i j ∨ RaySide P j i

lemma pair_bound (h : Regular P) (ij : i ≠ j) (hs : ¬ Hull P i j) :
    ∃ R : ℝ, ∀ y, Near P i y → gap y (P i) (P j) = 0 → ‖y‖ ≤ R := by
  obtain ⟨k, hk⟩ := not_side h ij (fun e => hs (.inl e))
  obtain ⟨l, hl⟩ := not_side h ij.symm (fun e => hs (.inr e))
  rw [swap] at hl
  have hl' : 2 * orient (P i) (P j) (P l) < 0 := by linarith
  let a := mid (P i) (P j)
  let d := normal (P i) (P j)
  let f := fun k => gap a (P i) (P k) / (2 * orient (P i) (P j) (P k))
  refine ⟨‖a‖ + max (f k) (-(f l)) * ‖d‖, ?_⟩
  intro y hy ey
  obtain ⟨u, rfl⟩ := on_bis (h.inj.ne ij) ey
  have h1 := hy k
  have h2 := hy l
  rw [bis_gap, sub_nonneg] at h1 h2
  have lo : f l ≤ u := (div_le_iff_of_neg hl').mpr h2
  have hi : u ≤ f k := (le_div_iff₀ hk).mpr h1
  have hu : |u| ≤ max (f k) (-(f l)) :=
    abs_le.mpr ⟨neg_le.mpr ((neg_le_neg lo).trans (le_max_right _ _)),
      hi.trans (le_max_left _ _)⟩
  apply (norm_add_le a (u • d)).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (norm_nonneg _))


def Label (P : Fin n → Pt) (s : Finset (Fin n)) (x : Pt) : Prop :=
  ∃ r : ℝ, (∀ i ∈ s, dist x (P i) = r) ∧ ∀ k ∉ s, r < dist x (P k)

def Far (P : Fin n → Pt) (s : Finset (Fin n)) : Prop :=
  ∀ R : ℝ, ∃ x, R < ‖x‖ ∧ Label P s x

variable {s : Finset (Fin n)}

lemma label_iff (hi : i ∈ s) :
    Label P s x ↔ (∀ j ∈ s, gap x (P i) (P j) = 0) ∧
      ∀ l ∉ s, 0 < gap x (P i) (P l) := by
  simp only [gap_zero, gap_pos]
  constructor
  · rintro ⟨r, he, hl⟩
    rw [he i hi]
    exact ⟨he, hl⟩
  · exact fun h => ⟨_, h⟩

lemma label_near (hi : i ∈ s) (hx : Label P s x) : Near P i x := by
  intro k
  obtain ⟨he, hl⟩ := (label_iff hi).mp hx
  by_cases hk : k ∈ s
  · exact (he k hk).ge
  · exact (hl k hk).le

lemma ray_far (h : Regular P) (ij : i ≠ j) (hs : RaySide P i j) :
    Far P {i,j} := by
  intro R
  let a := mid (P i) (P j)
  let d := normal (P i) (P j)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (normal_ne (h.inj.ne ij))
  have ev : ∀ᶠ u : ℝ in atTop, ∀ k, k ∉ ({i,j} : Finset _) →
      0 < gap (bis (P i) (P j) u) (P i) (P k) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k ∈ ({i,j} : Finset _)
    · exact Eventually.of_forall fun _ hh => (hh hk).elim
    have hk' := hk
    simp at hk'
    have ho : 2 * orient (P i) (P j) (P k) < 0 :=
      mul_neg_of_pos_of_neg zero_lt_two (hs k hk'.1 hk'.2)
    filter_upwards [eventually_gt_atTop (gap a (P i) (P k) /
        (2 * orient (P i) (P j) (P k)))] with u hu _
    rw [bis_gap, sub_pos]
    exact (div_lt_iff_of_neg ho).mp hu
  obtain ⟨u, hu, he⟩ := ((eventually_gt_atTop ((R + ‖a‖) / ‖d‖)).and ev).exists
  refine ⟨bis (P i) (P j) u, ?_, (label_iff (i := i) (by simp)).mpr ⟨?_, he⟩⟩
  · have h1 := (div_lt_iff₀ hd).mp hu
    have h2 := norm_sub_norm_le (u • d) (-a)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, add_comm] at h2
    change R < ‖a + u • d‖
    linarith [mul_le_mul_of_nonneg_right (le_abs_self u) hd.le]
  · simp [bis_zero, gap_zero.mpr (show dist (bis (P i) (P j) u) (P i) =
        dist (bis (P i) (P j) u) (P i) from rfl)]

lemma far_pair (h : Regular P) (ij : i ≠ j) : Far P {i,j} ↔ Hull P i j := by
  constructor
  · intro hf
    by_contra e
    obtain ⟨R, hb⟩ := pair_bound h ij e
    obtain ⟨y, hy, he⟩ := hf R
    have hi : i ∈ ({i,j} : Finset _) := by simp
    exact hy.not_ge (hb y (label_near hi he) (((label_iff hi).mp he).1 j (by simp)))
  · rintro (hs | hs)
    · exact ray_far h ij hs
    · rw [Finset.pair_comm]
      exact ray_far h ij.symm hs


lemma vertex_pair (h : Regular P) (tr : Triple i j k) (hv : Vertex P i j k) :
    ∃ y, Label P {i,j} y := by
  let c := center (P i) (P j) (P k)
  let b := fun l => 2 * orient (P i) (P j) (P l)
  have ho := h.flat i j k tr
  have hj : gap c (P i) (P j) = 0 := center_left _ _ _
  have hk : gap c (P i) (P k) = 0 := center_right ho
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l ≠ i → l ≠ j →
      0 < gap (c + (t * -b k) • normal (P i) (P j)) (P i) (P l) := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l = i ∨ l = j
    · exact Eventually.of_forall fun _ li lj => (hl.elim li lj).elim
    by_cases lk : l = k
    · subst l
      filter_upwards [self_mem_nhdsWithin] with t ht _ _
      change 0 < t at ht
      rw [shift_gap, hk, mul_assoc]
      have hn : b k ≠ 0 := mul_ne_zero two_ne_zero ho
      change 0 < 0 - t * (-b k * b k)
      rw [neg_mul, ← sq, mul_neg, sub_neg_eq_add, zero_add]
      exact mul_pos ht (sq_pos_of_ne_zero hn)
    · have hp := h.clean i j k tr c hv hj hk l (not_or.mp hl).1 (not_or.mp hl).2 lk
      have hc : ContinuousAt (fun t : ℝ => gap c (P i) (P l) - (t * -b k) * b l) 0 := by
        fun_prop
      filter_upwards [((continuousAt_const (y := (0 : ℝ))).eventually_lt hc (by simpa using hp)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))] with t ht _ _
      rw [shift_gap]
      exact ht
  obtain ⟨t, ht⟩ := ev.exists
  refine ⟨c + (t * -b k) • normal (P i) (P j), (label_iff (i := i) (by simp)).mpr ⟨?_, ?_⟩⟩
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact gap_zero.mpr rfl
    · rw [shift_gap, hj]
      simp [orient, mul_comm]
  · intro l hl
    simp at hl
    exact ht l hl.1 hl.2

lemma face_pair (h : Regular P) (ij : i ≠ j) :
    (∃ y, Label P {i,j} y) ↔ Hull P i j ∨ ∃ k, Triple i j k ∧ Vertex P i j k := by
  constructor
  · rintro ⟨y, hy⟩
    by_cases hs : Hull P i j
    · exact .inl hs
    obtain ⟨l, hl⟩ := not_side h ij fun e => hs (.inl e)
    have hi : i ∈ ({i,j} : Finset _) := by simp
    have ej := ((label_iff hi).mp hy).1 j (by simp)
    obtain ⟨t, _, k, tr, hn, ek⟩ :=
      reach (label_near hi hy) j 1 ⟨l, by simpa using hl⟩
    have ej' : gap (y + (t * 1) • normal (P i) (P j)) (P i) (P j) = 0 := by
      rw [shift_gap, ej]
      simp [orient, mul_comm]
    rw [center_unique (h.inj.ne ij) (h.flat i j k tr) ej' ek] at hn
    exact .inr ⟨k, tr, hn⟩
  · rintro (hs | ⟨k, tr, hv⟩)
    · obtain ⟨y, _, hy⟩ := (far_pair h ij).mpr hs 0
      exact ⟨y, hy⟩
    · exact vertex_pair h tr hv


lemma face_single (h : Regular P) (i : Fin n) : ∃ y, Label P {i} y := by
  refine ⟨P i, 0, by simp, ?_⟩
  intro k hk
  exact dist_pos.mpr (h.inj.ne (Ne.symm (by simpa using hk)))

lemma interior (h : Regular P) (hx : Near P i x) {R : ℝ} (hr : R < ‖x‖) :
    ∃ y, R < ‖y‖ ∧ Label P {i} y := by
  let f := fun t : ℝ => x + t • (P i - x)
  have hc : ContinuousAt (fun t => ‖f t‖) 0 := by unfold f; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), R < ‖f t‖ :=
    continuousAt_const.eventually_lt hc (by simpa [f] using hr)
  obtain ⟨t, ht, ht', hn⟩ :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ R < ‖f t‖ from
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        (((gt_mem_nhds zero_lt_one).and ev).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨f t, hn, (label_iff (i := i) (by simp)).mpr ⟨by simp [gap], ?_⟩⟩
  intro k hk
  have hp : 0 < gap (P i) (P i) (P k) := by
    rw [gap_pos, dist_self]
    exact dist_pos.mpr (h.inj.ne (Ne.symm (by simpa using hk)))
  have e : gap (f t) (P i) (P k) =
      (1-t) * gap x (P i) (P k) + t * gap (P i) (P i) (P k) := by
    simp only [gap, d2, f, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hx k)) (mul_pos ht hp)

/-- When the bisector has blockers in both directions, go from an interior
point to the cell boundary in whichever direction does not decrease its norm. -/
lemma boundary (h : Regular P) (ij : i ≠ j) (hs : ¬ Hull P i j) (hx : Near P i x) :
    ∃ k, i ≠ k ∧ ∃ y, ‖x‖ ≤ ‖y‖ ∧ Near P i y ∧ gap y (P i) (P k) = 0 := by
  have aux : ∃ s : ℝ, 0 ≤ s * inner ℝ x (normal (P i) (P j)) ∧
      ∃ k, 0 < s * (2 * orient (P i) (P j) (P k)) := by
    rcases le_total 0 (inner ℝ x (normal (P i) (P j))) with e | e
    · obtain ⟨k, hk⟩ := not_side h ij fun f => hs (.inl f)
      exact ⟨1, by simpa using e, k, by simpa using hk⟩
    · obtain ⟨k, hk⟩ := not_side h ij.symm fun f => hs (.inr f)
      rw [swap] at hk
      exact ⟨-1, by linarith, k, by linarith⟩
  obtain ⟨s, he, hd⟩ := aux
  obtain ⟨t, ht, k, tr, hy, ey⟩ := reach hx j s hd
  refine ⟨k, tr.2.1, _, ?_, hy, ey⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
    real_inner_smul_right, mul_assoc t s]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg ht he)))
    (le_add_of_nonneg_right (sq_nonneg _))

lemma far_single (h : Regular P) (ij : i ≠ j) :
    Far P {i} ↔ ∃ k, i ≠ k ∧ Hull P i k := by
  constructor
  · intro hf
    by_contra hs
    push Not at hs
    have hb (k) : ∃ R : ℝ, ∀ y, i ≠ k → Near P i y → gap y (P i) (P k) = 0 → ‖y‖ ≤ R := by
      by_cases ik : i = k
      · exact ⟨0, fun _ he => (he ik).elim⟩
      obtain ⟨R, hh⟩ := pair_bound h ik (hs k ik)
      exact ⟨R, fun y _ => hh y⟩
    choose B hB using hb
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ B ⟨i, Finset.mem_univ _⟩
    obtain ⟨x, hr, hx⟩ := hf (B m)
    obtain ⟨k, ik, y, hy, hn, he⟩ := boundary h ij (hs j ij)
      (label_near (i := i) (by simp) hx)
    exact hr.not_ge (hy.trans ((hB k y ik hn he).trans (hm k (Finset.mem_univ _))))
  · rintro ⟨k, ik, hk⟩ R
    obtain ⟨x, hr, hx⟩ := (far_pair h ik).mpr hk R
    exact interior h (label_near (i := i) (by simp) hx) hr


lemma many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (hx : Label P s x) :
    x = center (P i) (P j) (P k) ∧ s = {i,j,k} := by
  have he := ((label_iff hi).mp hx).1
  refine ⟨center_unique (h.inj.ne tr.1) (h.flat i j k tr) (he j hj) (he k hk), ?_⟩
  ext l
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hl
    by_contra e
    push Not at e
    exact (h.clean i j k tr x (label_near hi hx) (he j hj) (he k hk)
      l e.1 e.2.1 e.2.2).ne' (he l hl)
  · rintro (rfl | rfl | rfl) <;> assumption

lemma face_many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) :
    (∃ y, Label P s y) ↔ s = {i,j,k} ∧ Vertex P i j k := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨rfl, hs⟩ := many h tr hi hj hk hy
    exact ⟨hs, label_near hi hy⟩
  · rintro ⟨rfl, hv⟩
    have ej := center_left (P i) (P j) (P k)
    have ek := center_right (h.flat i j k tr)
    refine ⟨center (P i) (P j) (P k), (label_iff hi).mpr ⟨?_, ?_⟩⟩
    · simp [ej, ek, gap_zero.mpr (show dist (center (P i) (P j) (P k)) (P i) =
          dist (center (P i) (P j) (P k)) (P i) from rfl)]
    · intro l hl
      simp at hl
      exact h.clean i j k tr _ hv ej ek l hl.1 hl.2.1 hl.2.2

lemma bounded_many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) : ¬ Far P s := by
  intro hf
  obtain ⟨x, hx, he⟩ := hf ‖center (P i) (P j) (P k)‖
  exact hx.ne (congrArg norm (many h tr hi hj hk he).1.symm)

variable {Q : Fin n → Pt}

lemma transfer (h : Regular P) (g : Regular Q)
    (side : ∀ i j, i ≠ j → (Hull P i j ↔ Hull Q i j))
    (vert : ∀ i j k, Triple i j k → (Vertex P i j k ↔ Vertex Q i j k))
    (hs : s.Nonempty) :
    ((∃ y, Label P s y) ↔ ∃ y, Label Q s y) ∧ (Far P s ↔ Far Q s) := by
  obtain ⟨i, hi⟩ := hs
  by_cases ex : ∃ j ∈ s, i ≠ j
  · obtain ⟨j, hj, ij⟩ := ex
    by_cases ex : ∃ k ∈ s, i ≠ k ∧ j ≠ k
    · obtain ⟨k, hk, ik, jk⟩ := ex
      have tr : Triple i j k := ⟨ij, ik, jk⟩
      rw [face_many h tr hi hj hk, face_many g tr hi hj hk, vert i j k tr,
        iff_of_false (bounded_many h tr hi hj hk) (bounded_many g tr hi hj hk)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have es : s = {i,j} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hk => by
          by_contra e
          exact ex ⟨k, hk, Ne.symm (not_or.mp e).1, Ne.symm (not_or.mp e).2⟩,
          by rintro (rfl | rfl) <;> assumption⟩
      rw [es, face_pair h ij, face_pair g ij, far_pair h ij, far_pair g ij, side i j ij]
      exact ⟨or_congr Iff.rfl (exists_congr fun k =>
        and_congr_right (vert i j k)), Iff.rfl⟩
  · have es : s = {i} := by
      ext k
      rw [Finset.mem_singleton]
      exact ⟨fun hk => Classical.byContradiction fun e => ex ⟨k, hk, Ne.symm e⟩, by rintro rfl; exact hi⟩
    rw [es]
    refine ⟨iff_of_true (face_single h i) (face_single g i), ?_⟩
    by_cases exj : ∃ j, i ≠ j
    · obtain ⟨j, ij⟩ := exj
      rw [far_single h ij, far_single g ij]
      exact exists_congr fun k => and_congr_right (side i k)
    · have all (A : Fin n → Pt) (x : Pt) : Label A {i} x := by
        refine ⟨dist x (A i), by simp, ?_⟩
        intro k hk
        exact (exj ⟨k, Ne.symm (by simpa using hk)⟩).elim
      simp only [Far, all]


def frame (M : Motion n) (t : ℝ) (i : Fin n) : Pt := M.pos i t

variable {M : Motion n} {t : ℝ}

lemma frame_cont (M : Motion n) (i : Fin n) : Continuous (fun u => frame M u i) := by
  unfold frame Motion.pos
  fun_prop

lemma ori_cont (M : Motion n) (i j k : Fin n) :
    Continuous (fun u => orient (frame M u i) (frame M u j) (frame M u k)) := by
  unfold orient frame Motion.pos
  fun_prop

lemma center_cont (ho : orient (frame M t i) (frame M t j) (frame M t k) ≠ 0) :
    ContinuousAt (fun u => center (frame M u i) (frame M u j) (frame M u k)) t := by
  have hn : Continuous (fun u => normal (frame M u i) (frame M u j)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun u =>
      (normal (frame M u i) (frame M u j)).ofLp) ?_
    apply continuous_pi
    intro l
    fin_cases l <;> simp [normal, frame, Motion.pos] <;> fun_prop
  have ha := frame_cont M i
  have hb := frame_cont M j
  have hc := frame_cont M k
  have hm : Continuous (fun u => mid (frame M u i) (frame M u j)) :=
    (continuous_const (y := (1/2 : ℝ))).smul (ha.add hb)
  have hg : Continuous (fun u => gap (mid (frame M u i) (frame M u j))
      (frame M u i) (frame M u k)) :=
    ((hm.dist hc).pow 2).sub ((hm.dist ha).pow 2)
  exact hm.continuousAt.add ((hg.continuousAt.div
    (continuousAt_const.mul (ori_cont M i j k).continuousAt)
    (mul_ne_zero two_ne_zero ho)).smul hn.continuousAt)

def Preserved (P Q : Fin n → Pt) (i j k : Fin n) : Prop :=
  orient (Q i) (Q j) (Q k) ≠ 0 ∧
  (orient (P i) (P j) (P k) < 0 ↔ orient (Q i) (Q j) (Q k) < 0) ∧
  (Vertex P i j k ↔ Vertex Q i j k) ∧
  (Vertex Q i j k → ∀ l, l ≠ i → l ≠ j → l ≠ k →
    0 < gap (center (Q i) (Q j) (Q k)) (Q i) (Q l))

/-- At a regular time, a triple either has a strict empty circle or
there is a site strictly inside its circle. Both tests persist locally. -/
lemma persist (h : Regular (frame M t)) (tr : Triple i j k) :
    ∀ᶠ u in 𝓝 t, Preserved (frame M t) (frame M u) i j k := by
  let o := fun u => orient (frame M u i) (frame M u j) (frame M u k)
  let c := fun u => center (frame M u i) (frame M u j) (frame M u k)
  let g := fun l u => gap (c u) (frame M u i) (frame M u l)
  have ho : o t ≠ 0 := h.flat i j k tr
  have hc : ContinuousAt c t := center_cont ho
  have hg (l) : ContinuousAt (g l) t :=
    ((hc.dist (frame_cont M l).continuousAt).pow 2).sub
      ((hc.dist (frame_cont M i).continuousAt).pow 2)
  have co : ContinuousAt o t := (ori_cont M i j k).continuousAt
  have es : ∀ᶠ u in 𝓝 t, o u ≠ 0 ∧ (o t < 0 ↔ o u < 0) := by
    rcases ho.lt_or_gt with e | e
    · filter_upwards [co.eventually_lt continuousAt_const e] with u hu
      exact ⟨hu.ne, iff_of_true e hu⟩
    · filter_upwards [continuousAt_const.eventually_lt co e] with u hu
      exact ⟨hu.ne', iff_of_false e.not_gt hu.not_gt⟩
  by_cases hv : Vertex (frame M t) i j k
  · have ep : ∀ᶠ u in 𝓝 t, ∀ l, l ≠ i → l ≠ j → l ≠ k → 0 < g l u := by
      refine eventually_all.mpr fun l => ?_
      by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
      · have hp : 0 < g l t := h.clean i j k tr (c t) hv (center_left _ _ _)
          (center_right ho) l hl.1 hl.2.1 hl.2.2
        filter_upwards [continuousAt_const.eventually_lt (hg l) hp] with u hu _ _ _
        exact hu
      · exact Eventually.of_forall fun _ li lj lk => (hl ⟨li, lj, lk⟩).elim
    filter_upwards [es, ep] with u hu hp
    refine ⟨hu.1, hu.2, iff_of_true hv ?_, fun _ => hp⟩
    intro l
    by_cases li : l = i
    · subst l; exact (gap_zero.mpr rfl).ge
    by_cases lj : l = j
    · subst l; exact (center_left _ _ _).ge
    by_cases lk : l = k
    · subst l; exact (center_right hu.1).ge
    exact (hp l li lj lk).le
  · have en : ¬ ∀ l, 0 ≤ g l t := hv
    push Not at en
    obtain ⟨l, hl⟩ := en
    filter_upwards [es, (hg l).eventually_lt continuousAt_const hl] with u hu he
    have bad : ¬ Vertex (frame M u) i j k := fun v => he.not_ge (v l)
    exact ⟨hu.1, hu.2, iff_of_false hv bad, fun v => (bad v).elim⟩


lemma frame_inj (hm : Generic M) (t : ℝ) : Function.Injective (frame M t) :=
  fun i j he => Classical.byContradiction fun h => hm.1 t i j h he

lemma stable (hm : Generic M) (h : Regular (frame M t)) :
    ∀ᶠ u in 𝓝 t, combType M t = combType M u := by
  have ev : ∀ᶠ u in 𝓝 t, ∀ i j k, Triple i j k →
      Preserved (frame M t) (frame M u) i j k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    by_cases tr : Triple i j k
    · filter_upwards [persist h tr] with u hu _
      exact hu
    exact Eventually.of_forall fun _ e => (tr e).elim
  filter_upwards [ev] with u hu
  have g : Regular (frame M u) := by
    refine ⟨frame_inj hm u, fun i j k tr => (hu i j k tr).1, ?_⟩
    intro i j k tr y hy ej ek
    have hh := hu i j k tr
    rw [center_unique ((frame_inj hm u).ne tr.1) hh.1 ej ek] at hy ⊢
    exact hh.2.2.2 hy
  have rs (i j) (ij : i ≠ j) : RaySide (frame M t) i j ↔ RaySide (frame M u) i j :=
    forall_congr' fun k => forall_congr' fun ki => forall_congr' fun kj =>
      (hu i j k ⟨ij, ki.symm, kj.symm⟩).2.1
  have aux := fun (s : Finset (Fin n)) (hs : s.Nonempty) =>
    transfer h g (fun i j ij => or_congr (rs i j ij) (rs j i ij.symm))
      (fun i j k tr => (hu i j k tr).2.2.1) hs
  apply Prod.ext
  · exact funext fun s => propext (and_congr_right fun hs => (aux s hs).1)
  · exact funext fun s => propext (and_congr_right fun hs => (aux s hs).2)

lemma irregular (hm : Generic M) (hc : IsChange M t) : ¬ Regular (frame M t) := by
  intro h
  obtain ⟨ε, he, A, B, hn, ha, hb⟩ := hc
  obtain ⟨δ, hd, hs⟩ := Metric.eventually_nhds_iff.mp (stable hm h)
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min he hd)
  have re : r < ε := (half_lt_self (lt_min he hd)).trans_le (min_le_left _ _)
  have rd : r < δ := (half_lt_self (lt_min he hd)).trans_le (min_le_right _ _)
  have l := hs (y := t - r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have u := hs (y := t + r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [ha (t - r) ⟨by linarith, by linarith⟩] at l
  rw [hb (t + r) ⟨by linarith, by linarith⟩] at u
  exact hn (l.symm.trans u)


/-! Counting in the translating frame. Orient each static pair so that
the third site cuts out the upper endpoint of the bisector interval. -/

variable {w : Pt}

def Solo (M : Motion n) (w : Pt) : Prop :=
  ∀ i j, M.v i ≠ w → M.v j ≠ w → i = j

def rel (M : Motion n) (w : Pt) (t : ℝ) (i : Fin n) : Pt :=
  frame M t i - t • w

lemma rel_eq (M : Motion n) (w : Pt) (t : ℝ) (i : Fin n) :
    rel M w t i = M.a i + t • (M.v i - w) := by
  unfold rel frame Motion.pos
  rw [smul_sub, add_sub_assoc]

lemma still (hi : M.v i = w) (t : ℝ) : rel M w t i = M.a i := by
  simp [rel_eq, hi]

lemma rel_gap (x : Pt) (M : Motion n) (w : Pt) (t : ℝ) (i j : Fin n) :
    gap (x - t • w) (rel M w t i) (rel M w t j) = gap x (frame M t i) (frame M t j) := by
  simp [gap, rel]

lemma orient_rel (M : Motion n) (w : Pt) (t : ℝ) (i j k : Fin n) :
    orient (frame M t i) (frame M t j) (frame M t k) =
      orient (rel M w t i) (rel M w t j) (rel M w t k) := by
  simp [orient, rel]

lemma not_identical {f : ℝ → ℝ} (h : Crosses f) (e : ∀ t, f t = 0) : False := by
  obtain ⟨δ, hd, he⟩ := h 0 (e 0)
  have hn := he (-δ/2) ⟨by linarith, by linarith⟩ (δ/2) ⟨by linarith, by linarith⟩
  simp [e] at hn

lemma static_flat (hm : Generic M) (tr : Triple i j k)
    (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w) :
    orient (M.a i) (M.a j) (M.a k) ≠ 0 := by
  intro e
  apply not_identical (hm.2.1 i j k tr.1 tr.2.1 tr.2.2)
  intro u
  change orient (frame M u i) (frame M u j) (frame M u k) = 0
  rw [orient_rel M w, still hi, still hj, still hk, e]

lemma circle_det {a b c d z : Pt}
    (ha : dist z a = dist z d) (hb : dist z b = dist z d) (hc : dist z c = dist z d) :
    incircle a b c d = 0 := by
  have aux (p : Pt) (hp : dist z p = dist z d) :
      (p 0 - d 0)^2 + (p 1 - d 1)^2 =
        (p 0 - d 0) * (2 * (z 0 - d 0)) + (p 1 - d 1) * (2 * (z 1 - d 1)) := by
    have e := congrArg (fun r : ℝ => r ^ 2) hp
    simp only [d2] at e
    linear_combination e
  unfold incircle
  rw [aux a ha, aux b hb, aux c hc]
  simp [Matrix.det_fin_three]
  ring

lemma static_circle {l : Fin n} (hm : Generic M) (tr : Triple i j k)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k)
    (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w) (hl : M.v l = w)
    (ej : gap x (M.a i) (M.a j) = 0) (ek : gap x (M.a i) (M.a k) = 0)
    (el : gap x (M.a i) (M.a l) = 0) : False := by
  apply not_identical (hm.2.2.1 j k l i tr.2.2 lj.symm tr.1.symm lk.symm tr.2.1.symm li)
  intro u
  change incircle (frame M u j) (frame M u k) (frame M u l) (frame M u i) = 0
  have aux (m) (h : M.v m = w) (e : gap x (M.a i) (M.a m) = 0) :
      dist (x + u • w) (frame M u m) = dist (x + u • w) (frame M u i) := by
    simpa [frame, Motion.pos, hi, h] using gap_zero.mp e
  exact circle_det (aux j hj ej) (aux k hk ek) (aux l hl el)


def LineTimes (M : Motion n) (w : Pt) (i j : Fin n) : Set ℝ :=
  {t | M.v i = w ∧ M.v j = w ∧ ∃ m, M.v m ≠ w ∧ Triple i j m ∧
    orient (M.a i) (M.a j) (rel M w t m) = 0}

lemma line_bound (hm : Generic M) (hs : Solo M w) (i j : Fin n) :
    (LineTimes M w i j).encard ≤ 1 := by
  rw [Set.encard_le_one_iff_subsingleton]
  rintro t ⟨hi, hj, m, hm', tr, et⟩ u ⟨_, _, l, hl, _, eu⟩
  have eml := hs m l hm' hl
  subst l
  by_contra htu
  let F := fun s => orient (M.a i) (M.a j) (rel M w s m)
  have lin (s : ℝ) : (t - u) * F s = (s - u) * F t + (t - s) * F u := by
    simp [F, orient, rel_eq]
    ring
  apply not_identical (hm.2.1 i j m tr.1 tr.2.1 tr.2.2)
  intro s
  change orient (frame M s i) (frame M s j) (frame M s m) = 0
  rw [orient_rel M w, still hi, still hj]
  apply (mul_eq_zero.mp (show (t - u) * F s = 0 from ?_)).resolve_left (sub_ne_zero.mpr htu)
  rw [lin, show F t = 0 from et, show F u = 0 from eu]
  ring

structure Pole (M : Motion n) (w : Pt) (i j : Fin n) (x : Pt) : Prop where
  ij : i ≠ j
  edge : gap x (M.a i) (M.a j) = 0
  empty : ∀ l, M.v l = w → 0 ≤ gap x (M.a i) (M.a l)
  stop : ∃ k, M.v k = w ∧ 0 < orient (M.a i) (M.a j) (M.a k) ∧ gap x (M.a i) (M.a k) = 0

lemma pole_max (h : Pole M w i j x) {u v : ℝ}
    (e : x = bis (M.a i) (M.a j) u)
    (g : Pole M w i j (bis (M.a i) (M.a j) v)) : v ≤ u := by
  obtain ⟨k, hk, ho, he⟩ := h.stop
  have hp := g.empty k hk
  rw [e, bis_gap] at he
  rw [bis_gap] at hp
  apply le_of_mul_le_mul_right _ (mul_pos zero_lt_two ho)
  linarith

lemma pole_unique (hm : Generic M) {y : Pt} (h : Pole M w i j x) (g : Pole M w i j y) :
    x = y := by
  have ne : M.a i ≠ M.a j := by simpa [Motion.pos] using hm.1 0 i j h.ij
  obtain ⟨u, rfl⟩ := on_bis ne h.edge
  obtain ⟨v, rfl⟩ := on_bis ne g.edge
  rw [le_antisymm (pole_max g rfl h) (pole_max h rfl g)]

def CircleTimes (M : Motion n) (w : Pt) (i j : Fin n) : Set ℝ :=
  {t | ∃ x, Pole M w i j x ∧ ∃ m, M.v m ≠ w ∧ gap x (M.a i) (rel M w t m) = 0}

lemma plane_quadratic (a d x : Pt) (t : ℝ) :
    dist x (a + t • d) ^ 2 = ‖a - x‖ ^ 2 + t * (2 * inner ℝ (a - x) d) + t^2 * ‖d‖^2 := by
  rw [dist_comm, dist_eq_norm, add_sub_right_comm, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma two_bound (S : Set ℝ)
    (h : ∀ t ∈ S, ∀ u ∈ S, ∀ v ∈ S, t ≠ u → t ≠ v → u = v) : S.encard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with he | ⟨t, ht⟩
  · simp [he]
  have hb : (S \ {t}).encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr fun u hu v hv =>
    h t ht u hu.1 v hv.1 (fun e => hu.2 e.symm) (fun e => hv.2 e.symm)
  calc
    S.encard ≤ ((S \ {t}) ∪ {t}).encard := Set.encard_mono (by intro u hu; by_cases e : u = t <;> simp [e, hu])
    _ ≤ (S \ {t}).encard + ({t} : Set ℝ).encard := Set.encard_union_le _ _
    _ ≤ 2 := by rw [Set.encard_singleton]; exact (add_le_add hb (le_refl 1)).trans (by norm_num)

lemma quadratic_roots {a b c t u v : ℝ} (hc : c ≠ 0)
    (ht : a + t*b + t^2*c = 0) (hu : a + u*b + u^2*c = 0)
    (hv : a + v*b + v^2*c = 0) (htu : t ≠ u) (htv : t ≠ v) : u = v := by
  have aux (s : ℝ) (hs : a + s*b + s^2*c = 0) (ne : t ≠ s) : b + (t+s)*c = 0 := by
    apply (mul_eq_zero.mp (show (t-s)*(b+(t+s)*c) = 0 from ?_)).resolve_left (sub_ne_zero.mpr ne)
    linear_combination ht - hs
  apply mul_right_cancel₀ hc
  linear_combination aux u hu htu - aux v hv htv

lemma circle_bound (hm : Generic M) (hs : Solo M w) (i j : Fin n) :
    (CircleTimes M w i j).encard ≤ 2 := by
  apply two_bound
  rintro t ⟨x, hx, m, em, et⟩ u hu v hv htu htv
  let d := M.v m - w
  have aux (s : ℝ) (e : s ∈ CircleTimes M w i j) :
      (‖M.a m - x‖ ^ 2 - dist x (M.a i) ^ 2) + s * (2 * inner ℝ (M.a m - x) d) +
      s^2 * ‖d‖^2 = 0 := by
    obtain ⟨y, hy, l, el, es⟩ := e
    have exy := pole_unique hm hx hy
    subst y
    have eml := hs m l em el
    subst l
    rw [gap, rel_eq, plane_quadratic] at es
    unfold d
    linarith
  have hd : ‖d‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr em))
  exact quadratic_roots hd (aux t ⟨x, hx, m, em, et⟩) (aux u hu) (aux v hv) htu htv


def Avoid (M : Motion n) (w : Pt) (t : ℝ) : Prop :=
  ∀ i j, t ∉ LineTimes M w i j ∪ CircleTimes M w i j

lemma Solo.fixed (hs : Solo M w) (hi : M.v i ≠ w) (ij : i ≠ j) : M.v j = w :=
  Classical.byContradiction fun hj => ij (hs i j hi hj)

lemma cyc (a b c : Pt) : orient b c a = orient a b c := by
  unfold orient
  ring

lemma avoid_flat (hm : Generic M) (hs : Solo M w) (ht : Avoid M w t) (tr : Triple i j k) :
    orient (frame M t i) (frame M t j) (frame M t k) ≠ 0 := by
  rw [orient_rel M w]
  intro he
  obtain ⟨ij, ik, jk⟩ := tr
  by_cases hi : M.v i = w
  · by_cases hj : M.v j = w
    · rw [still hi, still hj] at he
      by_cases hk : M.v k = w
      · rw [still hk] at he
        exact static_flat hm ⟨ij, ik, jk⟩ hi hj hk he
      exact ht i j (.inl ⟨hi, hj, k, hk, ⟨ij, ik, jk⟩, he⟩)
    have hk := hs.fixed hj jk
    rw [still hi, still hk] at he
    exact ht k i (.inl ⟨hk, hi, j, hj, ⟨ik.symm, jk.symm, ij⟩, (cyc _ _ _).symm.trans he⟩)
  have hj := hs.fixed hi ij
  have hk := hs.fixed hi ik
  rw [still hj, still hk] at he
  exact ht j k (.inl ⟨hj, hk, i, hi, ⟨jk, ij.symm, ik.symm⟩, (cyc _ _ _).trans he⟩)

lemma avoid_circle (hm : Generic M) (ht : Avoid M w t) {m : Fin n} {r : ℝ}
    (tr : Triple i j k) (hi : M.v i = w) (hj : M.v j = w) (hk : M.v k = w)
    (em : M.v m ≠ w) (hn : ∀ l, r ≤ dist x (rel M w t l) ^ 2)
    (ei : dist x (rel M w t i) ^ 2 = r) (ej : dist x (rel M w t j) ^ 2 = r)
    (ek : dist x (rel M w t k) ^ 2 = r) (ev : dist x (rel M w t m) ^ 2 = r) : False := by
  rw [still hi] at ei
  rw [still hj] at ej
  rw [still hk] at ek
  have low (l) (hl : M.v l = w) : r ≤ dist x (M.a l) ^ 2 := by
    rw [← still hl t]
    exact hn l
  rcases (static_flat hm tr hi hj hk).lt_or_gt with ho | ho
  · apply ht j i
    refine .inr ⟨x, ⟨tr.1.symm, ?_, ?_, k, hk, ?_, ?_⟩, m, em, ?_⟩
    · rw [gap, ej, ei, sub_self]
    · intro l hl
      rw [gap, ej, sub_nonneg]
      exact low l hl
    · rw [swap]
      exact neg_pos.mpr ho
    · rw [gap, ej, ek, sub_self]
    · rw [gap, ej, ev, sub_self]
  · apply ht i j
    refine .inr ⟨x, ⟨tr.1, ?_, ?_, k, hk, ho, ?_⟩, m, em, ?_⟩
    · rw [gap, ei, ej, sub_self]
    · intro l hl
      rw [gap, ei, sub_nonneg]
      exact low l hl
    · rw [gap, ei, ek, sub_self]
    · rw [gap, ei, ev, sub_self]

lemma avoid_clean (hm : Generic M) (hs : Solo M w) (ht : Avoid M w t) :
    Clean (frame M t) := by
  intro i j k tr y hy ej ek l li lj lk
  apply lt_of_le_of_ne (hy l)
  intro el
  let x := y - t • w
  let r := dist x (rel M w t i) ^ 2
  have hn (a) : r ≤ dist x (rel M w t a) ^ 2 := by
    apply sub_nonneg.mp
    change 0 ≤ gap (y - t • w) (rel M w t i) (rel M w t a)
    rw [rel_gap]
    exact hy a
  have eq (a) (e : gap y (frame M t i) (frame M t a) = 0) :
      dist x (rel M w t a) ^ 2 = r := by
    apply sub_eq_zero.mp
    change gap (y - t • w) (rel M w t i) (rel M w t a) = 0
    rw [rel_gap, e]
  have ei : dist x (rel M w t i) ^ 2 = r := rfl
  have bj := eq j ej
  have bk := eq k ek
  have bl := eq l el.symm
  by_cases hi : M.v i = w
  · by_cases hj : M.v j = w
    · by_cases hk : M.v k = w
      · by_cases hl : M.v l = w
        · rw [still hi] at ei
          rw [still hj] at bj
          rw [still hk] at bk
          rw [still hl] at bl
          exact static_circle (x := x) hm tr li lj lk hi hj hk hl
            (sub_eq_zero.mpr (bj.trans ei.symm)) (sub_eq_zero.mpr (bk.trans ei.symm))
            (sub_eq_zero.mpr (bl.trans ei.symm))
        exact avoid_circle hm ht tr hi hj hk hl hn ei bj bk bl
      exact avoid_circle hm ht ⟨tr.1, li.symm, lj.symm⟩ hi hj
        (hs.fixed hk lk.symm) hk hn ei bj bl bk
    exact avoid_circle hm ht ⟨tr.2.1, li.symm, lk.symm⟩ hi (hs.fixed hj tr.2.2)
      (hs.fixed hj lj.symm) hj hn ei bk bl bj
  exact avoid_circle hm ht ⟨tr.2.2, lj.symm, lk.symm⟩ (hs.fixed hi tr.1)
    (hs.fixed hi tr.2.1) (hs.fixed hi li.symm) hi hn bj bk bl ei

lemma total_bound (hm : Generic M) (hs : Solo M w) :
    {t : ℝ | IsChange M t}.encard ≤ ((3 * n ^ 2 : ℕ) : ℕ∞) := by
  let events (p : Fin n × Fin n) := LineTimes M w p.1 p.2 ∪ CircleTimes M w p.1 p.2
  have cover : {t : ℝ | IsChange M t} ⊆ ⋃ p, events p := by
    intro t hc
    by_contra he
    have ht : Avoid M w t := fun i j e => he (Set.mem_iUnion.mpr ⟨(i,j), e⟩)
    exact irregular hm hc ⟨frame_inj hm t, fun _ _ _ tr => avoid_flat hm hs ht tr,
      avoid_clean hm hs ht⟩
  calc
    _ ≤ (⋃ p, events p).encard := Set.encard_mono cover
    _ ≤ ∑ p, (events p).encard := Set.encard_iUnion_le_of_fintype events
    _ ≤ ∑ _p : Fin n × Fin n, (3 : ℕ∞) := by
      apply Finset.sum_le_sum
      intro p _
      exact (Set.encard_union_le _ _).trans
        ((add_le_add (line_bound hm hs p.1 p.2) (circle_bound hm hs p.1 p.2)).trans (by norm_num))
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_comm]

end

end KineticBisectors

open KineticBisectors

theorem OMA.solution : OMA.R_topp_2_quadratic_kinetic_voronoi_R1.H1 := by
  rintro n M hm ⟨w, E, hE, hv⟩
  apply total_bound hm (w := w)
  intro i j hi hj
  exact Finset.card_le_one.mp hE i (Classical.byContradiction fun e => hi (hv i e))
    j (Classical.byContradiction fun e => hj (hv j e))
