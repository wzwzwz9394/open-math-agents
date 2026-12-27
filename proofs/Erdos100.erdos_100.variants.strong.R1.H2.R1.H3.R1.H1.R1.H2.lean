import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! The fixed-width strip case. A pair with close projections forces
all but boundedly many points onto a common bisector. Otherwise, cut the
strip at an interior point and count each half from its opposite end. -/

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a792ae122740197aa557e300ed635fb7be42fe04/proofs/Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H2.lean
-- Credit: @bigdegenenergy
-- The separated-distance and line-rich lemmas through dist_le_diam below
-- are adapted from bigdegenenergy's almost-collinear sibling proof.

namespace FixedWidth
/-- The separation condition in an arbitrary metric space. -/
def Sep {E : Type*} [MetricSpace E] (A : Finset E) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1

lemma abs_mul_nn (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : |x| * s = |x * s| := by
  rw [abs_mul, abs_of_nonneg hs]

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

lemma gap_le_of_mem {S : Finset ℝ} (hne : S.Nonempty) {c lo hi : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) :
    ((S.card : ℝ) - 1) * c ≤ hi - lo := by
  have h := gap_le hne hsep
  linarith [hlo _ (Finset.min'_mem S hne), hhi _ (Finset.max'_mem S hne)]

/-- Elements followed by a gap of length at least two are few. -/
lemma two_step {S T : Finset ℝ} {D : ℝ} (hne : S.Nonempty) (hTS : T ⊆ S)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|)
    (hD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D)
    (hT : ∀ t ∈ T, ∀ s ∈ S, t < s → t + 2 ≤ s) :
    (S.card : ℝ) + T.card ≤ D + 2 := by
  classical
  have hord : ∀ s ∈ S, ∀ t ∈ S, s < t → s + 1 ≤ t := by
    intro s hs t ht hst
    have h := hsep t ht s hs hst.ne'
    rw [abs_of_pos (by linarith)] at h
    linarith
  have hdisj : Disjoint S (T.image (fun t => t + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    linarith [hT t ht _ hx (by linarith)]
  have hcard : (S ∪ T.image (fun t => t + 1)).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective (1 : ℝ))]
  have hcross : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - (t + 1)| := by
    intro s hs t ht
    rcases lt_or_ge t s with h | h
    · have := hT t ht s hs h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have hU : ∀ s ∈ S ∪ T.image (fun t => t + 1), ∀ t ∈ S ∪ T.image (fun t => t + 1),
      s ≠ t → (1 : ℝ) ≤ |s - t| := by
    intro s hs t ht hst
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hsep s hs t ht hst
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      exact hcross s hs t' ht'
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      rw [abs_sub_comm]
      exact hcross t ht s' hs'
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      have := hsep s' (hTS hs') t' (hTS ht') (fun h => hst (by rw [h]))
      rwa [add_sub_add_right_eq_sub]
  have h := gap_le_of_mem (lo := S.min' hne) (hi := S.max' hne + 1)
    (hne.mono Finset.subset_union_left) hU
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · exact Finset.min'_le S s hs
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.min'_le S s' (hTS hs')])
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · linarith [Finset.le_max' S s hs]
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.le_max' S s' (hTS hs')])
  rw [hcard] at h
  push_cast at h
  linarith [le_trans (le_abs_self _) (hD _ (Finset.max'_mem S hne) _ (Finset.min'_mem S hne))]

/-- In a separated set, points at distance more than `J` from `f` are few. -/
lemma outside_card {S : Finset ℝ} {D J f : ℝ} (hJ : 0 ≤ J) (hJD : J ≤ D)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|)
    (hD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D)
    (hf : ∀ s ∈ S, |s - f| ≤ D) (hS : ∀ s ∈ S, J < |s - f|) :
    (S.card : ℝ) ≤ D - J + 2 := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun t => t < f)
  set L := S.filter (fun t => t < f)
  set R := S.filter (fun t => ¬ t < f)
  have hLs : ∀ s ∈ L, s ∈ S ∧ s ≤ f - J := by
    intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
    have h3 := hS s h1
    rw [abs_of_neg (by linarith)] at h3
    exact ⟨h1, by linarith⟩
  have hRs : ∀ s ∈ R, s ∈ S ∧ f + J ≤ s := by
    intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
    have h3 := hS s h1
    rw [abs_of_nonneg (by linarith [not_lt.mp h2])] at h3
    exact ⟨h1, by linarith⟩
  have hLsep : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → 1 ≤ |s - t| :=
    fun s hs t ht => hsep s (hLs s hs).1 t (hLs t ht).1
  have hRsep : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → 1 ≤ |s - t| :=
    fun s hs t ht => hsep s (hRs s hs).1 t (hRs t ht).1
  have hcast : (S.card : ℝ) = L.card + R.card := by rw [← hsum]; push_cast; ring
  rw [hcast]
  rcases L.eq_empty_or_nonempty with hL | hL <;> rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hL, hR]; simp; linarith
  · have h := gap_le_of_mem hR hRsep (lo := f + J) (hi := f + D) (fun s hs => (hRs s hs).2)
      (fun s hs => by linarith [le_trans (le_abs_self _) (hf s (hRs s hs).1)])
    rw [hL]; simp; linarith
  · have h := gap_le_of_mem hL hLsep (lo := f - D) (hi := f - J)
      (fun s hs => by linarith [le_trans (neg_le_abs _) (hf s (hLs s hs).1)])
      (fun s hs => (hLs s hs).2)
    rw [hR]; simp; linarith
  · have h1 := gap_le_of_mem hR hRsep (lo := f + J) (hi := R.max' hR) (fun s hs => (hRs s hs).2)
      (fun s hs => Finset.le_max' R s hs)
    have h2 := gap_le_of_mem hL hLsep (lo := L.min' hL) (hi := f - J)
      (fun s hs => Finset.min'_le L s hs) (fun s hs => (hLs s hs).2)
    have h3 := le_trans (le_abs_self _) (hD _ (hRs _ (Finset.max'_mem R hR)).1 _
      (hLs _ (Finset.min'_mem L hL)).1)
    linarith

section Plane

variable {E : Type*} [MetricSpace E] {A : Finset E} {X Y : E → ℝ}

lemma one_le_dist (hsep : Sep A) {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    1 ≤ dist p q := by
  have h := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

lemma abs_X_le (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2) (p q : E) :
    |X p - X q| ≤ dist p q :=
  abs_le_of_sq_le_sq (by rw [hXY]; nlinarith [sq_nonneg (Y p - Y q)]) dist_nonneg

lemma dist_on_line (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {p q : E} (h : Y p = Y q) : dist p q = |X p - X q| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [sq_abs, hXY, h]; ring)

/-- If all but `M` points lie on a line and the diameter is less than `n - 1`, then every
point lies on that line. -/
lemma line_rich (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : M + (4 * M + 13) * (M + 2) + 10 ≤ n)
    {p : E} (hp : p ∈ A) : Y p = c := by
  classical
  by_contra hpc
  have hdB : ∀ a ∈ B, ∀ b ∈ B, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hBc a ha, hBc b hb])
  have hinj : Set.InjOn X (B : Set E) := by
    intro a ha b hb hab
    have h := hdB a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  set S := B.image X with hSdef
  have hScard : S.card = B.card := Finset.card_image_of_injOn hinj
  have hS1 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact one_le_dist hsep (hBA ha) (hBA hb) (fun h => hst (by rw [h]))
  have hSD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D := by
    intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact hD a (hBA ha) b (hBA hb)
  have hSA : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ A, ∀ b ∈ A, dist a b ≠ |s - t| →
      1 ≤ |dist a b - (|s - t|)| := by
    intro s hs t ht a ha b hb h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hsep a b a' b' ha hb (hBA ha') (hBA hb') h
  have hSS : ∀ s ∈ S, ∀ t ∈ S, ∀ s' ∈ S, ∀ t' ∈ S, |s' - t'| ≠ |s - t| →
      1 ≤ |(|s' - t'|) - (|s - t|)| := by
    intro s hs t ht s' hs' t' ht' h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht'
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hSA s hs t ht a' (hBA ha') b' (hBA hb') h
  have hprod : M ≤ (4 * M + 13) * (M + 2) := by nlinarith
  have hSn : n ≤ S.card + M := by rw [hScard]; exact hBcard
  have hSn' : (n : ℝ) ≤ S.card + M := by exact_mod_cast hSn
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- the smallest spacing
  obtain ⟨⟨a₀, b₀⟩, hab₀, hmin⟩ := Finset.exists_min_image S.offDiag (fun x => |x.1 - x.2|)
    (by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩)
  obtain ⟨ha₀, hb₀, hne₀⟩ := Finset.mem_offDiag.mp hab₀
  simp only at ha₀ hb₀ hne₀ hmin
  obtain ⟨e, he⟩ : ∃ e, e = |a₀ - b₀| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := he ▸ hS1 a₀ ha₀ b₀ hb₀ hne₀
  have hmin' : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → e ≤ |s - t| := fun s hs t ht hst =>
    he ▸ hmin (s, t) (Finset.mem_offDiag.mpr ⟨hs, ht, hst⟩)
  have hMn : (M : ℝ) + M + 10 ≤ n := by exact_mod_cast (show M + M + 10 ≤ n by omega)
  have he2 : e < 2 := by
    by_contra hcon
    push Not at hcon
    have h := two_step hSne (Finset.Subset.refl S) hS1 hSD (by
      intro t ht s hs hts
      have := hmin' s hs t ht hts.ne'
      rw [abs_of_pos (by linarith)] at this
      linarith)
    linarith
  set bad := S.filter (fun t => t + e ∉ S) with hbad
  have hbadcard : bad.card ≤ M := by
    have h := two_step hSne (Finset.filter_subset (fun t => t + e ∉ S) S) hS1 hSD (by
      intro t ht s hs hts
      obtain ⟨htS, hte⟩ := Finset.mem_filter.mp ht
      have h1 := hmin' s hs t htS hts.ne'
      have h2 : |s - t| ≠ |a₀ - b₀| := by
        rw [← he, abs_of_pos (by linarith)]
        intro h
        exact hte (by rw [← h]; simpa using hs)
      have h3 := hSS a₀ ha₀ b₀ hb₀ s hs t htS h2
      rw [← he, abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h3
      linarith)
    have h' : (bad.card : ℝ) < M + 1 := by linarith
    have : bad.card < M + 1 := by exact_mod_cast h'
    omega
  -- a long run with spacing exactly e
  have hrun : ∃ t ∈ S, ∀ i ≤ 4 * M + 12, t + (i : ℝ) * e ∈ S := by
    by_contra hcon
    push Not at hcon
    have hsub : S ⊆ (Finset.range (4 * M + 12)).biUnion
        (fun i => bad.image (fun x => x - (i : ℝ) * e)) := by
      intro t ht
      have hex : ∃ i : ℕ, t + (i : ℝ) * e ∉ S := by
        obtain ⟨i, _, hi⟩ := hcon t ht
        exact ⟨i, hi⟩
      obtain ⟨i, hi, hi'⟩ := hcon t ht
      have hle : Nat.find hex ≤ 4 * M + 12 := le_trans (Nat.find_min' hex hi') hi
      have hpos : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        exact this (by simpa using ht)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hjS : t + (j : ℝ) * e ∈ S := by
        by_contra h
        have := Nat.find_min' hex h
        omega
      have hjn : t + (j : ℝ) * e + e ∉ S := by
        have := Nat.find_spec hex
        rw [hj] at this
        intro h
        apply this
        push_cast
        convert h using 1
        ring
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨t + (j : ℝ) * e, Finset.mem_filter.mpr ⟨hjS, hjn⟩, by ring⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le_card_mul (Finset.range (4 * M + 12))
      (fun i => bad.image (fun x => x - (i : ℝ) * e)) M
      (fun i _ => le_trans Finset.card_image_le hbadcard)
    rw [Finset.card_range] at h2
    nlinarith
  obtain ⟨t₀, ht₀, hrun⟩ := hrun
  have hmul : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ ((4 * M + 12 : ℕ) : ℝ) * e →
      ∃ k : ℕ, dist a b = (k : ℝ) * e := by
    intro a ha b hb hab
    have he0 : 0 < e := by linarith
    have hq0 : 0 ≤ dist a b / e + 1 / 2 := by positivity
    have hk1 := Nat.floor_le hq0
    have hk2 := Nat.lt_floor_add_one (dist a b / e + 1 / 2)
    set k := ⌊dist a b / e + 1 / 2⌋₊
    have hde : dist a b / e * e = dist a b := div_mul_cancel₀ _ he0.ne'
    have hqL : dist a b / e ≤ ((4 * M + 12 : ℕ) : ℝ) := (div_le_iff₀ he0).mpr hab
    have hkL : k ≤ 4 * M + 12 := by
      have h : (k : ℝ) < ((4 * M + 12 : ℕ) : ℝ) + 1 := by linarith
      have : k < 4 * M + 12 + 1 := by exact_mod_cast h
      omega
    refine ⟨k, ?_⟩
    by_contra hne
    have hke : |t₀ + (k : ℝ) * e - t₀| = (k : ℝ) * e := by
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have h := hSA _ (hrun k hkL) t₀ ht₀ a ha b hb (by rw [hke]; exact hne)
    rw [hke] at h
    have h1 : dist a b - (k : ℝ) * e ≤ e / 2 := by nlinarith
    have h2 : -(e / 2) ≤ dist a b - (k : ℝ) * e := by nlinarith
    linarith [abs_le.mpr ⟨h2, h1⟩]
  -- a good pair close to the foot of p
  have hfD : ∀ s ∈ S, |s - X p| ≤ D := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact le_trans (abs_X_le hXY a p) (hD a (hBA ha) p hp)
  have hgood : ∃ t ∈ S, t + e ∈ S ∧ |t - X p| ≤ 2 * M + 4 ∧ t ≠ X p - e / 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := S)
      (fun t => |t - X p| ≤ 2 * (M : ℝ) + 4)
    set inn := S.filter (fun t => |t - X p| ≤ 2 * (M : ℝ) + 4)
    set out := S.filter (fun t => ¬ |t - X p| ≤ 2 * (M : ℝ) + 4)
    have hDbig : (S.card : ℝ) + (∅ : Finset ℝ).card ≤ D + 2 :=
      two_step hSne (Finset.empty_subset S) hS1 hSD (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hDbig
    have hbign : 3 * (M : ℝ) + 10 ≤ n := by
      exact_mod_cast (show 3 * M + 10 ≤ n by nlinarith)
    have hout : (out.card : ℝ) ≤ D - (2 * (M : ℝ) + 4) + 2 := by
      apply outside_card (f := X p) (by positivity) (by linarith)
      · exact fun s hs t ht => hS1 s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
      · exact fun s hs t ht => hSD s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
      · exact fun s hs => hfD s (Finset.mem_filter.mp hs).1
      · exact fun s hs => not_le.mp (Finset.mem_filter.mp hs).2
    have hsum' : (inn.card : ℝ) + out.card = S.card := by exact_mod_cast hsum
    have hin : (M : ℝ) + 1 < inn.card := by linarith
    have hin' : M + 1 < inn.card := by exact_mod_cast hin
    have hcard : (insert (X p - e / 2) bad).card < inn.card :=
      lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
    obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨htS, htJ⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_insert, not_or] at ht'
    refine ⟨t, htS, ?_, htJ, ht'.1⟩
    by_contra h
    exact ht'.2 (Finset.mem_filter.mpr ⟨htS, h⟩)
  obtain ⟨t, htS, hteS, htJ, htf⟩ := hgood
  obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp htS
  obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp hteS
  have hη : 0 < (c - Y p) ^ 2 := by
    have : c - Y p ≠ 0 := fun h => hpc (by linarith)
    positivity
  have h1 : dist a p ^ 2 = (t - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hat, hBc a ha]
  have h2 : dist b p ^ 2 = (t + e - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hbt, hBc b hb]
  have hd1 : |t - X p| < dist a p := abs_lt_of_sq_lt_sq (by rw [h1]; linarith) dist_nonneg
  have hd2 : |t + e - X p| < dist b p := abs_lt_of_sq_lt_sq (by rw [h2]; linarith) dist_nonneg
  have hdne : dist b p ≠ dist a p := by
    intro h
    rw [h, h1] at h2
    have h3 : e * (2 * (t - X p) + e) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h3 | h3
    · linarith
    · exact htf (by linarith)
  have hdiff := hsep b p a p (hBA hb) hp (hBA ha) hp hdne
  have hkey : |dist b p - dist a p| * (dist b p + dist a p) = e * |2 * (t - X p) + e| := by
    have hs : 0 ≤ dist b p + dist a p := by positivity
    rw [abs_mul_nn _ hs, mul_comm e, abs_mul_nn _ (show 0 ≤ e by linarith)]
    congr 1
    linear_combination h2 - h1
  have htri : |2 * (t - X p) + e| ≤ |t - X p| + |t + e - X p| := by
    have := abs_add_le (t - X p) (t + e - X p)
    rwa [show t - X p + (t + e - X p) = 2 * (t - X p) + e by ring] at this
  have hte : |t + e - X p| ≤ 2 * M + 6 := by
    have := abs_add_le (t - X p) e
    rw [abs_of_pos (show 0 < e by linarith), show t - X p + e = t + e - X p by ring] at this
    linarith
  have hsumle : dist b p + dist a p ≤ ((4 * M + 12 : ℕ) : ℝ) * e := by
    have hs : 0 ≤ dist b p + dist a p := by positivity
    have h3 : dist b p + dist a p ≤ |dist b p - dist a p| * (dist b p + dist a p) := by
      nlinarith
    rw [hkey] at h3
    push_cast
    nlinarith
  obtain ⟨k, hk⟩ := hmul a (hBA ha) p hp (by linarith [dist_nonneg (x := b) (y := p)])
  obtain ⟨l, hl⟩ := hmul b (hBA hb) p hp (by linarith [dist_nonneg (x := a) (y := p)])
  have hkl : (l : ℤ) - k ≠ 0 := by
    intro h
    have : l = k := by omega
    exact hdne (by rw [hk, hl, this])
  have hkl' : (1 : ℝ) ≤ |(l : ℝ) - k| := by exact_mod_cast Int.one_le_abs hkl
  have hge : e ≤ |dist b p - dist a p| := by
    rw [hk, hl, ← sub_mul, abs_mul, abs_of_pos (show 0 < e by linarith)]
    nlinarith
  have hs : 0 < dist b p + dist a p := by linarith [abs_nonneg (t - X p), abs_nonneg (t + e - X p)]
  have h4 : e * (dist b p + dist a p) ≤ e * |2 * (t - X p) + e| := by
    rw [← hkey]; exact mul_le_mul_of_nonneg_right hge hs.le
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  linarith

/-- The almost collinear case in coordinates. -/
lemma line_rich_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} (hcard : A.card = n) {D : ℝ}
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : M + (4 * M + 13) * (M + 2) + 10 ≤ n) : False := by
  classical
  have hall : ∀ p ∈ A, Y p = c := fun p hp =>
    line_rich hXY hsep hD hDn hBA hBc hBcard hn hp
  have hd : ∀ a ∈ A, ∀ b ∈ A, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hall a ha, hall b hb])
  have hinj : Set.InjOn X (A : Set E) := by
    intro a ha b hb hab
    have h := hd a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  have hSc : (A.image X).card = n := by rw [Finset.card_image_of_injOn hinj, hcard]
  have hne : (A.image X).Nonempty := Finset.card_pos.mp (by omega)
  have h := gap_le hne (c := 1) (by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hd a ha b hb]
    exact one_le_dist hsep ha hb (fun h => hst (by rw [h])))
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  rw [← ha', ← hb', hSc] at h
  linarith [le_trans (le_abs_self _) (abs_X_le hXY a b), hD a ha b hb]

end Plane

open scoped EuclideanGeometry

lemma dist_sq_coords (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Rotated coordinates: `a * p 0 + b * p 1` is the coordinate in direction (a, b). -/
lemma dist_sq_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p q : ℝ²) :
    dist p q ^ 2 = ((b * p 0 - a * p 1) - (b * q 0 - a * q 1)) ^ 2 +
      ((a * p 0 + b * p 1) - (a * q 0 + b * q 1)) ^ 2 := by
  rw [dist_sq_coords]
  linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * hab

lemma dist_le_diam (A : Finset ℝ²) : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) :=
  fun _ hp _ hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

/-- A bounded box in strip coordinates holds only boundedly many points.
Use half-unit cells, keeping boundary points in just one cell. -/
lemma local_count {A : Finset ℝ²} {X Y : ℝ² → ℝ} {w R : ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p - X q)^2 + (Y p - Y q)^2)
    (sep : Sep A) (strip : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    (p : ℝ²) (hp : p ∈ A) :
    (A.filter fun x => |X x - X p| ≤ R).card ≤
      (⌊4 * R⌋₊ + 1) * (⌊4 * w⌋₊ + 1) := by
  classical
  let F := fun x => 2 * (X x - X p + R)
  let G := fun x => 2 * (Y x - Y p + w)
  let S := A.filter fun x => |X x - X p| ≤ R
  let idx := fun x => (⌊F x⌋₊, ⌊G x⌋₊)
  have bounds {x} (hx : x ∈ S) :
      x ∈ A ∧ (0 ≤ F x ∧ F x ≤ 4 * R) ∧ (0 ≤ G x ∧ G x ≤ 4 * w) := by
    obtain ⟨hx',h⟩ := Finset.mem_filter.mp hx
    obtain ⟨l,u⟩ := abs_le.mp h
    obtain ⟨l',u'⟩ := abs_le.mp (strip x hx' p hp)
    refine ⟨hx', ?_, ?_⟩
    · unfold F; constructor <;> linarith
    · unfold G; constructor <;> linarith
  have cell {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : ⌊a⌋₊ = ⌊b⌋₊) :
      -1 < a - b ∧ a - b < 1 := by
    have l := Nat.floor_le ha
    have u := Nat.lt_floor_add_one a
    rw [e] at l u
    constructor <;> linarith [Nat.floor_le hb, Nat.lt_floor_add_one b]
  have inj : Set.InjOn idx (S : Set ℝ²) := by
    intro x hx y hy e
    obtain ⟨xA,fx,gx⟩ := bounds hx
    obtain ⟨yA,fy,gy⟩ := bounds hy
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨i,j⟩ := cell fx.1 fy.1 u
    obtain ⟨k,l⟩ := cell gx.1 gy.1 v
    unfold F at i j
    unfold G at k l
    by_contra h
    have d := one_le_dist sep xA yA h
    have small (a : ℝ) (l : -1 < 2*a) (u : 2*a < 1) : 4*a^2 < 1 := by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1+2*a by linarith)]
    have sx := small (X x - X y) (by linarith) (by linarith)
    have sy := small (Y x - Y y) (by linarith) (by linarith)
    nlinarith [xy x y]
  have sub : S.image idx ⊆ Finset.range (⌊4 * R⌋₊ + 1) ×ˢ Finset.range (⌊4 * w⌋₊ + 1) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,fx,gy⟩ := bounds hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono fx.2)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono gy.2))⟩
  have hu := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Finset.card_product, Finset.card_range,
    Finset.card_range] at hu
  exact hu

/-- Re-express the perpendicular bisector as a coordinate line. -/
lemma bisector {A B : Finset ℝ²} (sep : Sep A) {p q : ℝ²}
    (hne : p ≠ q) (sub : B ⊆ A)
    (e : ∀ x ∈ B, dist x p = dist x q) {M : ℕ} (size : A.card ≤ B.card + M)
    (big : M + (4 * M + 13) * (M + 2) + 10 ≤ A.card)
    (bad : Metric.diam (A : Set ℝ²) < (A.card : ℝ) - 1) : False := by
  let d := dist p q
  have hd : 0 < d := dist_pos.mpr hne
  have h : ((p 0 - q 0)/d)^2 + ((p 1 - q 1)/d)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← dist_sq_coords p q]
    exact div_self (pow_ne_zero _ hd.ne')
  refine line_rich_false (dist_sq_rot h) sep rfl (dist_le_diam A) bad
    (c := (p 0^2 + p 1^2 - q 0^2 - q 1^2)/(2*d)) sub ?_ size big
  intro x hx
  have sq := congrArg (fun y : ℝ => y^2) (e x hx)
  rw [dist_sq_coords, dist_sq_coords] at sq
  field_simp
  linarith

/-- Count a whole side of a cut by its distances from the opposite endpoint. -/
lemma fan_count {A S : Finset ℝ²} {X : ℝ² → ℝ} {m p z : ℝ²}
    (sep : Sep A) (hp : p ∈ A) (sub : S ⊆ A) (hm : m ∈ S) (hz : z ∈ S)
    (spread : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1/2 ≤ |X x - X y|)
    (dir : ∀ x ∈ S, ∀ y ∈ S, |X x - X y| = |(|X x - X p| - |X y - X p|)|)
    (top : ∀ x ∈ S, |X x - X p| ≤ |X z - X p|)
    (side : ∀ x ∈ S, |X m - X p| ≤ |X x - X p|)
    (approx : ∀ x ∈ S, |X x - X p| ≤ dist x p ∧ dist x p < |X x - X p| + 1/4) :
    (S.card : ℝ) - 1 ≤ dist z p - dist m p := by
  classical
  let rad := fun x => dist x p
  have inj : Set.InjOn rad (S : Set ℝ²) := by
    intro x hx y hy he
    change dist x p = dist y p at he
    by_contra h
    have d := spread x (sub hx) y (sub hy) h
    rw [dir x hx y hy] at d
    obtain ⟨a,b⟩ := approx x hx
    obtain ⟨c,d'⟩ := approx y hy
    exact d.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h := gap_le_of_mem (S := S.image rad) (c := 1)
    (lo := dist m p) (hi := dist z p) ((show S.Nonempty from ⟨m,hm⟩).image rad)
  rw [Finset.card_image_of_injOn inj, mul_one] at h
  apply h
  · intro s hs t ht e
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    exact sep x p y p (sub hx) hp (sub hy) hp e
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    change dist m p ≤ dist x p
    by_contra! h'
    have k := sep m p x p (sub hm) hp (sub hx) hp h'.ne'
    rw [abs_of_pos (sub_pos.mpr h')] at k
    linarith [side x hx, (approx m hm).2, (approx x hx).1]
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    change dist x p ≤ dist z p
    by_contra! h'
    have k := sep x p z p (sub hx) hp (sub hz) hp h'.ne'
    rw [abs_of_pos (sub_pos.mpr h')] at k
    linarith [top x hx, (approx x hx).2, (approx z hz).1]

end FixedWidth

open FixedWidth
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro w _hw
  let R := 4*w^2 + 2
  let M := (⌊4 * R⌋₊ + 1) * (⌊4 * w⌋₊ + 1)
  filter_upwards [Filter.eventually_ge_atTop (M + (4*M + 13)*(M + 2) + 10 + 2*M)]
    with n hn A hcard hs hstrip
  subst n
  have big : 2*M < A.card := by omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have sep : Sep A := hs
  obtain ⟨a,b,hu,hwid⟩ := hstrip
  let X := fun p : ℝ² => b * p 0 - a * p 1
  let Y := fun p : ℝ² => a * p 0 + b * p 1
  have xy : ∀ p q, dist p q ^ 2 = (X p - X q)^2 + (Y p - Y q)^2 := dist_sq_rot hu
  have strip : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w := by
    intro p hp q hq
    rw [show Y p - Y q = a * (p 0 - q 0) + b * (p 1 - q 1) by unfold Y; ring]
    exact hwid p hp q hq
  let near := fun p => A.filter fun x => |X x - X p| ≤ R
  have cnt (p) (hp : p ∈ A) : (near p).card ≤ M :=
    local_count xy sep strip p hp
  have approx (x) (hx : x ∈ A) (p) (hp : p ∈ A) (h : 4*w^2 ≤ |X x - X p|) :
      |X x - X p| ≤ dist x p ∧ dist x p < |X x - X p| + 1/4 := by
    have e := xy x p
    have sq : (Y x - Y p)^2 ≤ w^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (strip x hx p hp) 2
    have u := abs_nonneg (X x - X p)
    have v := sq_abs (X x - X p)
    refine ⟨abs_X_le xy x p, ?_⟩
    by_contra! bad
    nlinarith [sq_nonneg w]
  by_contra! bad
  have spread : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1/2 ≤ |X x - X y| := by
    by_contra! no
    obtain ⟨p,hp,q,hq,pq,close⟩ := no
    let B := A \ near p
    have sz : A.card ≤ B.card + M := by
      have e : B.card = A.card - (near p).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have := cnt p hp
      omega
    refine bisector sep pq Finset.sdiff_subset ?_ sz (by omega) bad
    intro x hx
    obtain ⟨hx',h⟩ := Finset.mem_sdiff.mp hx
    have far : R < |X x - X p| := lt_of_not_ge fun le => h (Finset.mem_filter.mpr ⟨hx', le⟩)
    have close' : |(|X x - X p| - |X x - X q|)| < 1/2 := by
      apply lt_of_le_of_lt (abs_abs_sub_abs_le _ _)
      rw [show X x - X p - (X x - X q) = -(X p - X q) by ring, abs_neg]
      exact close
    obtain ⟨l,u⟩ := abs_lt.mp close'
    unfold R at far
    obtain ⟨a₁,a₂⟩ := approx x hx' p hp (by linarith)
    obtain ⟨b₁,b₂⟩ := approx x hx' q hq (by linarith)
    by_contra hneq
    exact (sep x p x q hx' hp hx' hq hneq).not_gt
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨z,hz,hmin⟩ := A.exists_min_image X hne
  obtain ⟨v,hv,hmax⟩ := A.exists_max_image X hne
  obtain ⟨m,hm,mz,mv⟩ : ∃ m ∈ A, R < X m - X z ∧ R < X v - X m := by
    by_contra! none
    have sub : A ⊆ near z ∪ near v := by
      intro x hx
      apply Finset.mem_union.mpr
      by_cases h : R < X x - X z
      · right
        apply Finset.mem_filter.mpr
        rw [abs_of_nonpos (sub_nonpos.mpr (hmax x hx))]
        exact ⟨hx,by linarith [none x hx h]⟩
      · left
        apply Finset.mem_filter.mpr
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin x hx))]
        exact ⟨hx, le_of_not_gt h⟩
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := cnt z hz
    have := cnt v hv
    omega
  let L := A.filter fun x => X x ≤ X m
  let U := A.filter fun x => X m ≤ X x
  have total : A.card + 1 ≤ L.card + U.card := by
    have union : L ∪ U = A := by
      ext x
      simp only [L,U,Finset.mem_union, Finset.mem_filter]
      grind [le_total]
    have mem : m ∈ L ∩ U := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hm,le_rfl⟩,
      Finset.mem_filter.mpr ⟨hm,le_rfl⟩⟩
    have h := Finset.card_union_add_card_inter L U
    rw [union] at h
    have := Finset.card_pos.mpr (show (L ∩ U).Nonempty from ⟨m,mem⟩)
    omega
  unfold R at mz mv
  have left : (L.card : ℝ) - 1 ≤ dist z v - dist m v := by
    refine fan_count (X := X) (S := L) (m := m) (z := z) sep hv (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨hm,le_rfl⟩)
      (Finset.mem_filter.mpr ⟨hz,hmin m hm⟩) spread ?_ ?_ ?_ ?_
    · intro x hx y hy
      rw [abs_of_nonpos (sub_nonpos.mpr (hmax x (Finset.mem_filter.mp hx).1)),
          abs_of_nonpos (sub_nonpos.mpr (hmax y (Finset.mem_filter.mp hy).1)),
          show -(X x - X v) - -(X y - X v) = -(X x - X y) by ring, abs_neg]
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      rw [abs_of_nonpos (sub_nonpos.mpr (hmax x hx')),abs_of_nonpos (sub_nonpos.mpr (hmax z hz))]
      linarith [hmin x hx']
    · intro x hx
      obtain ⟨hx', h⟩ := Finset.mem_filter.mp hx
      rw [abs_of_nonpos (sub_nonpos.mpr (hmax m hm)),abs_of_nonpos (sub_nonpos.mpr (hmax x hx'))]
      linarith
    · intro x hx
      obtain ⟨hx', h⟩ := Finset.mem_filter.mp hx
      apply approx x hx' v hv
      linarith [neg_le_abs (X x - X v)]
  have right : (U.card : ℝ) - 1 ≤ dist v z - dist m z := by
    refine fan_count (X := X) (S := U) (m := m) (z := v) sep hz (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨hm,le_rfl⟩)
      (Finset.mem_filter.mpr ⟨hv,hmax m hm⟩) spread ?_ ?_ ?_ ?_
    · intro x hx y hy
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin x (Finset.mem_filter.mp hx).1)),
          abs_of_nonneg (sub_nonneg.mpr (hmin y (Finset.mem_filter.mp hy).1)),
          show (X x - X z) - (X y - X z) = X x - X y by ring]
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin x hx')),abs_of_nonneg (sub_nonneg.mpr (hmin v hv))]
      linarith [hmax x hx']
    · intro x hx
      obtain ⟨hx', h⟩ := Finset.mem_filter.mp hx
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin m hm)),abs_of_nonneg (sub_nonneg.mpr (hmin x hx'))]
      linarith
    · intro x hx
      obtain ⟨hx', h⟩ := Finset.mem_filter.mp hx
      apply approx x hx' z hz
      linarith [le_abs_self (X x - X z)]
  have total' : (A.card : ℝ) + 1 ≤ (L.card : ℝ) + U.card := by exact_mod_cast total
  rw [dist_comm v z, dist_comm m z] at right
  linarith [dist_triangle z m v, dist_le_diam A z hz v hv]
