import FormalConjectures.ErdosProblems.«669»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace OMA.E669
open EuclideanGeometry Filter Erdos669 Finset Real
open scoped Classical EuclideanGeometry

noncomputable def detLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) := s.offDiag.image fun p => line[ℝ, p.1, p.2]
noncomputable def X (t : ℝ) : ℝ := t / (1 + t ^ 2)
noncomputable def pt (t : ℝ) : ℝ² := WithLp.toLp 2 ![X t, t - X t]
noncomputable def θ (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / (2 * m + 1)
noncomputable def P (m : ℕ) (k : ℤ) : ℝ² := pt (tan (θ m k))
def I (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m
noncomputable def S (m : ℕ) : Finset ℝ² := (I m).image (P m)
def w (m : ℕ) (z : ℤ) : ℤ := (z + m) % (2 * (m : ℤ) + 1) - m

lemma isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine; rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.2 hab)

lemma line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L :=
  (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).2
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)) ((isLine_pair hab).trans hL.symm))

lemma mem_detLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ detLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  simp only [detLines, mem_image, mem_offDiag]; aesop

lemma θ_mem {m : ℕ} {k : ℤ} (hk : k ∈ I m) : θ m k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simp only [I, Finset.mem_Icc] at hk
  have hk1 : (-(m : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hpi := pi_pos; have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  exact ⟨by unfold θ; rw [lt_div_iff₀ hn]; nlinarith, by unfold θ; rw [div_lt_iff₀ hn]; nlinarith⟩

lemma tan_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : tan (θ m k) = tan (θ m l)) : k = l := by
  have := injOn_tan (θ_mem hk) (θ_mem hl) h; unfold θ at this
  rw [div_left_inj' (by positivity : (0 : ℝ) < 2 * m + 1).ne'] at this
  exact_mod_cast mul_right_cancel₀ pi_pos.ne' this

lemma P_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : P m k = P m l) : k = l := by
  have h0 := congrArg (fun p : ℝ² => p 0) h; have h1 := congrArg (fun p : ℝ² => p 1) h
  exact tan_inj hk hl (by change X _ = X _ at h0; change _ - X _ = _ - X _ at h1; linarith)

lemma uniq {m : ℕ} {a b : ℤ} (ha : a ∈ I m) (hb : b ∈ I m) (h : (2 * (m : ℤ) + 1) ∣ a - b) : a = b := by
  simp only [I, Finset.mem_Icc] at ha hb; obtain ⟨u, hu⟩ := h
  rcases lt_trichotomy u 0 with _ | rfl | _ <;> nlinarith

lemma idx_line {m : ℕ} {i j l : ℤ} (hi : i ∈ I m) (hj : j ∈ I m) (hl : l ∈ I m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P m l ∈ line[ℝ, P m i, P m j] ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  have key : ∀ a b c : ℝ, (X b - X a) * (c - a) - (X c - X a) * (b - a) =
      (b - a) * (c - a) * (c - b) * (a + b + c - a * b * c) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := fun a b c => by
    have ha : (1 + a ^ 2) ≠ 0 := by positivity
    have hb : (1 + b ^ 2) ≠ 0 := by positivity
    have hc : (1 + c ^ 2) ≠ 0 := by positivity
    unfold X; field_simp; ring
  have mem_line : ∀ {a b c : ℝ}, a ≠ b → a ≠ c → b ≠ c → (pt c ∈ line[ℝ, pt a, pt b] ↔ a + b + c = a * b * c) := fun {a b c} hab hac hbc => by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm; have hca : c - a ≠ 0 := sub_ne_zero.2 hac.symm
    have hcb : c - b ≠ 0 := sub_ne_zero.2 hbc.symm; have hden : ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) ≠ 0 := by positivity
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨r, hr⟩
      have h0 := congrArg (fun p : ℝ² => p 0) hr; have h1 := congrArg (fun p : ℝ² => p 1) hr
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      change (1 - r) * X a + r * X b = X c at h0; change (1 - r) * (a - X a) + r * (b - X b) = c - X c at h1
      have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by rw [show c - a = r * (b - a) by linarith, ← h0]; ring
      rw [key, div_eq_zero_iff] at hD
      linarith [(mul_eq_zero.1 (hD.resolve_right hden)).resolve_left (mul_ne_zero (mul_ne_zero hba hca) hcb)]
    · intro h
      refine ⟨(c - a) / (b - a), ?_⟩
      have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by rw [key, show a + b + c - a * b * c = 0 by linarith]; simp
      set r := (c - a) / (b - a); have hr : r * (b - a) = c - a := div_mul_cancel₀ _ hba
      have e0 : (1 - r) * X a + r * X b = X c := by
        have := mul_right_cancel₀ hba (by rw [mul_right_comm, hr]; linarith : r * (X b - X a) * (b - a) = (X c - X a) * (b - a)); linarith
      ext idx; fin_cases idx <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · exact e0
      · change (1 - r) * (a - X a) + r * (b - X b) = c - X c; linarith
  have hsin : sin (θ m i + θ m j + θ m l) = 0 ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
    have hn : (0 : ℝ) < 2 * m + 1 := by positivity
    rw [show θ m i + θ m j + θ m l = ((i + j + l : ℤ) : ℝ) * Real.pi / (2 * m + 1) by unfold θ; push_cast; ring, sin_eq_zero_iff]
    refine ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, by rw [hu, eq_div_iff hn.ne']; push_cast; ring⟩⟩
    rw [eq_div_iff hn.ne'] at hu
    have := mul_right_cancel₀ pi_pos.ne' (by linarith : ((u : ℝ) * (2 * m + 1)) * Real.pi = ((i + j + l : ℤ) : ℝ) * Real.pi)
    have : (((i + j + l : ℤ) : ℝ)) = ((2 * (m : ℤ) + 1) * u : ℤ) := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have ci : cos (θ m i) ≠ 0 := (cos_pos_of_mem_Ioo (θ_mem hi)).ne'
  have cj : cos (θ m j) ≠ 0 := (cos_pos_of_mem_Ioo (θ_mem hj)).ne'
  have cl : cos (θ m l) ≠ 0 := (cos_pos_of_mem_Ioo (θ_mem hl)).ne'
  have e : tan (θ m i) + tan (θ m j) + tan (θ m l) - tan (θ m i) * tan (θ m j) * tan (θ m l) =
      sin (θ m i + θ m j + θ m l) / (cos (θ m i) * cos (θ m j) * cos (θ m l)) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add, sin_add, cos_add]; field_simp; ring
  unfold P
  rw [mem_line (fun h => hij (tan_inj hi hj h)) (fun h => hil (tan_inj hi hl h)) (fun h => hjl (tan_inj hj hl h)), ← hsin]
  exact ⟨fun h => (div_eq_zero_iff.1 (by rw [← e]; linarith)).resolve_right (by positivity), fun h => by rw [h, zero_div] at e; linarith⟩

lemma lower_odd {n : ℕ} (hn : Odd n) : n.choose 2 ≤ 3 * maxLinesExactly 3 n + 2 * n := by
  obtain ⟨m, rfl⟩ := hn
  have hfc : ∀ L : AffineSubspace ℝ ℝ², ((S m).filter (· ∈ L)).card = ((I m).filter fun k => P m k ∈ L).card := fun L => by
    unfold S; rw [filter_image]; exact card_image_of_injOn fun _ ha _ hb hab => P_inj (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
  have hcardS : (S m).card = 2 * m + 1 := by
    unfold S; rw [card_image_of_injOn fun _ ha _ hb hab => P_inj ha hb hab]; simp only [I, Int.card_Icc]; omega
  have hle3 : ∀ L, IsLine L → ((S m).filter (· ∈ L)).card ≤ 3 := fun L hL => by
    rw [hfc]; by_contra hc; push Not at hc
    set J := (I m).filter fun k => P m k ∈ L
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < J.card)
    have hc2 : 1 < ((J.erase i).erase j).card := by
      have := card_erase_of_mem hi; have := card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩); omega
    obtain ⟨l, hl, q, hq, hlq⟩ := one_lt_card.1 hc2
    simp only [mem_erase] at hl hq
    have hiJ := mem_filter.1 hi; have hjJ := mem_filter.1 hj; have hlJ := mem_filter.1 hl.2.2; have hqJ := mem_filter.1 hq.2.2
    have hLeq : line[ℝ, P m i, P m j] = L := line_pair_eq hL hiJ.2 hjJ.2 fun h => hij (P_inj hiJ.1 hjJ.1 h)
    have d1 := (idx_line hiJ.1 hjJ.1 hlJ.1 hij hl.2.1.symm hl.1.symm).1 (hLeq ▸ hlJ.2)
    have d2 := (idx_line hiJ.1 hjJ.1 hqJ.1 hij hq.2.1.symm hq.1.symm).1 (hLeq ▸ hqJ.2)
    exact hlq (uniq hlJ.1 hqJ.1 (by simpa [show i + j + l - (i + j + q) = l - q by ring] using dvd_sub d1 d2))
  have hge2 : ∀ {L}, L ∈ detLines (S m) → 2 ≤ ((S m).filter (· ∈ L)).card := fun {L} hL => by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_detLines.1 hL
    exact Nat.succ_le_iff.2 (one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, left_mem_affineSpan_pair ℝ a b⟩, b, mem_filter.2 ⟨hb, right_mem_affineSpan_pair ℝ a b⟩, hab⟩)
  have hline : ∀ {L}, L ∈ detLines (S m) → IsLine L := fun hL => by obtain ⟨_, _, _, _, hab, rfl⟩ := mem_detLines.1 hL; exact isLine_pair hab
  have hw_mem : ∀ z, w m z ∈ I m := fun z => by
    have hn : (0 : ℤ) < 2 * (m : ℤ) + 1 := by positivity
    have := Int.emod_nonneg (z + m) hn.ne'; have := Int.emod_lt_of_pos (z + m) hn; simp only [I, Finset.mem_Icc, w]; exact ⟨by omega, by omega⟩
  have hw_dvd : ∀ z, (2 * (m : ℤ) + 1) ∣ z - w m z := fun z => by unfold w; rw [Int.emod_def]; exact ⟨(z + m) / (2 * (m : ℤ) + 1), by ring⟩
  let g (L : AffineSubspace ℝ ℝ²) := (I m).filter fun k => P m k ∈ L
  have hgtwo : ∀ {L}, L ∈ detLines (S m) → ((S m).filter (· ∈ L)).card ≠ 3 → ∃ i j, i ≠ j ∧ g L = {i, j} := fun hL h3 => by
    have h2 := hge2 hL; have h3' := hle3 _ (hline hL); rw [hfc] at h2 h3 h3'; exact card_eq_two.1 (by dsimp [g]; omega)
  have hD2 : ((detLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3).card ≤ 2 * m + 1 := by
    refine (card_le_card_of_injOn g (t := (I m).image fun i => ({i, w m (-2 * i)} : Finset ℤ)) (fun L hL => ?_) (fun L hL L' hL' hgg => ?_)).trans (card_image_le.trans (by simp only [I, Int.card_Icc]; omega))
    · have hL' := mem_filter.1 hL; obtain ⟨i, j, hij, hg⟩ := hgtwo hL'.1 hL'.2
      have hiJ := mem_filter.1 (by rw [hg]; simp : i ∈ g L); have hjJ := mem_filter.1 (by rw [hg]; simp : j ∈ g L)
      have hLeq : line[ℝ, P m i, P m j] = L := line_pair_eq (hline hL'.1) hiJ.2 hjJ.2 fun h => hij (P_inj hiJ.1 hjJ.1 h)
      set l := w m (-(i + j))
      have hdl : (2 * (m : ℤ) + 1) ∣ i + j + l := by
        rw [show i + j + l = -(-(i + j) - w m (-(i + j))) by dsimp [l]; ring]; exact dvd_neg.2 (hw_dvd _)
      have hlij : l = i ∨ l = j := by_contra fun hne => by
        push Not at hne
        have hmem := (idx_line hiJ.1 hjJ.1 (hw_mem _) hij hne.1.symm hne.2.symm).2 hdl; rw [hLeq] at hmem
        have : l ∈ ({i, j} : Finset ℤ) := hg ▸ mem_filter.2 ⟨hw_mem _, hmem⟩
        simp at this; tauto
      have key : ∀ a b, b ∈ I m → l = a → a + b = i + j → b = w m (-2 * a) := fun a b hb h hs =>
        uniq hb (hw_mem _) (by rw [show b - w m (-2 * a) = (i + j + l) + (-2 * a - w m (-2 * a)) by rw [h, ← hs]; ring]; exact dvd_add hdl (hw_dvd _))
      rw [mem_coe, mem_image]
      rcases hlij with h | h
      · exact ⟨i, hiJ.1, by rw [hg, key i j hjJ.1 h rfl]⟩
      · exact ⟨j, hjJ.1, by rw [hg, key j i hiJ.1 h (add_comm _ _), pair_comm]⟩
    · have hL1 := mem_filter.1 hL; have hL1' := mem_filter.1 hL'
      obtain ⟨i, j, hij, hg⟩ := hgtwo hL1.1 hL1.2
      have hi : i ∈ g L := by rw [hg]; simp
      have hj : j ∈ g L := by rw [hg]; simp
      have hiJ := mem_filter.1 hi; have hjJ := mem_filter.1 hj
      have hiJ' := mem_filter.1 (hgg ▸ hi); have hjJ' := mem_filter.1 (hgg ▸ hj)
      have hne : P m i ≠ P m j := fun h => hij (P_inj hiJ.1 hjJ.1 h)
      rw [← line_pair_eq (hline hL1.1) hiJ.2 hjJ.2 hne, ← line_pair_eq (hline hL1'.1) hiJ'.2 hjJ'.2 hne]
  have hopc : (S m).card * ((S m).card - 1) = ∑ L ∈ detLines (S m), ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) := by
    have h := card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) (S m).offDiag
    rw [offDiag_card, ← Nat.mul_sub_one] at h
    refine h.trans (sum_congr rfl fun L hL => ?_)
    have hfib : ((S m).offDiag.filter fun p => line[ℝ, p.1, p.2] = L) = ((S m).filter (· ∈ L)).offDiag := by
      ext p; simp only [mem_filter, mem_offDiag]
      exact ⟨fun ⟨⟨ha, hb, hab⟩, heq⟩ => ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩, ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩,
        fun ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩ => ⟨⟨ha, hb, hab⟩, line_pair_eq (hline hL) haL hbL hab⟩⟩
    rw [hfib, offDiag_card, ← Nat.mul_sub_one]
  let T := (detLines (S m)).filter fun L => ((S m).filter (· ∈ L)).card = 3
  rw [hcardS, ← sum_filter_add_sum_filter_not _ (fun L => ((S m).filter (· ∈ L)).card = 3)] at hopc
  have e1 : ∑ L ∈ T, ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) = ∑ _L ∈ T, 6 :=
    sum_congr rfl fun L hL => by rw [(mem_filter.1 hL).2]
  have e2 : ∑ L ∈ (detLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3,
      ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) =
      ∑ _L ∈ (detLines (S m)).filter fun L => ¬ ((S m).filter (· ∈ L)).card = 3, 2 := sum_congr rfl fun L hL => by
    have hL' := mem_filter.1 hL; have := hge2 hL'.1; have := hle3 L (hline hL'.1)
    rw [show ((S m).filter (· ∈ L)).card = 2 by omega]
  rw [e1, e2, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hopc
  have hset : (T : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 3 (S m : Set ℝ²) := by
    ext L; simp only [T, mem_coe, mem_filter, mem_detLines]
    have hc : ((L : Set ℝ²) ∩ (S m : Set ℝ²)).ncard = ((S m).filter (· ∈ L)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [and_comm]
    exact ⟨fun ⟨⟨a, ha, b, hb, hab, heq⟩, h3⟩ => ⟨⟨a, ha, b, hb, hab, heq⟩, hc.trans h3⟩,
      fun ⟨⟨a, ha, b, hb, hab, heq⟩, h3⟩ => ⟨⟨a, ha, b, hb, hab, heq⟩, hc.symm.trans h3⟩⟩
  have hmax : T.card ≤ maxLinesExactly 3 (2 * m + 1) :=
    le_csSup (lineCountsExactly_bddAbove _ _) ⟨S m, hcardS, by rw [← hset, Set.ncard_coe_finset]⟩
  rw [Nat.choose_two_right]; rw [show 2 * m + 1 - 1 = 2 * m by omega] at hopc ⊢; omega

lemma maxLinesExactly_le_succ (k m : ℕ) : maxLinesExactly k m ≤ maxLinesExactly k (m + 1) := by
  refine csSup_le' ?_; rintro c ⟨S, rfl, rfl⟩
  have hfin : (linesWithPointsFor k (S : Set ℝ²)).Finite :=
    ((S.finite_toSet.prod S.finite_toSet).image fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}).subset (by
      rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩; exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩)
  let TF := hfin.toFinset; let N := 2 * TF.card + S.card + 1
  let par (t : ℝ) : ℝ² := !₂[t, t ^ 2]
  have pinj : Function.Injective par := fun _ _ h => congrArg (fun p : ℝ² => p 0) h
  let badS : Finset (Fin N) := univ.filter fun i => par (i.val : ℝ) ∈ S
  let badL (L : AffineSubspace ℝ ℝ²) : Finset (Fin N) := univ.filter fun i => par (i.val : ℝ) ∈ (L : Set ℝ²)
  have hbadS : badS.card ≤ S.card := card_le_card_of_injOn (fun i => par (i.val : ℝ)) (fun _ hi => (mem_filter.1 hi).2)
    fun _ _ _ _ hij => Fin.ext (by exact_mod_cast pinj hij)
  have hbadL : ∀ L ∈ TF, (badL L).card ≤ 2 := fun L hL => by
    by_contra! hgt
    obtain ⟨t, ht_sub, ht_card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := card_eq_three.1 ht_card
    have hi₁ : par (i₁.val : ℝ) ∈ (L : Set ℝ²) := (mem_filter.1 (ht_sub (by simp))).2
    have hi₂ : par (i₂.val : ℝ) ∈ (L : Set ℝ²) := (mem_filter.1 (ht_sub (by simp))).2
    have hi₃ : par (i₃.val : ℝ) ∈ (L : Set ℝ²) := (mem_filter.1 (ht_sub (by simp))).2
    rcases (hfin.mem_toFinset.1 hL).1 with ⟨p, -, q, -, _, rfl⟩
    have hp12 : par (i₁.val : ℝ) ≠ par (i₂.val : ℝ) := fun h => h12 (Fin.ext (by exact_mod_cast pinj h))
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hi₁ hi₂ hp12] at hi₃
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hi₃
    have h0 := congrArg (fun p : ℝ² => p 0) hs; have h1 := congrArg (fun p : ℝ² => p 1) hs
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hfac : ((i₂.val : ℝ) - i₁.val) * ((i₃.val : ℝ) - i₁.val) * ((i₃.val : ℝ) - i₂.val) = 0 := by
      have e0 : (i₃.val : ℝ) - i₁.val = s * ((i₂.val : ℝ) - i₁.val) := by linarith
      have e1 : (i₃.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2 = s * ((i₂.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2) := by linarith
      have : ((i₂.val : ℝ) - i₁.val) * ((i₃.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2) - ((i₂.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2) * ((i₃.val : ℝ) - i₁.val) = 0 := by rw [e0, e1]; ring
      linarith [show ((i₂.val : ℝ) - i₁.val) * ((i₃.val : ℝ) - i₁.val) * ((i₃.val : ℝ) - i₂.val) = ((i₂.val : ℝ) - i₁.val) * ((i₃.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2) - ((i₂.val : ℝ) ^ 2 - (i₁.val : ℝ) ^ 2) * ((i₃.val : ℝ) - i₁.val) by ring]
    rcases mul_eq_zero.1 hfac with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact h12 (Fin.ext (by exact_mod_cast (sub_eq_zero.1 h'').symm))
      · exact h13 (Fin.ext (by exact_mod_cast (sub_eq_zero.1 h'').symm))
    · exact h23 (Fin.ext (by exact_mod_cast (sub_eq_zero.1 h').symm))
  have hbadAll : (badS ∪ TF.biUnion badL).card < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    calc _ ≤ badS.card + (TF.biUnion badL).card := card_union_le _ _
      _ ≤ S.card + ∑ L ∈ TF, (badL L).card := Nat.add_le_add hbadS card_biUnion_le
      _ ≤ S.card + ∑ _L ∈ TF, 2 := Nat.add_le_add_left (sum_le_sum hbadL) _
      _ = S.card + 2 * TF.card := by simp [mul_comm]
      _ < N := by omega
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_notMem_of_card_lt_card hbadAll
  let q := par (i₀.val : ℝ); let T := insert q S
  have hqS : q ∉ S := fun h => hi₀ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
  have hsub : linesWithPointsFor k (S : Set ℝ²) ⊆ linesWithPointsFor k (T : Set ℝ²) := fun L hL => by
    have hqL : q ∉ (L : Set ℝ²) := fun hm => hi₀ (mem_union_right _ (mem_biUnion.2 ⟨L, hfin.mem_toFinset.2 hL, mem_filter.2 ⟨mem_univ _, hm⟩⟩))
    rcases hL with ⟨⟨p, hp, r, hr, hpr, rfl⟩, hnc⟩
    refine ⟨⟨p, mem_coe.2 (mem_insert_of_mem hp), r, mem_coe.2 (mem_insert_of_mem hr), hpr, rfl⟩, ?_⟩
    have hinter : ↑(affineSpan ℝ {p, r}) ∩ (T : Set ℝ²) = ↑(affineSpan ℝ {p, r}) ∩ (S : Set ℝ²) := by
      ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, T, mem_insert]
      exact ⟨fun ⟨hzL, h⟩ => h.elim (fun e => absurd (e ▸ hzL) hqL) (⟨hzL, ·⟩), fun ⟨hzL, hzS⟩ => ⟨hzL, Or.inr hzS⟩⟩
    rwa [hinter]
  have hfinT : (linesWithPointsFor k (T : Set ℝ²)).Finite :=
    ((T.finite_toSet.prod T.finite_toSet).image fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}).subset (by
      rintro L ⟨⟨p, hp, r, hr, -, rfl⟩, -⟩; exact ⟨(p, r), Set.mk_mem_prod hp hr, rfl⟩)
  exact le_csSup_of_le (lineCountsExactly_bddAbove k (S.card + 1)) ⟨T, card_insert_of_notMem hqS, rfl⟩ (Set.ncard_le_ncard hsub hfinT)

lemma three_mul_maxLinesAtLeast_le (n : ℕ) : 3 * maxLinesAtLeast 3 n ≤ n.choose 2 := by
  have hsup : maxLinesAtLeast 3 n ≤ n.choose 2 / 3 := csSup_le' fun m ⟨S, hSc, hm⟩ => by
    subst hSc hm
    have hfin : (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).Finite :=
      ((S.finite_toSet.prod S.finite_toSet).image fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}).subset (by
        rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩; exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩)
    let TF := hfin.toFinset; let pts (L : AffineSubspace ℝ ℝ²) := S.filter (· ∈ (L : Set ℝ²))
    have h3 : 3 * (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard ≤ S.card.choose 2 :=
      calc 3 * (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard = ∑ _L ∈ TF, 3 := by rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]; simp [TF, mul_comm]
        _ ≤ ∑ L ∈ TF, ((pts L).powersetCard 2).card := sum_le_sum fun L hL => by
            have hnc := (hfin.mem_toFinset.1 hL).2
            rw [show (L : Set ℝ²) ∩ (S : Set ℝ²) = ((pts L : Finset ℝ²) : Set ℝ²) by ext p; simp [pts, and_comm], Set.ncard_coe_finset] at hnc
            rw [card_powersetCard]; exact le_trans (by decide) (Nat.choose_le_choose 2 hnc)
        _ = (TF.biUnion fun L => (pts L).powersetCard 2).card := (card_biUnion fun L₁ hL₁ L₂ hL₂ hne => by
            dsimp [Function.onFun]; rw [disjoint_left]; intro e he₁ he₂
            rw [mem_powersetCard] at he₁ he₂; obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he₁.2
            rcases (hfin.mem_toFinset.1 hL₁).1 with ⟨_, -, _, -, _, rfl⟩; rcases (hfin.mem_toFinset.1 hL₂).1 with ⟨_, -, _, -, _, rfl⟩
            exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.1 (he₁.1 (by simp))).2 (mem_filter.1 (he₁.1 (by simp))).2 hab).symm.trans
              (affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.1 (he₂.1 (by simp))).2 (mem_filter.1 (he₂.1 (by simp))).2 hab))).symm
        _ ≤ (S.powersetCard 2).card := card_le_card fun e he => by obtain ⟨_, _, h⟩ := mem_biUnion.1 he; rw [mem_powersetCard] at h ⊢; exact ⟨h.1.trans (filter_subset _ _), h.2⟩
        _ = S.card.choose 2 := card_powersetCard 2 S
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 (by omega)
  exact (Nat.mul_le_mul_left 3 hsup).trans (Nat.mul_div_le (n.choose 2) 3)

end OMA.E669

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.2 ⟨4, fun n hn => ?_⟩⟩
  have hup_nat : 3 * Erdos669.maxLinesExactly 3 n ≤ n.choose 2 := by
    have := Erdos669.erdos_669.variants.exactly_le_atLeast 3 n; have := OMA.E669.three_mul_maxLinesAtLeast_le n; omega
  have hlow_nat : (n - 1).choose 2 ≤ 3 * Erdos669.maxLinesExactly 3 n + 2 * n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hod
    · have h1 := OMA.E669.lower_odd (⟨k - 1, by omega⟩ : Odd (k + k - 1))
      have hmono := OMA.E669.maxLinesExactly_le_succ 3 (k + k - 1)
      rw [show k + k - 1 + 1 = k + k by omega] at hmono; omega
    · have := OMA.E669.lower_odd hod; have := Nat.choose_le_choose 2 (Nat.sub_le n 1); omega
  have hup : (Erdos669.maxLinesExactly 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
    have h1 : (3 * Erdos669.maxLinesExactly 3 n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hup_nat
    rw [Nat.cast_choose_two] at h1; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlow : (n : ℝ) ^ 2 / 6 - 2 * n ≤ Erdos669.maxLinesExactly 3 n := by
    have h1 : (((n - 1).choose 2 : ℕ) : ℝ) ≤ (3 * Erdos669.maxLinesExactly 3 n + 2 * n : ℝ) := by exact_mod_cast hlow_nat
    rw [Nat.cast_choose_two, Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith
  conv_rhs => rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
