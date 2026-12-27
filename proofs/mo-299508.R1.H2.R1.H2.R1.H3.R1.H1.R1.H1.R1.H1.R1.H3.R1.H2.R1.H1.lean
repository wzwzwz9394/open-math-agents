import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

private def coefficientLimit (h w s d : ℕ) : ℕ :=
  d ^ 2 / ((Nat.sqrt h + 2) * s) + w

private def slots (h w s : ℕ) : ℕ := 5 * Nat.sqrt h / s + 4 * w ^ 5 + w

private def coefficientSet (N h w D s : ℕ) : Set ℕ :=
  {p | h < p ∧ ∃ d t e x : ℕ,
    0 < d ∧ d ≤ D ∧ d ^ 2 ≤ h ∧ h < d ^ 2 * w ^ 4 ∧
    0 < t ∧ t ≤ coefficientLimit h w s d ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}

private def admissible (N h d t p e : ℕ) : Prop :=
  h < p ∧ 0 < e ∧ (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    ∃ x, x ≤ h ∧ t * (2 * p + d) = d ^ 2 * e + 4 * x

-- At fixed d and t the cofactor gap strictly decreases with p.
private lemma gap_order {N h d t p u e f : ℕ} (hd : d ≤ h) (hpu : p < u)
    (hp : admissible N h d t p e) (hu : admissible N h d t u f) : f < e := by
  obtain ⟨hp, he, heq, _⟩ := hp
  obtain ⟨hu, _, hfq, _⟩ := hu
  have hb : 2 * p - d < 2 * u - d := by omega
  have ha : N / (u + d) ^ 2 ≤ N / (p + d) ^ 2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right hpu.le d) 2)
      (pow_pos (by omega) 2)
  have hmul := Nat.mul_le_mul_left (4 * d) ha
  by_contra hn
  have hend : (2 * p - d) * e < (2 * u - d) * f :=
    (Nat.mul_lt_mul_of_pos_right hb he).trans_le (Nat.mul_le_mul_left _ (le_of_not_gt hn))
  omega

private def gapWidth (h d : ℕ) : ℕ := 4 * h / d ^ 2 + 1

private lemma gap_width {N h d t p u e f : ℕ} (hd : 0 < d)
    (hpu : p ≤ u) (hp : admissible N h d t p e) (hu : admissible N h d t u f) :
    e - f < gapWidth h d := by
  obtain ⟨_, _, _, x, hx, heq⟩ := hp
  obtain ⟨_, _, _, y, hy, hfq⟩ := hu
  have hmon : t * (2 * p + d) ≤ t * (2 * u + d) := Nat.mul_le_mul_left t (by omega)
  have hdiff : (e - f) * d ^ 2 ≤ 4 * h := by
    rw [Nat.sub_mul, mul_comm e, mul_comm f]
    omega
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (pow_pos hd 2)).2 hdiff)

private noncomputable def minGap (N h d t : ℕ) : ℕ := by
  classical
  exact if hex : ∃ e, ∃ p, admissible N h d t p e then Nat.find hex else 0

private lemma minGap_bounds {N h d t p e : ℕ} (hd : 0 < d) (hdh : d ≤ h)
    (hp : admissible N h d t p e) :
    minGap N h d t ≤ e ∧ e - minGap N h d t < gapWidth h d := by
  classical
  have hex : ∃ e, ∃ p, admissible N h d t p e := ⟨e, p, hp⟩
  rw [minGap, dif_pos hex]
  have hmin : Nat.find hex ≤ e := Nat.find_min' hex ⟨p, hp⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hpu : p ≤ u := by
    by_contra h
    have := gap_order hdh (lt_of_not_ge h) hu hp
    omega
  exact ⟨hmin, gap_width hd hpu hp hu⟩

-- Pack the coefficient and the cofactor gap offset into one bounded index.
private lemma slots_bound {h w s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hdh : d ^ 2 ≤ h) (hgap : h < d ^ 2 * w ^ 4) :
    coefficientLimit h w s d * gapWidth h d ≤ slots h w s := by
  let R := Nat.sqrt h
  let C := (R + 2) * s
  let D := d ^ 2
  let a := D / C
  let b := 4 * h / D
  have hD : 0 < D := pow_pos hd 2
  have ha : a * C ≤ D := Nat.div_mul_le_self _ _
  have hb : b * D ≤ 4 * h := Nat.div_mul_le_self _ _
  have hab : (a * (b + 1)) * C ≤ 5 * h := by
    calc
      _ = b * (a * C) + a * C := by ring
      _ ≤ b * D + D := Nat.add_le_add (Nat.mul_le_mul_left b ha) ha
      _ ≤ _ := by omega
  have hh : h ≤ R * (R + 2) := by
    calc
      h ≤ R * R + R + R := Nat.sqrt_le_add h
      _ = _ := by ring
  have hprod : (a * (b + 1) * s) * (R + 2) ≤ (5 * R) * (R + 2) := by
    calc
      _ = (a * (b + 1)) * C := by dsimp [C]; ring
      _ ≤ 5 * h := hab
      _ ≤ (5 * R) * (R + 2) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 5 hh
  have hsmall : a * (b + 1) ≤ 5 * R / s :=
    (Nat.le_div_iff_mul_le hs).2 (Nat.le_of_mul_le_mul_right hprod (by omega : 0 < R + 2))
  have hb' : b ≤ 4 * w ^ 4 := by
    have hb'' : b * D ≤ (4 * w ^ 4) * D := by
      calc
        _ ≤ 4 * h := hb
        _ ≤ 4 * (D * w ^ 4) := Nat.mul_le_mul_left 4 hgap.le
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hb'' hD
  change (a + w) * (b + 1) ≤ 5 * R / s + 4 * w ^ 5 + w
  calc
    _ = a * (b + 1) + w * b + w := by ring
    _ ≤ 5 * R / s + w * (4 * w ^ 4) + w :=
      Nat.add_le_add_right (Nat.add_le_add hsmall (Nat.mul_le_mul_left w hb')) w
    _ = _ := by ring

private lemma pack_lt {a b width cap : ℕ} (ha : a < cap) (hb : b < width) :
    width * a + b < cap * width := by
  calc
    _ < width * a + width := Nat.add_lt_add_left hb _
    _ = (a + 1) * width := by ring
    _ ≤ _ := Nat.mul_le_mul_right width ha

private lemma pack_injective {a b c e width : ℕ} (hb : b < width)
    (he : e < width) (heq : width * a + b = width * c + e) :
    a = c ∧ b = e := by
  have hmod := congrArg (fun x : ℕ => x % width) heq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt he] at hmod
  have hprod : width * a = width * c := by
    rw [hmod] at heq
    exact Nat.add_right_cancel heq
  exact ⟨(mul_right_inj' (by omega : width ≠ 0)).1 hprod, hmod⟩

private lemma count_coefficients (N h w D s : ℕ) (hs : 0 < s) :
    (coefficientSet N h w D s).ncard ≤ D * slots h w s := by
  classical
  let S := coefficientSet N h w D s
  let B := (Finset.Icc 1 D).product (Finset.range (slots h w s))
  have hwit (p : S) : ∃ d t e x : ℕ,
      0 < d ∧ d ≤ D ∧ d ^ 2 ≤ h ∧ h < d ^ 2 * w ^ 4 ∧
      0 < t ∧ t ≤ coefficientLimit h w s d ∧ 0 < e ∧ x ≤ h ∧
      (2 * (p : ℕ) - d) * e + t = 4 * d * (N / ((p : ℕ) + d) ^ 2) ∧
      t * (2 * (p : ℕ) + d) = d ^ 2 * e + 4 * x := p.property.2
  choose d t e x hd hdD hd2 hgap ht htT he hx hfirst hsecond using hwit
  have hp (p : S) : admissible N h (d p) (t p) p (e p) :=
    ⟨p.property.1, he p, hfirst p, x p, hx p, hsecond p⟩
  have hdh (p : S) : d p ≤ h := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hd2 p)
  have hbounds (p : S) := minGap_bounds (hd p) (hdh p) (hp p)
  let f : S → B := fun p =>
    ⟨(d p, gapWidth h (d p) * (t p - 1) + (e p - minGap N h (d p) (t p))), by
      apply Finset.mem_product.2
      refine ⟨Finset.mem_Icc.2 ⟨hd p, hdD p⟩, Finset.mem_range.2 ?_⟩
      have htlt : t p - 1 < coefficientLimit h w s (d p) := by
        have := ht p
        have := htT p
        omega
      exact (pack_lt htlt (hbounds p).2).trans_le (slots_bound hs (hd p) (hd2 p) (hgap p))⟩
  have hfinj : Function.Injective f := by
    intro p u hpq
    have hdEq : d p = d u := congrArg (fun b : B => (b : ℕ × ℕ).1) hpq
    have heq := congrArg (fun b : B => (b : ℕ × ℕ).2) hpq
    change gapWidth h (d p) * (t p - 1) + (e p - minGap N h (d p) (t p)) =
      gapWidth h (d u) * (t u - 1) + (e u - minGap N h (d u) (t u)) at heq
    rw [← hdEq] at heq
    have huwidth := (hbounds u).2
    rw [← hdEq] at huwidth
    obtain ⟨htEq, heEq⟩ := pack_injective (hbounds p).2 huwidth heq
    have htExact : t p = t u := by
      have := ht p
      have := ht u
      omega
    rw [← htExact] at heEq
    have hmp := (hbounds p).1
    have hmu := (hbounds u).1
    rw [← hdEq, ← htExact] at hmu
    have heExact : e p = e u := by omega
    have hup := hp u
    rw [← hdEq, ← htExact] at hup
    apply Subtype.ext
    rcases lt_trichotomy (p : ℕ) (u : ℕ) with hl | hl | hl
    · have := gap_order (hdh p) hl (hp p) hup
      omega
    · exact hl
    · have := gap_order (hdh p) hl hup (hp p)
      omega
  have hcard := Nat.card_le_card_of_injective f hfinj
  change Nat.card S ≤ Nat.card B at hcard
  have hBcard : Nat.card (↥B) = B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_coe_set_eq, hBcard] at hcard
  simpa [S, B, Finset.card_product, Nat.card_Icc] using hcard

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro N h w D s hs
  exact OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.count_coefficients N h w D s hs
