import OMAReductions.R_oeis_a237671_R1_H2_R1

private lemma carry_le_one {B x y j : ℕ} (hb : 2 ≤ B) :
    (x + y) / B ^ j = x / B ^ j + y / B ^ j ∨
    (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 := by
  rw [Nat.add_div (show 0 < B ^ j by positivity)]
  split_ifs <;> omega

private lemma two_segments_filter (p : ℕ → Bool) (l : List ℕ) (u1 v1 u2 v2 : ℕ)
    (h1 : u1 ≤ v1) (h12 : v1 ≤ u2) (h2 : u2 ≤ v2) (hb : v2 ≤ l.length)
    (k1 : ∀ i, u1 ≤ i → i < v1 → p ((l[i]?).getD 0) = true)
    (k2 : ∀ i, u2 ≤ i → i < v2 → p ((l[i]?).getD 0) = true) :
    (v1 - u1) + (v2 - u2) ≤ (l.filter p).length := by
  have htake : (v1 - u1) ≤ ((l.take v1).filter p).length := by
    refine OMA.R_oeis_a237671_R1_H2_R1.segment_filter p (l.take v1) u1 (v1 - u1) ?_ ?_
    · rw [List.length_take]; omega
    · intro i hi hi'
      rw [List.getElem?_take_of_lt (by omega)]
      exact k1 i hi (by omega)
  have hdrop : (v2 - u2) ≤ ((l.drop v1).filter p).length := by
    refine OMA.R_oeis_a237671_R1_H2_R1.segment_filter p (l.drop v1) (u2 - v1) (v2 - u2) ?_ ?_
    · rw [List.length_drop]; omega
    · intro i hi hi'
      rw [List.getElem?_drop]
      exact k2 (v1 + i) (by omega) (by omega)
  have hsplit : (l.filter p).length =
      ((l.take v1).filter p).length + ((l.drop v1).filter p).length := by
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  omega

private lemma nonzero_two_ranges {B x u1 v1 u2 v2 : ℕ} (hb : 2 ≤ B)
    (h1 : u1 ≤ v1) (h12 : v1 ≤ u2) (h2 : u2 ≤ v2)
    (k1 : ∀ i, u1 ≤ i → i < v1 → x / B ^ i % B ≠ 0)
    (k2 : ∀ i, u2 ≤ i → i < v2 → x / B ^ i % B ≠ 0) :
    (v1 - u1) + (v2 - u2) ≤ (Nat.digits B (OMA.S_oeis_a237671.sortDigits B x)).length := by
  rw [(OMA.R_oeis_a237671_R1_H2_R1.info hb x).2.length_eq]
  by_cases h2lt : u2 < v2
  · have hlen : v2 ≤ (Nat.digits B x).length := by
      by_contra! h
      have := k2 (v2 - 1) (by omega) (by omega)
      rw [OMA.R_oeis_a237671_R1_H2_R1.outside_zero hb (by omega)] at this
      exact this rfl
    exact two_segments_filter (· != 0) (Nat.digits B x) u1 v1 u2 v2 h1 h12 h2 hlen
      (fun i hi hi' => by
        rw [← OMA.R_oeis_a237671_R1_H2_R1.column_get hb x i]
        exact bne_iff_ne.mpr (k1 i hi hi'))
      (fun i hi hi' => by
        rw [← OMA.R_oeis_a237671_R1_H2_R1.column_get hb x i]
        exact bne_iff_ne.mpr (k2 i hi hi'))
  · have h2eq : v2 - u2 = 0 := by omega
    rw [h2eq, Nat.add_zero]
    by_cases h1lt : u1 < v1
    · have hv1len : v1 ≤ (Nat.digits B x).length := by
        by_contra! h
        have := k1 (v1 - 1) (by omega) (by omega)
        rw [OMA.R_oeis_a237671_R1_H2_R1.outside_zero hb (by omega)] at this
        exact this rfl
      exact OMA.R_oeis_a237671_R1_H2_R1.segment_filter _ _ u1 (v1 - u1) (by omega)
        fun i hi hi' => by
          rw [← OMA.R_oeis_a237671_R1_H2_R1.column_get hb x i]
          exact bne_iff_ne.mpr (k1 i hi (by omega))
    · have h1eq : v1 - u1 = 0 := by omega
      rw [h1eq]
      exact Nat.zero_le _

private lemma exists_first_le {f : ℕ → ℕ} {M t : ℕ} (h : ∃ j < M, f j ≤ t) :
    ∃ p < M, f p ≤ t ∧ ∀ j < p, t < f j := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj =>
    Nat.lt_of_not_ge fun hle => Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1, hle⟩⟩

theorem OMA.solution : OMA.R_oeis_a237671_R1_H2_R1.H1 := by
  open OMA.S_oeis_a237671 OMA.R_oeis_a237671_R1_H2_R1 in
  unfold OMA.R_oeis_a237671_R1_H2_R1.H1
  dsimp only
  intro B hB i K hLz hLx hLu
  have hb : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  set x := b B (i + 1)
  set y := b B (i + 2)
  set z := b B (i + 3)
  set w := b B (i + 4)
  set u := b B (i + 5)
  have hz_eq : z = sortDigits B (x + y) := by
    show b B ((i + 1) + 2) = sortDigits B (b B (i + 1) + b B (i + 2))
    rw [b, Nat.add_comm]
  have hw_eq : w = sortDigits B (y + z) := by
    show b B ((i + 2) + 2) = sortDigits B (b B (i + 2) + b B (i + 3))
    rw [b, Nat.add_comm]
  have hu_eq : u = sortDigits B (z + w) := by
    show b B ((i + 3) + 2) = sortDigits B (b B (i + 3) + b B (i + 4))
    rw [b, Nat.add_comm]
  have hxs : (Nat.digits B x).Pairwise (fun a b => b ≤ a) := sorted_term hb (i + 1)
  have hys : (Nat.digits B y).Pairwise (fun a b => b ≤ a) := sorted_term hb (i + 2)
  have hzs : (Nat.digits B z).Pairwise (fun a b => b ≤ a) := sorted_term hb (i + 3)
  have hx_mono := columns_mono hb hxs
  have hy_mono := columns_mono hb hys
  set Lx := (Nat.digits B x).length
  set Ly := (Nat.digits B y).length
  set Lz := (Nat.digits B z).length
  set H := max Lx Ly
  have hLx_H : Lx ≤ H := le_max_left _ _
  have hLy_H : Ly ≤ H := le_max_right _ _
  have hH_gt : 4 * K + 7 < H := hLx.trans_le hLx_H
  -- z > 0 so 0 < z % B
  have hx_pos : 0 < x := by
    by_contra h
    have : x = 0 := by omega
    have h0 : Lx = 0 := by change (Nat.digits B x).length = 0; rw [this, Nat.digits_zero, List.length_nil]
    omega
  have hz_pos_len : 0 < Lz := by
    by_contra h
    have hz0 : z = 0 := by
      have : Nat.digits B z = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hof := Nat.ofDigits_digits B z
      rw [this] at hof
      simpa using hof.symm
    have hxy_pos : 0 < x + y := by omega
    have hne : (Nat.digits B (x + y)).filter (· != 0) ≠ [] := by
      intro hemp
      have hmem : (Nat.digits B (x + y)).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hxy_pos.ne') ∈
          (Nat.digits B (x + y)).filter (· != 0) :=
        List.mem_filter.mpr ⟨List.getLast_mem _,
          bne_iff_ne.mpr (Nat.getLast_digit_ne_zero B hxy_pos.ne')⟩
      rw [hemp] at hmem
      simp at hmem
    have hperm := (info hb (x + y)).2
    rw [← hz_eq, hz0] at hperm
    simp at hperm
    exact hne (List.filter_eq_nil_iff.mpr fun a ha => by simp [hperm a ha])
  have hz_unit : 0 < z % B := by
    simpa using inside_pos hb hzs (i := 0) hz_pos_len
  -- Analyze digit sums f j = x/B^j%B + y/B^j%B for j < H
  let fx := fun j : ℕ => x / B ^ j % B
  let fy := fun j : ℕ => y / B ^ j % B
  let f := fun j : ℕ => fx j + fy j
  have hf_mono : Antitone f := fun a b hab =>
    Nat.add_le_add (hx_mono hab) (hy_mono hab)
  have hf_pos : ∀ j < H, 1 ≤ f j := by
    intro j hj
    rcases lt_or_ge j Lx with h1 | h1
    · have := inside_pos hb hxs h1; change 0 < fx j at this; change 1 ≤ fx j + fy j; omega
    · have h2 : j < Ly := by omega
      have := inside_pos hb hys h2; change 0 < fy j at this; change 1 ≤ fx j + fy j; omega
  have hxy_nz_le : ∀ u1 v1 u2 v2, u1 ≤ v1 → v1 ≤ u2 → u2 ≤ v2 →
      (∀ j, u1 ≤ j → j < v1 → (x + y) / B ^ j % B ≠ 0) →
      (∀ j, u2 ≤ j → j < v2 → (x + y) / B ^ j % B ≠ 0) →
      (v1 - u1) + (v2 - u2) ≤ K := by
    intro u1 v1 u2 v2 h1 h12 h2 k1 k2
    have := nonzero_two_ranges hb h1 h12 h2 k1 k2
    rw [← hz_eq] at this
    exact this.trans hLz
  -- Find p = first index < H with f p ≤ B - 1 (or H if none)
  have hp_ex : ∃ p ≤ H, (∀ j < p, B ≤ f j) ∧ (p < H → f p ≤ B - 1) := by
    by_cases h : ∃ j < H, f j ≤ B - 1
    · obtain ⟨p, hpH, hple, hpmin⟩ := exists_first_le h
      exact ⟨p, hpH.le, fun j hj => by have := hpmin j hj; omega, fun _ => hple⟩
    · push Not at h
      exact ⟨H, le_rfl, fun j hj => by have := h j hj; omega, fun hlt => (lt_irrefl H hlt).elim⟩
  obtain ⟨p, hpH, hp_lt, hp_ge⟩ := hp_ex
  -- Find q = first index < H with f q ≤ B - 2 (or H if none)
  have hq_ex : ∃ q ≤ H, (∀ j < q, B - 1 ≤ f j) ∧ (q < H → f q ≤ B - 2) := by
    by_cases h : ∃ j < H, f j ≤ B - 2
    · obtain ⟨q, hqH, hqle, hqmin⟩ := exists_first_le h
      exact ⟨q, hqH.le, fun j hj => by have := hqmin j hj; omega, fun _ => hqle⟩
    · push Not at h
      exact ⟨H, le_rfl, fun j hj => by have := h j hj; omega, fun hlt => (lt_irrefl H hlt).elim⟩
  obtain ⟨q, hqH, hq_lt, hq_ge⟩ := hq_ex
  have hpq : p ≤ q := by
    by_contra! hgt
    have h1 := hp_lt q hgt
    have h2 := hq_ge (hgt.trans_le hpH)
    omega
  -- Helper: if c_j = 0 and j < H and f j < B, then (x+y)/B^j%B ≠ 0 and c_{j+1} = 0
  have hno_carry_nz : ∀ j, j < H → f j < B → (x + y) / B ^ j = x / B ^ j + y / B ^ j →
      (x + y) / B ^ j % B ≠ 0 ∧ (x + y) / B ^ (j + 1) = x / B ^ (j + 1) + y / B ^ (j + 1) := by
    intro j hj hflt hc0
    have hpos := hf_pos j hj
    have hnz : (x + y) / B ^ j % B ≠ 0 := by
      have : (x + y) / B ^ j % B = f j := by
        rw [hc0]
        change (x / B ^ j + y / B ^ j) % B = f j
        have := sum_rem (x / B ^ j) (y / B ^ j) 0 B
        simpa [Nat.add_zero, f, fx, fy, Nat.mod_eq_of_lt hflt] using this
      omega
    have hcnext : (x + y) / B ^ (j + 1) = x / B ^ (j + 1) + y / B ^ (j + 1) := by
      have := move_carry hb (c := 0) (i := j) (by simpa using hc0)
      have hdiv : (x / B ^ j % B + y / B ^ j % B + 0) / B = 0 :=
        Nat.div_eq_of_lt (by change f j + 0 < B; omega)
      rw [hdiv] at this
      simpa using this
    exact ⟨hnz, hcnext⟩
  -- Rule out p = 0
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hp_eq : p = 0 := by omega
    subst hp_eq
    have hc_zero : ∀ j ≤ q, (x + y) / B ^ j = x / B ^ j + y / B ^ j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hjs
        have prev := ih (by omega)
        have hf_eq : f j = B - 1 := by
          have h1 := hp_ge (show 0 < H by omega)
          have h2 := hq_lt j (by omega : j < q)
          have h3 := hf_mono (Nat.zero_le j)
          omega
        have := move_carry hb (c := 0) (i := j) (by simpa using prev)
        have hdiv : (x / B ^ j % B + y / B ^ j % B + 0) / B = 0 :=
          Nat.div_eq_of_lt (by change f j + 0 < B; omega)
        rw [hdiv] at this
        simpa using this
    have hq_nz : ∀ j, 0 ≤ j → j < q → (x + y) / B ^ j % B ≠ 0 := by
      intro j _ hjq
      have h1 := hf_mono (Nat.zero_le j)
      have h2 := hp_ge (by omega : 0 < H)
      have h3 := hq_lt j hjq
      have hfeq : f j = B - 1 := by omega
      exact (hno_carry_nz j (by omega) (by omega) (hc_zero j hjq.le)).1
    have hq_tail : ∀ t j, j = q + t → j < H → (x + y) / B ^ j % B ≠ 0 := by
      intro t
      induction t with
      | zero =>
        intro j hj hjH
        have hje : j = q := by omega
        rw [hje]
        exact (hno_carry_nz q (by omega) (by have := hq_ge (by omega); omega) (hc_zero q le_rfl)).1
      | succ t _ =>
        intro j hj hjH
        have hc_prev : ∀ r, q ≤ r → r < H →
            (x + y) / B ^ r = x / B ^ r + y / B ^ r := by
          intro r hqr hrH
          have : ∃ d, r = q + d := ⟨r - q, by omega⟩
          obtain ⟨d, hd⟩ := this
          induction d generalizing r with
          | zero =>
            have hre : r = q := by omega
            rw [hre]
            exact hc_zero q le_rfl
          | succ d ihd =>
            have pr := ihd (q + d) (by omega) (by omega) rfl
            have hle := hq_ge (by omega : q < H)
            have hmono := hf_mono (show q ≤ q + d by omega)
            have hre : r = (q + d) + 1 := by omega
            rw [hre]
            exact (hno_carry_nz (q + d) (by omega) (by omega) pr).2
        have hle := hq_ge (by omega : q < H)
        have hmono := hf_mono (show q ≤ j by omega)
        exact (hno_carry_nz j hjH (by omega) (hc_prev j (by omega) hjH)).1
    have hbound := hxy_nz_le 0 q q H (by omega) le_rfl hqH
      hq_nz (fun j hj hjH => hq_tail (j - q) j (by omega) hjH)
    omega
  -- Since p ≥ 1, carry 1 enters at j = 1 and stays 1 through j = q
  have hc1_p : ∀ j, 1 ≤ j → j ≤ p →
      (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 := by
    intro j hj1 hjp
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        apply carry_step hb
        exact next_carry hb (j := 0) (by
          have := hp_lt 0 (by omega)
          simpa [f, fx, fy] using this)
      | succ k =>
        have prev := ih (by omega) (by omega)
        have := hp_lt (k + 1) (by omega)
        exact carry_adv hb prev (by change B ≤ f (k + 1) + 1; omega)
  have h1_nz : ∀ j, 1 ≤ j → j < p → (x + y) / B ^ j % B ≠ 0 := by
    intro j hj1 hjp
    have hc1 := hc1_p j hj1 hjp.le
    have hfge := hp_lt j hjp
    have hfx := Nat.mod_lt (x / B ^ j) hBpos
    have hfy := Nat.mod_lt (y / B ^ j) hBpos
    have hfj_ge : B ≤ x / B ^ j % B + y / B ^ j % B := hfge
    have hfj_lt : x / B ^ j % B + y / B ^ j % B + 1 - B < B := by omega
    rw [hc1, sum_rem, Nat.mod_eq_sub_mod (by omega : B ≤ x / B ^ j % B + y / B ^ j % B + 1),
      Nat.mod_eq_of_lt hfj_lt]
    omega
  have hc1_q : ∀ j, p ≤ j → j ≤ q →
      (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 := by
    intro j hpj hjq
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hpeq : j + 1 = p
      · rw [hpeq]; exact hc1_p p hp_pos le_rfl
      · have prev := ih (by omega) (by omega)
        have hfeq : f j = B - 1 := by
          have := hp_ge (show p < H by omega)
          have := hf_mono (show p ≤ j by omega)
          have := hq_lt j (by omega : j < q)
          omega
        exact carry_adv hb prev (by change B ≤ f j + 1; omega)
  have h2_nz : ∀ j, q ≤ j → j < H → (x + y) / B ^ j % B ≠ 0 := by
    intro j hqj hjH
    have hqlt : q < H := hqj.trans_lt hjH
    have hq_le := hq_ge hqlt
    have hq_c1 := hc1_q q hpq le_rfl
    by_cases hjeq : j = q
    · rw [hjeq]
      have hfpos := hf_pos q hqlt
      rw [hq_c1, sum_rem, Nat.mod_eq_of_lt (by change f q + 1 < B; omega)]
      change f q + 1 ≠ 0
      omega
    · have hc0 : ∀ r, q + 1 ≤ r → r < H →
          (x + y) / B ^ r = x / B ^ r + y / B ^ r := by
        intro r hqr hrH
        have : ∃ d, r = q + 1 + d := ⟨r - (q + 1), by omega⟩
        obtain ⟨d, hd⟩ := this
        induction d generalizing r with
        | zero =>
          have : r = q + 1 := by omega
          subst this
          have := move_carry hb hq_c1
          have hdiv : (x / B ^ q % B + y / B ^ q % B + 1) / B = 0 :=
            Nat.div_eq_of_lt (by change f q + 1 < B; omega)
          rw [hdiv] at this
          simpa using this
        | succ d ihd =>
          have pr := ihd (q + 1 + d) (by omega) (by omega) rfl
          have hmono := hf_mono (show q ≤ q + 1 + d by omega)
          have hre : r = (q + 1 + d) + 1 := by omega
          rw [hre]
          exact (hno_carry_nz (q + 1 + d) (by omega) (by omega) pr).2
      have hmono := hf_mono (show q ≤ j by omega)
      exact (hno_carry_nz j hjH (by omega) (hc0 j (by omega) hjH)).1
  -- Conclude (p - 1) + (H - q) ≤ K
  have hpq_bound : (p - 1) + (H - q) ≤ K :=
    hxy_nz_le 1 p q H hp_pos hpq hqH h1_nz h2_nz
  have hp_le : p ≤ K + 1 := by omega
  have hq_ge' : H - K ≤ q := by omega
  -- So for all j in [K+1, H-K), f j = B - 1
  have hmid_sum : ∀ j, K + 1 ≤ j → j < H - K → fx j + fy j = B - 1 := by
    intro j hj1 hj2
    have h1 := hp_ge (by omega : p < H)
    have h2 := hf_mono (show p ≤ j by omega)
    have h3 := hq_lt j (by omega : j < q)
    change f j = B - 1
    omega
  -- Define dx and dy at position K + 1
  set dx := fx (K + 1)
  set dy := fy (K + 1)
  have hd_sum : dx + dy = B - 1 := hmid_sum (K + 1) le_rfl (by omega)
  have hdx_pos : 0 < dx := by
    by_contra h
    have h0 : fx (K + 1) = 0 := by omega
    by_cases hlt : K + 1 < Lx
    · have := inside_pos hb hxs hlt; change 0 < fx (K + 1) at this; omega
    · omega
  have hdy_pos : 0 < dy := by
    by_contra h
    have h0 : fy (K + 1) = 0 := by omega
    have hLy_le : Ly ≤ K + 1 := by
      by_contra hlt
      have := inside_pos hb hys (by omega : K + 1 < Ly)
      change 0 < fy (K + 1) at this
      omega
    have hLw_le : (Nat.digits B w).length ≤ K + 2 := by
      have hwlen := total_width hb (k := K + 1) (x := y) (y := z) hLy_le (by omega)
      rw [hw_eq, (info hb (y + z)).2.length_eq]
      exact (List.length_filter_le _ _).trans hwlen
    have hLu_le : (Nat.digits B u).length ≤ K + 3 := by
      have hulen := total_width hb (k := K + 2) (x := z) (y := w) (by omega) hLw_le
      rw [hu_eq, (info hb (z + w)).2.length_eq]
      exact (List.length_filter_le _ _).trans hulen
    omega
  have hdy_lt : dy < B - 1 := by omega
  -- For all j in [K+1, H-K), fy j = dy
  have hy_mid : ∀ j, K + 1 ≤ j → j < H - K → y / B ^ j % B = dy := by
    intro j hj1 hj2
    have h1 : fx j ≤ dx := hx_mono hj1
    have h2 : fy j ≤ dy := hy_mono hj1
    have h3 : fx j + fy j = B - 1 := hmid_sum j hj1 hj2
    change fy j = dy
    omega
  -- Now prove H1 with H and c = dy
  refine ⟨H, dy, hLx_H, hdy_pos, hdy_lt, ?_, ?_⟩
  · -- flat B H (2*K+3) 0 (b B (i+3))
    refine ⟨by omega, hz_unit, fun j hj1 _ => outside_zero hb (by omega)⟩
  · -- flat B H (2*K+3) dy (b B (i+4))
    have hlen_yz : (Nat.digits B (y + z)).length ≤ H + 1 :=
      total_width hb hLy_H (by omega : Lz ≤ H)
    have hlen_w : (Nat.digits B w).length ≤ H + 1 := by
      rw [hw_eq, (info hb (y + z)).2.length_eq]
      exact (List.length_filter_le _ _).trans hlen_yz
    have hy_ge : ∀ j, j < H - K → dy ≤ y / B ^ j % B := by
      intro j hj
      by_cases hje : K + 1 ≤ j
      · rw [hy_mid j hje hj]
      · have hmono := hy_mono (show j ≤ K + 1 by omega)
        change dy ≤ y / B ^ j % B at hmono
        exact hmono
    -- Strict peak: dy < w % B
    have hpeak : dy < w % B := by
      rw [hw_eq]
      by_cases h0 : y % B + z % B < B
      · have hlt : dy < (y + z) / B ^ 0 % B := by
          simp only [pow_zero, Nat.div_one]
          rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
          have := hy_ge 0 (by omega)
          simp only [pow_zero, Nat.div_one] at this
          omega
        exact hlt.trans_le (peak_dom hb (y + z) 0)
      · have hcarry1 : (y + z) / B ^ 1 = y / B ^ 1 + z / B ^ 1 + 1 := by
          apply carry_step hb
          exact next_carry hb (j := 0) (by simpa using Nat.le_of_not_lt h0)
        have find_peak : ∀ t j, j + t = K + 1 →
            (y + z) / B ^ j = y / B ^ j + z / B ^ j + 1 →
            ∃ m, dy < (y + z) / B ^ m % B := by
          intro t
          induction t with
          | zero =>
            intro j hj hc1
            have hje : j = K + 1 := by omega
            refine ⟨j, ?_⟩
            rw [hc1, sum_rem, hy_mid j (by omega) (by omega),
              outside_zero hb (i := j) (by omega), Nat.add_zero,
              Nat.mod_eq_of_lt (by omega : dy + 1 < B)]
            omega
          | succ t ih =>
            intro j hj hc1
            by_cases hsum : y / B ^ j % B + z / B ^ j % B + 1 < B
            · refine ⟨j, ?_⟩
              rw [hc1, sum_rem, Nat.mod_eq_of_lt hsum]
              have := hy_ge j (by omega)
              omega
            · exact ih (j + 1) (by omega) (carry_adv hb hc1 (Nat.le_of_not_lt hsum))
        obtain ⟨m, hm⟩ := find_peak K 1 (by omega) hcarry1
        exact hm.trans_le (peak_dom hb (y + z) m)
    -- Middle digits of y + z on [K + 2, H - K) equal dy
    have hcarry0_K2 : (y + z) / B ^ (K + 2) = y / B ^ (K + 2) + z / B ^ (K + 2) + 0 := by
      rcases carry_le_one (B := B) (x := y) (y := z) (j := K + 1) hb with hc0 | hc1
      · rw [move_carry hb (c := 0) (by simpa using hc0),
          hy_mid (K + 1) le_rfl (by omega), outside_zero hb (i := K + 1) (by omega)]
        have : (dy + 0 + 0) / B = 0 := Nat.div_eq_of_lt (by omega)
        rw [this]
      · rw [move_carry hb hc1,
          hy_mid (K + 1) le_rfl (by omega), outside_zero hb (i := K + 1) (by omega)]
        have : (dy + 0 + 1) / B = 0 := Nat.div_eq_of_lt (by omega)
        rw [this]
    have hcarry0 : ∀ t j, j = K + 2 + t → j < H - K →
        (y + z) / B ^ j = y / B ^ j + z / B ^ j + 0 := by
      intro t
      induction t with
      | zero =>
        intro j hj _
        have : j = K + 2 := by omega
        subst this
        exact hcarry0_K2
      | succ t ih =>
        intro j hj hjt
        have prev := ih (K + 2 + t) rfl (by omega)
        have hje : j = (K + 2 + t) + 1 := by omega
        rw [hje, move_carry hb prev,
          hy_mid (K + 2 + t) (by omega) (by omega),
          outside_zero hb (i := K + 2 + t) (by omega)]
        have : (dy + 0 + 0) / B = 0 := Nat.div_eq_of_lt (by omega)
        rw [this]
    have hmid_yz : ∀ j, K + 2 ≤ j → j < H - K → (y + z) / B ^ j % B = dy := by
      intro j hlo hhi
      have hc0 := hcarry0 (j - (K + 2)) j (by omega) hhi
      rw [hc0, sum_rem, hy_mid j (by omega) hhi, outside_zero hb (i := j) (by omega),
        Nat.add_zero, Nat.mod_eq_of_lt (by omega : dy < B)]
    -- Restore sorted middle digits for w
    refine ⟨by omega, hpeak, ?_⟩
    intro j hlo hhi
    have hn : 0 < H - 2 * K - 2 := by omega
    have hmany : H - 2 * K - 2 ≤ (Nat.digits B w).count dy := by
      rw [hw_eq]
      exact many_at hb hdy_pos hn (i := K + 2) fun m hm1 hm2 =>
        hmid_yz m hm1 (by omega)
    exact restore_at hb (by rw [hw_eq]; exact (info hb (y + z)).1) hmany
      (by omega) (by omega)
