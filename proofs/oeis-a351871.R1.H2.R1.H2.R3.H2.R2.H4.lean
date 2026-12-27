import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2

-- Proof of hypothesis H4 of reduction oeis-a351871.R1.H2.R1.H2.R3.H2.R2.
-- Credit: @LiamQuatrevaux

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2_H4proof
open OMA.S_oeis_a351871

lemma unit0_contra
    (b0 b1 b2 b3 b4 v0 v1 v2 v3 v4 : ℕ)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3pos : 0 < b3) (hb4pos : 0 < b4)
    (hv0 : v0 ≠ 0)
    (he0 : Even v0) (he1 : Even v1) (he2 : Even v2)
    (he3 : Even v3) (he4 : Even v4)
    (hb3 : b3 = b0 + v0) (hb4 : b4 = b1 + v1)
    (hv3 : v3 = v0) (hv4 : v4 = v1)
    (h0b : (b0.gcd b1) * b2 = (b0.gcd b1)^2 + b0 + b1)
    (h0v : (b0.gcd b1) * v2 = v0 + v1)
    (h1b : (b1.gcd b2) * b3 = (b1.gcd b2)^2 + b1 + b2)
    (h1v : (b1.gcd b2) * v3 = v1 + v2)
    (h2b : (b2.gcd b3) * b4 = (b2.gcd b3)^2 + b2 + b3)
    (h2v : (b2.gcd b3) * v4 = v2 + v3)
    (hu : b0.gcd b1 = 1) : False := by
  have hg0 : b0.gcd b1 = 1 := hu
  have hv2 : v2 = v0 + v1 := by
    have h := h0v
    rw [hg0, one_mul] at h
    exact h
  have hb2eq : b2 = 1 + b0 + b1 := by
    have h := h0b
    rw [hg0] at h
    norm_num at h
    exact h
  have hv1pos : 0 < v1 := by
    by_contra h
    have hz : v1 = 0 := by omega
    have h2 := h2v
    rw [hv4, hz, Nat.mul_zero] at h2
    rw [hv3, hv2, hz] at h2
    omega
  set g1 := b1.gcd b2 with hg1def
  set g2 := b2.gcd b3 with hg2def
  have h1v' : g1 * v0 = v1 + v2 := by
    have := h1v; rw [hv3] at this; exact this
  have h2v' : g2 * v1 = v2 + v0 := by
    have := h2v; rw [hv4, hv3] at this; exact this
  have hg1pos : 0 < g1 := Nat.gcd_pos_of_pos_left _ hb1
  have hg2pos : 0 < g2 := Nat.gcd_pos_of_pos_left _ hb2
  have hg1ne : g1 ≠ 1 := by
    intro h
    have := h1v'
    rw [h, one_mul, hv2] at this
    omega
  have hg2ne : g2 ≠ 1 := by
    intro h
    have := h2v'
    rw [h, one_mul, hv2] at this
    omega
  have hg1ge : 2 ≤ g1 := by omega
  have hg2ge : 2 ≤ g2 := by omega
  set a := g1 - 1 with hadef
  set b := g2 - 1 with hbdef
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have haeq : a * v0 = 2 * v1 := by
    have h : g1 * v0 = v0 + 2 * v1 := by
      rw [hv2] at h1v'
      omega
    calc a * v0 = (g1 - 1) * v0 := rfl
      _ = g1 * v0 - v0 := by rw [Nat.sub_mul, one_mul]
      _ = 2 * v1 := by omega
  have hbeq : b * v1 = 2 * v0 := by
    have h : g2 * v1 = 2 * v0 + v1 := by
      have := h2v'
      rw [hv2] at this
      omega
    calc b * v1 = (g2 - 1) * v1 := rfl
      _ = g2 * v1 - v1 := by rw [Nat.sub_mul, one_mul]
      _ = 2 * v0 := by omega
  have hprod : a * b = 4 := by
    have hpos : 0 < v0 * v1 := Nat.mul_pos (Nat.pos_of_ne_zero hv0) hv1pos
    have hm : (a * b) * (v0 * v1) = 4 * (v0 * v1) := by
      calc (a * b) * (v0 * v1)
          = (a * v0) * (b * v1) := by ring
        _ = (2 * v1) * (2 * v0) := by rw [haeq, hbeq]
        _ = 4 * (v0 * v1) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hm
  have hle_a : a ≤ 4 := by
    have hb1 : 1 ≤ b := by omega
    have := Nat.mul_le_mul_left a hb1
    simpa [hprod] using this
  have hle_b : b ≤ 4 := by
    have ha1 : 1 ≤ a := by omega
    have := Nat.mul_le_mul_right b ha1
    simpa [hprod, mul_comm] using this
  have hcases : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by
    interval_cases a <;> omega
  have h1b' : g1 * b3 = g1^2 + b1 + b2 := h1b
  have h2b' : g2 * b4 = g2^2 + b2 + b3 := h2b
  rcases hcases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hg1 : g1 = 2 := by omega
    have hg2 : g2 = 5 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    rw [hv2] at h1v'
    omega
  · have hg1 : g1 = 3 := by omega
    have hg2 : g2 = 3 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    have hveq : v0 = v1 := by
      rw [hv2] at h1v'
      omega
    have hv04 : v0 = 4 := by
      have h1 := h1b'
      have h2 := h2b'
      have h0 := hb2eq
      rw [hveq] at h2v'
      omega
    have hb1eq : b1 = b0 + 1 := by
      have h2 := h2b'
      have h0 := hb2eq
      have hv := hv2
      omega
    have hb2eq2 : b2 = 2 * b1 := by
      have h0 := hb2eq
      omega
    have hb1dvd : b1 ∣ b2 := ⟨2, by omega⟩
    have hg1eqb1 : g1 = b1 := by
      rw [hg1def]
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.dvd_gcd (Nat.dvd_refl _) hb1dvd
    have hb1eq3 : b1 = 3 := by omega
    have hb2six : b2 = 6 := by omega
    have hb3six : b3 = 6 := by
      have h := hb3
      omega
    have hg2eq : g2 = 6 := by
      rw [hg2def, hb2six, hb3six]
      norm_num
    omega
  · have hg1 : g1 = 5 := by omega
    have hg2 : g2 = 2 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    rw [hv2] at h1v' h2v'
    omega


lemma unit1_contra
    (b0 b1 b2 b3 b4 v0 v1 v2 v3 v4 : ℕ)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3pos : 0 < b3) (hb4pos : 0 < b4)
    (hv0 : v0 ≠ 0)
    (he0 : Even v0) (he1 : Even v1) (he2 : Even v2)
    (he3 : Even v3) (he4 : Even v4)
    (hb3 : b3 = b0 + v0) (hb4 : b4 = b1 + v1)
    (hv3 : v3 = v0) (hv4 : v4 = v1)
    (h0b : (b0.gcd b1) * b2 = (b0.gcd b1)^2 + b0 + b1)
    (h0v : (b0.gcd b1) * v2 = v0 + v1)
    (h1b : (b1.gcd b2) * b3 = (b1.gcd b2)^2 + b1 + b2)
    (h1v : (b1.gcd b2) * v3 = v1 + v2)
    (h2b : (b2.gcd b3) * b4 = (b2.gcd b3)^2 + b2 + b3)
    (h2v : (b2.gcd b3) * v4 = v2 + v3)
    (hg34 : b3.gcd b4 = b0.gcd b1)
    (hu : b1.gcd b2 = 1) : False := by
  have hv1 : v1 ≠ 0 := by
    intro hz
    have h := h2v
    rw [hv4, hz, Nat.mul_zero, hv3] at h
    have hv0pos : 0 < v0 := Nat.pos_of_ne_zero hv0
    omega
  have h2b' : (b3.gcd b4) * (b2 + v2) = (b3.gcd b4)^2 + b3 + b4 := by
    rw [hg34]
    calc (b0.gcd b1) * (b2 + v2)
        = (b0.gcd b1) * b2 + (b0.gcd b1) * v2 := by ring
      _ = ((b0.gcd b1)^2 + b0 + b1) + (v0 + v1) := by rw [h0b, h0v]
      _ = (b0.gcd b1)^2 + b3 + b4 := by rw [hb3, hb4]; ring
  have h2v' : (b3.gcd b4) * v2 = v0 + v1 := by
    have h := h0v
    rw [← hg34] at h
    exact h
  exact unit0_contra b1 b2 b3 b4 (b2 + v2) v1 v2 v0 v1 v2
    hb2 hb3pos hb4pos (by omega) hv1 he1 he2 he0 he1 he2
    hb4 (by omega) (by omega) (by omega)
    h1b (by rw [hv3] at h1v; exact h1v)
    h2b (by rw [hv4, hv3] at h2v; exact h2v)
    h2b' h2v' hu

lemma unit2_contra
    (b0 b1 b2 b3 b4 v0 v1 v2 v3 v4 : ℕ)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3pos : 0 < b3) (hb4pos : 0 < b4)
    (hv0 : v0 ≠ 0)
    (he0 : Even v0) (he1 : Even v1) (he2 : Even v2)
    (he3 : Even v3) (he4 : Even v4)
    (hb3 : b3 = b0 + v0) (hb4 : b4 = b1 + v1)
    (hv3 : v3 = v0) (hv4 : v4 = v1)
    (h0b : (b0.gcd b1) * b2 = (b0.gcd b1)^2 + b0 + b1)
    (h0v : (b0.gcd b1) * v2 = v0 + v1)
    (h1b : (b1.gcd b2) * b3 = (b1.gcd b2)^2 + b1 + b2)
    (h1v : (b1.gcd b2) * v3 = v1 + v2)
    (h2b : (b2.gcd b3) * b4 = (b2.gcd b3)^2 + b2 + b3)
    (h2v : (b2.gcd b3) * v4 = v2 + v3)
    (hg34 : b3.gcd b4 = b0.gcd b1)
    (hg45 : b4.gcd (b2 + v2) = b1.gcd b2)
    (hu : b2.gcd b3 = 1) : False := by
  have hv2 : v2 ≠ 0 := by
    intro hz
    have h := h0v
    rw [hz, Nat.mul_zero] at h
    have hv0pos : 0 < v0 := Nat.pos_of_ne_zero hv0
    omega
  have h0v'' : (b2.gcd b3) * v1 = v2 + v0 := by
    have h := h2v
    rw [hv4, hv3] at h
    omega
  have h1b'' : (b3.gcd b4) * (b2 + v2) = (b3.gcd b4)^2 + b3 + b4 := by
    rw [hg34]
    calc (b0.gcd b1) * (b2 + v2)
        = (b0.gcd b1) * b2 + (b0.gcd b1) * v2 := by ring
      _ = ((b0.gcd b1)^2 + b0 + b1) + (v0 + v1) := by rw [h0b, h0v]
      _ = (b0.gcd b1)^2 + b3 + b4 := by rw [hb3, hb4]; ring
  have h1v'' : (b3.gcd b4) * v2 = v0 + v1 := by
    have h := h0v
    rw [← hg34] at h
    exact h
  have h2b'' : (b4.gcd (b2 + v2)) * (b3 + v0) =
      (b4.gcd (b2 + v2))^2 + b4 + (b2 + v2) := by
    rw [hg45]
    calc (b1.gcd b2) * (b3 + v0)
        = (b1.gcd b2) * b3 + (b1.gcd b2) * v0 := by ring
      _ = ((b1.gcd b2)^2 + b1 + b2) + (v1 + v2) := by
        rw [h1b]; have := h1v; rw [hv3] at this; rw [this]
      _ = (b1.gcd b2)^2 + b4 + (b2 + v2) := by rw [hb4]; ring
  have h2v'' : (b4.gcd (b2 + v2)) * v0 = v1 + v2 := by
    have h := h1v
    rw [hv3, ← hg45] at h
    exact h
  have hb2v2 : 0 < b2 + v2 := by
    have hv2pos : 0 < v2 := Nat.pos_of_ne_zero hv2
    omega
  exact unit0_contra b2 b3 b4 (b2 + v2) (b3 + v0) v2 v0 v1 v2 v0
    hb3pos hb4pos (by omega) (by omega) hv2 he2 he0 he1 he2 he0
    (by omega) (by omega) (by omega) (by omega)
    h2b h0v'' h1b'' h1v'' h2b'' h2v'' hu



end OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2_H4proof

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2.H4 := by
  intro b v _ _ hpos hmix hbP hbP1 hvP hvP1 heven hg2 hrec
  have h0 := hrec 0 (by omega)
  have h1 := hrec 1 (by omega)
  have h2 := hrec 2 (by omega)
  dsimp only at h0 h1 h2
  have hp1 := hpos 1 (by omega)
  have hp2 := hpos 2 (by omega)
  have hp3 := hpos 3 (by omega)
  have hp4 := hpos 4 (by omega)
  have hb4 : b 4 = b 1 + v 1 := by simpa using hbP1
  have hv4 : v 4 = v 1 := by simpa using hvP1
  have hgd34 : (b 3).gcd (b 4) = (b 0).gcd (b 1) := by
    have hk := h0.2.2 1 (by omega)
    norm_num at hk
    rw [← hbP, ← hb4] at hk
    exact hk
  have hgd45 : (b 4).gcd (b 2 + v 2) = (b 1).gcd (b 2) := by
    have hk := h1.2.2 1 (by omega)
    norm_num at hk
    rw [← hb4] at hk
    exact hk
  have he0 := heven 0 (by omega)
  have he1 := heven 1 (by omega)
  have he2 := heven 2 (by omega)
  have he3 := heven 3 (by omega)
  have he4 := heven 4 (by omega)
  by_cases hv0 : v 0 = 0
  · exact hv0
  · exact False.elim (OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2_H4proof.unit2_contra (b 0) (b 1) (b 2) (b 3) (b 4)
      (v 0) (v 1) (v 2) (v 3) (v 4) hp1 hp2 hp3 hp4 hv0 he0 he1 he2 he3 he4
      hbP hb4 hvP hv4 h0.1 h0.2.1 h1.1 h1.2.1 h2.1 h2.2.1 hgd34 hgd45 hg2)

