import OMAReductions.R_mo_338963_R2_H3_R1

namespace OMA.Mo338963

private theorem split_odd_parts (a k : ℕ) (hk : 0 < k) (hm : k < 2 ^ a) :
    ∃ g u v : ℕ, 0 < g ∧ Odd u ∧ Odd v ∧ k = g * u ∧ 2 ^ a - k = g * v := by
  induction a generalizing k with
  | zero => simp at hm; omega
  | succ a ih =>
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, Nat.mul_comm]
    rw [hpow] at hm
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨j, hj⟩ := he
      obtain ⟨g, u, v, hg, hu, hv, hku, hkv⟩ := ih j (by omega) (by omega)
      refine ⟨2 * g, u, v, by omega, hu, hv, ?_, ?_⟩
      · rw [show k = 2 * j by omega, hku, Nat.mul_assoc]
      · rw [hpow, show k = 2 * j by omega, ← Nat.mul_sub, hkv, Nat.mul_assoc]
    · refine ⟨1, k, 2 * 2 ^ a - k, by decide, ho, ?_, by simp, by simp [hpow]⟩
      rw [Nat.odd_iff] at ho ⊢
      omega

private theorem successive_choose_product (m k : ℕ) (hm : 0 < m) (hk : 2 ≤ k) :
    k * ((k - 1) * (m + 1).choose k) = m * ((m + 1) * (m - 1).choose (k - 2)) := by
  have first := Nat.add_one_mul_choose_eq m (k - 1)
  have second := Nat.add_one_mul_choose_eq (m - 1) (k - 2)
  rw [show k - 1 + 1 = k by omega] at first
  rw [show m - 1 + 1 = m by omega, show k - 2 + 1 = k - 1 by omega] at second
  calc
    _ = (k - 1) * ((m + 1).choose k * k) := by ring
    _ = (k - 1) * ((m + 1) * m.choose (k - 1)) := by rw [first]
    _ = (m + 1) * (m.choose (k - 1) * (k - 1)) := by ring
    _ = (m + 1) * (m * (m - 1).choose (k - 2)) := by rw [second]
    _ = _ := by ring

private theorem choose_even_after_pow (a l : ℕ) (hl : 2 ≤ l) (hm : l < 2 ^ a) :
    Even ((2 ^ a + 1).choose l) := by
  have hdiv (j : ℕ) (hj : 0 < j) (hlt : j < 2 ^ a) : 2 ∣ (2 ^ a).choose j := by
    have hn : ¬ 2 ^ a ∣ j := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hj hd)
    simpa using CharacterDegreeSieve.sparse_row Nat.prime_two a 1 j hn
  have eq : (2 ^ a + 1).choose l = (2 ^ a).choose (l - 1) + (2 ^ a).choose l := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.choose_succ_succ']
    rw [show l - 1 + 1 = l by omega]
  rw [eq, even_iff_two_dvd]
  exact Nat.dvd_add (hdiv (l - 1) (by omega) (by omega)) (hdiv l (by omega) hm)

/-- The degree sets in rows two and three are disjoint at size `2^a + 1`.
After cancelling the common power of two, the row-two expression has
valuation one and the row-three expression is divisible by four. -/
theorem no_collision_after_pow (a k l : ℕ) (hn : 8 ≤ 2 ^ a + 1)
    (hk : 3 ≤ k) (hhalf : 2 * k ≤ 2 ^ a + 1)
    (hl : 3 ≤ l) (hupper : l ≤ 2 ^ a + 1 - 3) :
    2 * (2 ^ a + 1 - 2) * (2 ^ a + 1 - 1 - k) * (k - 1) * (2 ^ a + 1).choose k ≠
      (2 ^ a + 1 - 1) * (2 ^ a + 1 - 2 - l) * (l - 1) * (l - 2) * (2 ^ a + 1).choose l := by
  intro collision
  let m : ℕ := 2 ^ a
  change 8 ≤ m + 1 at hn
  change 2 * k ≤ m + 1 at hhalf
  change l ≤ m + 1 - 3 at hupper
  change 2 * (m + 1 - 2) * (m + 1 - 1 - k) * (k - 1) * (m + 1).choose k =
    (m + 1 - 1) * (m + 1 - 2 - l) * (l - 1) * (l - 2) * (m + 1).choose l at collision
  rw [show m + 1 - 2 = m - 1 by omega, Nat.add_sub_cancel] at collision
  obtain ⟨g, u, v, hg, hu, hv, hku, hkv⟩ := split_odd_parts a k (by omega) (by change k < m; omega)
  change m - k = g * v at hkv
  let b := (k - 1) * (m + 1).choose k
  let e := (m + 1) * (m - 1).choose (k - 2)
  let t := (m - 1 - l) * (l - 1) * (l - 2) * (m + 1).choose l
  have ee : k * b = m * e := successive_choose_product m k (by omega) (by omega)
  have hscale : u * ((m - k) * b) = m * (v * e) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (u * ((m - k) * b)) = (m - k) * (k * b) := by rw [hku]; ring
      _ = g * (m * (v * e)) := by rw [ee, hkv]; ring
  have e3 : 2 * (m - 1) * ((m - k) * b) = m * t := by
    simpa only [b, t, Nat.mul_assoc] using collision
  have hdivide : 2 * ((m - 1) * (v * e)) = u * t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m by omega)
    calc
      m * (2 * ((m - 1) * (v * e))) = 2 * (m - 1) * (m * (v * e)) := by ring
      _ = u * (2 * (m - 1) * ((m - k) * b)) := by rw [← hscale]; ring
      _ = m * (u * t) := by rw [e3]; ring
  have hm_even : Even m := by
    have apos : 1 ≤ a := by
      by_contra! h
      have ha : a = 0 := by omega
      have hsmall : m = 1 := by simp [m, ha]
      omega
    apply even_iff_two_dvd.mpr
    change 2 ^ 1 ∣ 2 ^ a
    exact Nat.pow_dvd_pow _ apos
  have hchoose : Odd ((m - 1).choose (k - 2)) := by
    have hn2 := CharacterDegreeSieve.hook_unit (p := 2) (m := 1) Nat.prime_two
      (by decide) (by decide) a (k - 2) (by simpa only [one_mul] using (show k - 2 < m by omega))
    rw [Nat.odd_iff]
    rw [Nat.dvd_iff_mod_eq_zero] at hn2
    simp only [one_mul] at hn2
    change ¬ (m - 1).choose (k - 2) % 2 = 0 at hn2
    omega
  have hmleft : Odd (m - 1) := by rw [Nat.even_iff] at hm_even; rw [Nat.odd_iff]; omega
  have hmright : Odd (m + 1) := by rw [Nat.even_iff] at hm_even; rw [Nat.odd_iff]; omega
  have hL : Odd ((m - 1) * (v * e)) := hmleft.mul (hv.mul (hmright.mul hchoose))
  have hcoeff : Even ((m - 1 - l) * (l - 1) * (l - 2)) := by
    rcases Nat.even_or_odd l with he | ho
    · have h : Even (l - 2) := by rw [Nat.even_iff] at he ⊢; omega
      exact h.mul_left _
    · have h : Even (l - 1) := by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
      exact (h.mul_left _).mul_right _
  have hbinom : Even ((m + 1).choose l) :=
    choose_even_after_pow a l (by omega) (by change l < m; omega)
  obtain ⟨x, hx⟩ := hcoeff
  obtain ⟨y, hy⟩ := hbinom
  have hfour : 4 ∣ u * t := ⟨u * x * y, by dsimp [t]; rw [hx, hy]; ring⟩
  rw [← hdivide, Nat.dvd_iff_mod_eq_zero] at hfour
  rw [Nat.odd_iff] at hL
  omega

end OMA.Mo338963


theorem OMA.solution : OMA.R_mo_338963_R2_H3_R1.H1 := OMA.Mo338963.no_collision_after_pow
