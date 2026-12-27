import OMAReductions.R_mo_191889_R2_H2_R1_H4_R1

-- Step mo-191889.R2.H2.R1.H4.R1.H1: hypothesis H1 of reduction mo-191889.R2.H2.R1.H4.R1
-- Credit: @ebastos

namespace QuarticCensus

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 110

private lemma noDivFrom_spec (n d fuel : ℕ) (h : noDivFrom n d fuel = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDivFrom] at h
  | succ fuel ih =>
    unfold noDivFrom at h
    by_cases h1 : n < d * d
    · intro k hk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · simp [h2] at h
      · have h2b : (n % d == 0) = false := beq_false_of_ne h2
        rw [h2b] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hkk hdvd
        by_cases hkd : k = d
        · subst hkd
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) hkk hdvd

private lemma isPrimeB_spec {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn2, hnd⟩ := h
  have hspec := noDivFrom_spec n 2 110 hnd
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact hspec n.minFac hge2 (by simpa [sq] using hsq) (Nat.minFac_dvd n)

private def qrMasks : List (ℕ × ℕ) :=
  [(3, 3), (5, 19), (7, 23), (11, 571), (13, 5659), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791), (37, 96068509339), (43, 3678700564051), (47, 4626135339999), (53, 5310023542746835), (59, 156326468341437115), (61, 1662926210933060155), (67, 61808106872519771731), (71, 20052041432995567487), (79, 89932533647391829339959), (83, 2911111237809585785085595)]

private def qrMaskOk (p mask : ℕ) : Bool :=
  (List.range p).all fun a => ((mask >>> ((a * a) % p)) &&& 1) == 1

private lemma qrMasks_valid :
    qrMasks.all (fun pm => decide (0 < pm.1) && qrMaskOk pm.1 pm.2) = true := by
  decide +kernel

private def notSquareB (q : ℕ) : Bool :=
  qrMasks.any fun pm => ((pm.2 >>> (q % pm.1)) &&& 1) == 0

private lemma notSquareB_spec {q m : ℕ} (h : notSquareB q = true) : q ≠ m ^ 2 := by
  intro heq
  subst heq
  unfold notSquareB at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨p, mask⟩, hmem, hbit0⟩ := h
  have hval := List.all_eq_true.mp qrMasks_valid (p, mask) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨hp, hok⟩ := hval
  unfold qrMaskOk at hok
  have ha_mem : m % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt m hp)
  have hbit1 := List.all_eq_true.mp hok (m % p) ha_mem
  have hmod : m ^ 2 % p = ((m % p) * (m % p)) % p := by
    rw [sq, Nat.mul_mod]
  rw [hmod] at hbit0
  simp only [beq_iff_eq] at hbit0 hbit1
  omega

private lemma dvd_pow3_of_quartic {p : ℕ} {r x y : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1)
    (hr : ((p ^ 3 : ℕ) : ℤ) ∣ r ^ 4 + 1)
    (hxy : ((p ^ 3 : ℕ) : ℤ) ∣ x ^ 4 + y ^ 4)
    (hny : ¬ (p : ℤ) ∣ y) :
    ((p ^ 3 : ℕ) : ℤ) ∣ x - r * y ∨
    ((p ^ 3 : ℕ) : ℤ) ∣ x + r * y ∨
    ((p ^ 3 : ℕ) : ℤ) ∣ x - r ^ 3 * y ∨
    ((p ^ 3 : ℕ) : ℤ) ∣ x + r ^ 3 * y := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_p3 : (p : ℤ) ∣ ((p ^ 3 : ℕ) : ℤ) := by
    exact_mod_cast (⟨p ^ 2, by ring⟩ : p ∣ p ^ 3)
  have hrp : (p : ℤ) ∣ r ^ 4 + 1 := hp_dvd_p3.trans hr
  have hxyp : (p : ℤ) ∣ x ^ 4 + y ^ 4 := hp_dvd_p3.trans hxy
  have hprod_id :
      (x - r * y) * (x + r * y) * (x - r ^ 3 * y) * (x + r ^ 3 * y) =
      (x ^ 4 + y ^ 4) + (r ^ 4 + 1) * ((r ^ 4 - 1) * y ^ 4 - r ^ 2 * x ^ 2 * y ^ 2) := by
    ring
  have hprod_dvd : (p : ℤ) ∣ (x - r * y) * (x + r * y) * (x - r ^ 3 * y) * (x + r ^ 3 * y) := by
    rw [hprod_id]
    exact dvd_add hxyp (dvd_mul_of_dvd_left hrp _)
  have lift : ∀ s : ℤ, ((p ^ 3 : ℕ) : ℤ) ∣ s ^ 4 + 1 → (p : ℤ) ∣ x - s * y →
      ((p ^ 3 : ℕ) : ℤ) ∣ x - s * y := by
    intro s hs4 hps
    have hdiff : ((p ^ 3 : ℕ) : ℤ) ∣ x ^ 4 - (s * y) ^ 4 := by
      have hid : x ^ 4 - (s * y) ^ 4 = (x ^ 4 + y ^ 4) - y ^ 4 * (s ^ 4 + 1) := by ring
      rw [hid]
      exact dvd_sub hxy (dvd_mul_of_dvd_right hs4 _)
    let F : ℤ := x ^ 3 + x ^ 2 * (s * y) + x * (s * y) ^ 2 + (s * y) ^ 3
    have hfac : x ^ 4 - (s * y) ^ 4 = (x - s * y) * F := by dsimp [F]; ring
    rw [hfac] at hdiff
    have hF_mod : (p : ℤ) ∣ F - 4 * (s * y) ^ 3 := by
      have hid : F - 4 * (s * y) ^ 3 =
          (x - s * y) * (x ^ 2 + 2 * x * (s * y) + 3 * (s * y) ^ 2) := by dsimp [F]; ring
      rw [hid]
      exact dvd_mul_of_dvd_left hps _
    have hnp_4 : ¬ (p : ℤ) ∣ 4 := by
      intro hd
      have hnat : p ∣ 4 := by exact_mod_cast hd
      have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hnat
      have : 2 ≤ p := hp.two_le
      omega
    have hnp_s : ¬ (p : ℤ) ∣ s := by
      intro hd
      have hs4p : (p : ℤ) ∣ s ^ 4 + 1 := hp_dvd_p3.trans hs4
      have h1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = (s ^ 4 + 1) - s * s ^ 3 := by ring
        rw [this]
        exact dvd_sub hs4p (dvd_mul_of_dvd_left hd _)
      exact hp_prime.not_isUnit (isUnit_of_dvd_one h1)
    have hnp_sy : ¬ (p : ℤ) ∣ s * y := fun h =>
      (hp_prime.dvd_or_dvd h).elim hnp_s hny
    have hnp_sy3 : ¬ (p : ℤ) ∣ (s * y) ^ 3 := fun h => hnp_sy (hp_prime.dvd_of_dvd_pow h)
    have hnp_4sy3 : ¬ (p : ℤ) ∣ 4 * (s * y) ^ 3 := fun h =>
      (hp_prime.dvd_or_dvd h).elim hnp_4 hnp_sy3
    have hnp_F : ¬ (p : ℤ) ∣ F := fun hF =>
      hnp_4sy3 (by simpa using dvd_sub hF hF_mod)
    have hcop_p : IsCoprime (p : ℤ) F := hp_prime.coprime_iff_not_dvd.mpr hnp_F
    have hcop_p3 : IsCoprime ((p ^ 3 : ℕ) : ℤ) F := by
      rw [Nat.cast_pow]
      exact hcop_p.pow_left
    exact hcop_p3.dvd_of_dvd_mul_right hdiff
  have hr3_4 : ((p ^ 3 : ℕ) : ℤ) ∣ (r ^ 3) ^ 4 + 1 := by
    have hid : (r ^ 3) ^ 4 + 1 = (r ^ 4 + 1) * (r ^ 8 - r ^ 4 + 1) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left hr _
  rcases hp_prime.dvd_or_dvd hprod_dvd with h123 | h4
  · rcases hp_prime.dvd_or_dvd h123 with h12 | h3
    · rcases hp_prime.dvd_or_dvd h12 with h1 | h2
      · exact Or.inl (lift r hr h1)
      · exact Or.inr (Or.inl (by
          have := lift (-r) (by convert hr using 1; ring) (by simpa [sub_neg_eq_add] using h2)
          simpa [sub_neg_eq_add] using this))
    · exact Or.inr (Or.inr (Or.inl (lift (r ^ 3) hr3_4 h3)))
  · exact Or.inr (Or.inr (Or.inr (by
      have := lift (-(r ^ 3)) (by convert hr3_4 using 1; ring) (by simpa [sub_neg_eq_add] using h4)
      simpa [sub_neg_eq_add] using this)))

private lemma symmetrize_root {p : ℕ} {r x y : ℤ}
    (hr : ((p ^ 3 : ℕ) : ℤ) ∣ r ^ 4 + 1)
    (h4 : ((p ^ 3 : ℕ) : ℤ) ∣ x - r * y ∨
          ((p ^ 3 : ℕ) : ℤ) ∣ x + r * y ∨
          ((p ^ 3 : ℕ) : ℤ) ∣ x - r ^ 3 * y ∨
          ((p ^ 3 : ℕ) : ℤ) ∣ x + r ^ 3 * y) :
    ∃ x' y' : ℤ, ((p ^ 3 : ℕ) : ℤ) ∣ x' - r * y' ∧
      ((x'.natAbs = x.natAbs ∧ y'.natAbs = y.natAbs) ∨
       (x'.natAbs = y.natAbs ∧ y'.natAbs = x.natAbs)) := by
  rcases h4 with h | h | h | h
  · exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨-x, y, ?_, Or.inl ⟨Int.natAbs_neg x, rfl⟩⟩
    have : -x - r * y = -(x + r * y) := by ring
    rw [this]
    exact dvd_neg.mpr h
  · refine ⟨-y, x, ?_, Or.inr ⟨Int.natAbs_neg y, rfl⟩⟩
    have hid : -y - r * x = -r * (x - r ^ 3 * y) - (r ^ 4 + 1) * y := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hr _)
  · refine ⟨y, x, ?_, Or.inr ⟨rfl, rfl⟩⟩
    have hid : y - r * x = -r * (x + r ^ 3 * y) + (r ^ 4 + 1) * y := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hr _)

private lemma not_dvd_of_coprime_quartic {p x y : ℕ} (hp : p.Prime)
    (hcop : x.Coprime y) (hdvd : p ^ 3 ∣ x ^ 4 + y ^ 4) : ¬ (p : ℤ) ∣ (y : ℤ) := by
  intro hy
  have hy_nat : p ∣ y := by exact_mod_cast hy
  have hp_sum : p ∣ x ^ 4 + y ^ 4 := dvd_trans ⟨p ^ 2, by ring⟩ hdvd
  have hp_y4 : p ∣ y ^ 4 := dvd_pow hy_nat (by decide)
  have hp_x4 : p ∣ x ^ 4 := (Nat.dvd_add_left hp_y4).mp hp_sum
  have hp_x : p ∣ x := hp.dvd_of_dvd_pow hp_x4
  have hp_gcd : p ∣ x.gcd y := Nat.dvd_gcd hp_x hy_nat
  rw [hcop.gcd_eq_one] at hp_gcd
  exact hp.not_dvd_one hp_gcd

private def badPointB (d3 x y : ℕ) : Bool :=
  let a := min x y
  let b := max x y
  decide (a == 0) || decide (¬ (a < b)) || decide (¬ (64 < b)) || decide (¬ (b ≤ 8192)) ||
    decide (a % 2 == b % 2) || notSquareB ((a ^ 4 + b ^ 4) / d3)

private lemma badPointB_spec {d3 m x y : ℕ} (hd3 : 0 < d3)
    (hbad : badPointB d3 x y = true)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2) (heq : x ^ 4 + y ^ 4 = d3 * m ^ 2) : False := by
  unfold badPointB at hbad
  have hmin : min x y = x := min_eq_left hxy.le
  have hmax : max x y = y := max_eq_right hxy.le
  rw [hmin, hmax] at hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
  rcases hbad with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · omega
  · exact h2 hxy
  · exact h3 hy64
  · exact h4 hy8192
  · exact hpar h5
  · have hq : (x ^ 4 + y ^ 4) / d3 = m ^ 2 := by
      rw [heq, Nat.mul_div_right _ hd3]
    exact notSquareB_spec h6 hq

private lemma natAbs_eq_of_cross_eq {x y u v : ℕ} (hx : 0 < x)
    (hxy : x.Coprime y) (huv : u.Coprime v) (hcross : x * v = y * u) :
    x = u ∧ y = v := by
  have hx_dvd_u : x ∣ u := hxy.dvd_of_dvd_mul_left ⟨v, by linarith⟩
  have hu_dvd_x : u ∣ x := huv.dvd_of_dvd_mul_right ⟨y, by linarith⟩
  have hxu : x = u := Nat.dvd_antisymm hx_dvd_u hu_dvd_x
  subst hxu
  have hyv : v = y := Nat.eq_of_mul_eq_mul_left hx (by linarith : x * v = x * y)
  exact ⟨rfl, hyv.symm⟩

private lemma single_vec_elim {d m x y : ℕ} {x' y' u0 u1 : ℤ}
    (hd_pos : 0 < d)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = d ^ 3 * m ^ 2)
    (hperm : (x'.natAbs = x ∧ y'.natAbs = y) ∨ (x'.natAbs = y ∧ y'.natAbs = x))
    (hcross_dvd : ((d ^ 3 : ℕ) : ℤ) ∣ x' * u1 - y' * u0)
    (hu_ne : 0 < u0.natAbs + u1.natAbs)
    (hsmall : 8192 * (u0.natAbs + u1.natAbs) < d ^ 3)
    (hbad : badPointB (d ^ 3) (u0.natAbs / Nat.gcd u0.natAbs u1.natAbs)
      (u1.natAbs / Nat.gcd u0.natAbs u1.natAbs) = true) : False := by
  have hx'le : x'.natAbs ≤ 8192 := by rcases hperm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hy'le : y'.natAbs ≤ 8192 := by rcases hperm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hcross_lt : (x' * u1 - y' * u0).natAbs < d ^ 3 := by
    have htri : |x' * u1 - y' * u0| ≤ |x' * u1| + |y' * u0| := abs_sub _ _
    have h1 : (x' * u1 - y' * u0).natAbs ≤ x'.natAbs * u1.natAbs + y'.natAbs * u0.natAbs := by
      have hcast : ((x' * u1 - y' * u0).natAbs : ℤ) ≤
          ((x'.natAbs * u1.natAbs + y'.natAbs * u0.natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        simpa [abs_mul, Int.natCast_natAbs] using htri
      exact_mod_cast hcast
    have h2 : x'.natAbs * u1.natAbs + y'.natAbs * u0.natAbs ≤ 8192 * (u0.natAbs + u1.natAbs) := by
      have ha : x'.natAbs * u1.natAbs ≤ 8192 * u1.natAbs := Nat.mul_le_mul_right _ hx'le
      have hb : y'.natAbs * u0.natAbs ≤ 8192 * u0.natAbs := Nat.mul_le_mul_right _ hy'le
      linarith
    omega
  have hcross_zero : x' * u1 - y' * u0 = 0 := by
    by_contra hne
    have hnat_dvd : d ^ 3 ∣ (x' * u1 - y' * u0).natAbs := by
      exact_mod_cast (Int.dvd_natAbs.mpr hcross_dvd)
    have hpos : 0 < (x' * u1 - y' * u0).natAbs := Int.natAbs_pos.mpr hne
    have hle : d ^ 3 ≤ (x' * u1 - y' * u0).natAbs := Nat.le_of_dvd hpos hnat_dvd
    omega
  have hcross_eq_nat : x'.natAbs * u1.natAbs = y'.natAbs * u0.natAbs := by
    have h1 : x' * u1 = y' * u0 := sub_eq_zero.mp hcross_zero
    have h2 := congrArg Int.natAbs h1
    simpa [Int.natAbs_mul] using h2
  have hx'pos : 0 < x'.natAbs := by rcases hperm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hy'pos : 0 < y'.natAbs := by rcases hperm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hcop' : x'.natAbs.Coprime y'.natAbs := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hcop
    · rw [h1, h2]; exact hcop.symm
  let g : ℕ := Nat.gcd u0.natAbs u1.natAbs
  have hg_pos : 0 < g := by
    by_cases h0 : u0.natAbs = 0
    · have h1 : 0 < u1.natAbs := by omega
      dsimp [g]; rw [h0, Nat.gcd_zero_left]; exact h1
    · exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h0)
  let a0 : ℕ := u0.natAbs / g
  let a1 : ℕ := u1.natAbs / g
  have ha0 : g * a0 = u0.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ha1 : g * a1 = u1.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha_cop : a0.Coprime a1 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross_red : x'.natAbs * a1 = y'.natAbs * a0 := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (x'.natAbs * a1) = x'.natAbs * (g * a1) := by ring
      _ = x'.natAbs * u1.natAbs := by rw [ha1]
      _ = y'.natAbs * u0.natAbs := hcross_eq_nat
      _ = y'.natAbs * (g * a0) := by rw [ha0]
      _ = g * (y'.natAbs * a0) := by ring
  obtain ⟨hxu, hyv⟩ := natAbs_eq_of_cross_eq hx'pos hcop' ha_cop hcross_red
  have hbad_xy : badPointB (d ^ 3) x y = true := by
    change badPointB (d ^ 3) a0 a1 = true at hbad
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← hxu, ← hyv, h1, h2] at hbad
    · have hcomm : badPointB (d ^ 3) a0 a1 = badPointB (d ^ 3) a1 a0 := by
        unfold badPointB
        rw [min_comm, max_comm]
      rw [hcomm, ← hxu, ← hyv, h1, h2] at hbad
      exact hbad
  exact badPointB_spec (pow_pos hd_pos 3) hbad_xy hx hxy hy64 hy8192 hpar heq

private def checkBoxA (d3 : ℕ) (u0 u1 v0 v1 : ℤ) (amax : ℕ) (b : ℤ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let a : ℤ := (rem : ℤ) - (amax : ℤ)
    let x' := a * u0 + b * v0
    let y' := a * u1 + b * v1
    badPointB d3 x'.natAbs y'.natAbs && checkBoxA d3 u0 u1 v0 v1 amax b rem

private lemma checkBoxA_spec {d3 : ℕ} {u0 u1 v0 v1 : ℤ} {amax : ℕ} {b : ℤ} (rem : ℕ)
    (h : checkBoxA d3 u0 u1 v0 v1 amax b rem = true) :
    ∀ k : ℕ, k < rem →
      badPointB d3 (((k : ℤ) - (amax : ℤ)) * u0 + b * v0).natAbs
        (((k : ℤ) - (amax : ℤ)) * u1 + b * v1).natAbs = true := by
  induction rem with
  | zero => intro k hk; omega
  | succ rem ih =>
    unfold checkBoxA at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    by_cases hkr : k = rem
    · subst hkr; exact h.1
    · exact ih h.2 k (by omega)

private def checkBoxB (d3 : ℕ) (u0 u1 v0 v1 : ℤ) (amax : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    checkBoxA d3 u0 u1 v0 v1 amax (rem : ℤ) (2 * amax + 1) &&
      checkBoxB d3 u0 u1 v0 v1 amax rem

private lemma checkBoxB_spec {d3 : ℕ} {u0 u1 v0 v1 : ℤ} {amax : ℕ} (rem : ℕ)
    (h : checkBoxB d3 u0 u1 v0 v1 amax rem = true) :
    ∀ j k : ℕ, j < rem → k < 2 * amax + 1 →
      badPointB d3 (((k : ℤ) - (amax : ℤ)) * u0 + (j : ℤ) * v0).natAbs
        (((k : ℤ) - (amax : ℤ)) * u1 + (j : ℤ) * v1).natAbs = true := by
  induction rem with
  | zero => intro j _ hj; omega
  | succ rem ih =>
    unfold checkBoxB at h
    simp only [Bool.and_eq_true] at h
    intro j k hj hk
    by_cases hjr : j = rem
    · subst hjr; exact checkBoxA_spec _ h.1 k hk
    · exact ih h.2 j k (by omega) hk

private lemma med_box_elim {p m x y amax bmax : ℕ} {r x' y' u0 u1 v0 v1 : ℤ}
    (hp_pos : 0 < p)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2)
    (heq : x ^ 4 + y ^ 4 = p ^ 3 * m ^ 2)
    (hperm : (x'.natAbs = x ∧ y'.natAbs = y) ∨ (x'.natAbs = y ∧ y'.natAbs = x))
    (hxy_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ x' - r * y')
    (hu_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ u0 - r * u1)
    (hv_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ v0 - r * v1)
    (hdet : u0 * v1 - u1 * v0 = ((p ^ 3 : ℕ) : ℤ))
    (ha_bnd : 8192 * (v0.natAbs + v1.natAbs) < (amax + 1) * p ^ 3)
    (hb_bnd : 8192 * (u0.natAbs + u1.natAbs) < (bmax + 1) * p ^ 3)
    (hbox : checkBoxB (p ^ 3) u0 u1 v0 v1 amax (bmax + 1) = true) : False := by
  have hp3_pos : 0 < p ^ 3 := pow_pos hp_pos 3
  have hp3_ne : ((p ^ 3 : ℕ) : ℤ) ≠ 0 := by positivity
  have ha_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ x' * v1 - y' * v0 := by
    have hid : x' * v1 - y' * v0 = (x' - r * y') * v1 - y' * (v0 - r * v1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hxy_dvd _) (dvd_mul_of_dvd_right hv_dvd _)
  have hb_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ u0 * y' - u1 * x' := by
    have hid : u0 * y' - u1 * x' = (u0 - r * u1) * y' - u1 * (x' - r * y') := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hu_dvd _) (dvd_mul_of_dvd_right hxy_dvd _)
  obtain ⟨a, ha⟩ := ha_dvd
  obtain ⟨b, hb⟩ := hb_dvd
  have hx'eq : x' = a * u0 + b * v0 := by
    apply mul_left_cancel₀ hp3_ne
    calc
      ((p ^ 3 : ℕ) : ℤ) * x' = (u0 * v1 - u1 * v0) * x' := by rw [hdet]
      _ = (x' * v1 - y' * v0) * u0 + (u0 * y' - u1 * x') * v0 := by ring
      _ = (((p ^ 3 : ℕ) : ℤ) * a) * u0 + (((p ^ 3 : ℕ) : ℤ) * b) * v0 := by rw [ha, hb]
      _ = ((p ^ 3 : ℕ) : ℤ) * (a * u0 + b * v0) := by ring
  have hy'eq : y' = a * u1 + b * v1 := by
    apply mul_left_cancel₀ hp3_ne
    calc
      ((p ^ 3 : ℕ) : ℤ) * y' = (u0 * v1 - u1 * v0) * y' := by rw [hdet]
      _ = (x' * v1 - y' * v0) * u1 + (u0 * y' - u1 * x') * v1 := by ring
      _ = (((p ^ 3 : ℕ) : ℤ) * a) * u1 + (((p ^ 3 : ℕ) : ℤ) * b) * v1 := by rw [ha, hb]
      _ = ((p ^ 3 : ℕ) : ℤ) * (a * u1 + b * v1) := by ring
  have hx'le : x'.natAbs ≤ 8192 := by rcases hperm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hy'le : y'.natAbs ≤ 8192 := by rcases hperm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have ha_abs : a.natAbs ≤ amax := by
    have h1 : (p ^ 3) * a.natAbs = (x' * v1 - y' * v0).natAbs := by
      have := congrArg Int.natAbs ha
      simpa [Int.natAbs_mul] using this.symm
    have h2 : (x' * v1 - y' * v0).natAbs ≤ 8192 * (v0.natAbs + v1.natAbs) := by
      have htri : |x' * v1 - y' * v0| ≤ |x' * v1| + |y' * v0| := abs_sub _ _
      have hc : ((x' * v1 - y' * v0).natAbs : ℤ) ≤
          ((x'.natAbs * v1.natAbs + y'.natAbs * v0.natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; simpa [abs_mul, Int.natCast_natAbs] using htri
      have hn : (x' * v1 - y' * v0).natAbs ≤ x'.natAbs * v1.natAbs + y'.natAbs * v0.natAbs := by
        exact_mod_cast hc
      have ha1 : x'.natAbs * v1.natAbs ≤ 8192 * v1.natAbs := Nat.mul_le_mul_right _ hx'le
      have hb1 : y'.natAbs * v0.natAbs ≤ 8192 * v0.natAbs := Nat.mul_le_mul_right _ hy'le
      linarith
    have h3 : p ^ 3 * a.natAbs < p ^ 3 * (amax + 1) := by linarith
    have h4 : a.natAbs < amax + 1 := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hb_abs : b.natAbs ≤ bmax := by
    have h1 : (p ^ 3) * b.natAbs = (u0 * y' - u1 * x').natAbs := by
      have := congrArg Int.natAbs hb
      simpa [Int.natAbs_mul] using this.symm
    have h2 : (u0 * y' - u1 * x').natAbs ≤ 8192 * (u0.natAbs + u1.natAbs) := by
      have htri : |u0 * y' - u1 * x'| ≤ |u0 * y'| + |u1 * x'| := abs_sub _ _
      have hc : ((u0 * y' - u1 * x').natAbs : ℤ) ≤
          ((u0.natAbs * y'.natAbs + u1.natAbs * x'.natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; simpa [abs_mul, Int.natCast_natAbs] using htri
      have hn : (u0 * y' - u1 * x').natAbs ≤ u0.natAbs * y'.natAbs + u1.natAbs * x'.natAbs := by
        exact_mod_cast hc
      have ha1 : u0.natAbs * y'.natAbs ≤ u0.natAbs * 8192 := Nat.mul_le_mul_left _ hy'le
      have hb1 : u1.natAbs * x'.natAbs ≤ u1.natAbs * 8192 := Nat.mul_le_mul_left _ hx'le
      linarith
    have h3 : p ^ 3 * b.natAbs < p ^ 3 * (bmax + 1) := by linarith
    have h4 : b.natAbs < bmax + 1 := Nat.lt_of_mul_lt_mul_left h3
    omega
  have run_ab : ∀ a' b' : ℤ, 0 ≤ b' → b'.natAbs ≤ bmax → a'.natAbs ≤ amax →
      (a' * u0 + b' * v0).natAbs = x'.natAbs → (a' * u1 + b' * v1).natAbs = y'.natAbs → False := by
    intro a' b' hb'0 hb'le ha'le hxa' hya'
    have hj : b'.toNat < bmax + 1 := by omega
    have hk_nn : 0 ≤ a' + (amax : ℤ) := by omega
    have hk : (a' + (amax : ℤ)).toNat < 2 * amax + 1 := by omega
    have hspec := checkBoxB_spec (bmax + 1) hbox b'.toNat (a' + (amax : ℤ)).toNat hj hk
    have ha'_eq : ((a' + (amax : ℤ)).toNat : ℤ) - (amax : ℤ) = a' := by
      rw [Int.toNat_of_nonneg hk_nn]; ring
    have hb'_eq : (b'.toNat : ℤ) = b' := Int.toNat_of_nonneg hb'0
    rw [ha'_eq, hb'_eq, hxa', hya'] at hspec
    have hbad_xy : badPointB (p ^ 3) x y = true := by
      rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hspec
      · have hcomm : badPointB (p ^ 3) x'.natAbs y'.natAbs = badPointB (p ^ 3) y'.natAbs x'.natAbs := by
          unfold badPointB; rw [min_comm, max_comm]
        rw [hcomm, h1, h2] at hspec; exact hspec
    exact badPointB_spec hp3_pos hbad_xy hx hxy hy64 hy8192 hpar heq
  by_cases hb0 : 0 ≤ b
  · exact run_ab a b hb0 hb_abs ha_abs (by rw [← hx'eq]) (by rw [← hy'eq])
  · refine run_ab (-a) (-b) (by omega) (by simpa using hb_abs) (by simpa using ha_abs) ?_ ?_
    · have : (-a) * u0 + (-b) * v0 = -(a * u0 + b * v0) := by ring
      rw [this, Int.natAbs_neg, ← hx'eq]
    · have : (-a) * u1 + (-b) * v1 = -(a * u1 + b * v1) := by ring
      rw [this, Int.natAbs_neg, ← hy'eq]

private def check17X (x y : ℕ) : Bool :=
  if 0 < x && x < y && x % 2 != y % 2 && x % 3 != 0 && x % 5 != 0 then
    notSquareB ((x ^ 4 + y ^ 4) / 4913)
  else true

private def check17Root (r y : ℕ) : Bool :=
  let x0 := (r * y) % 4913
  check17X x0 y && check17X (x0 + 4913) y

private def check17Y (r y : ℕ) : Bool :=
  if y % 3 == 0 || y % 5 == 0 || y % 17 == 0 then true
  else
    let r3 := (r * r % 4913) * r % 4913
    check17Root r y && check17Root (4913 - r) y &&
      check17Root r3 y && check17Root (4913 - r3) y

private def check17Tree (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => check17Y r lo
  | fuel + 1, lo, len =>
    let half := len / 2
    check17Tree r fuel lo half && check17Tree r fuel (lo + half) (len - half)

private lemma check17Tree_spec (r fuel lo len : ℕ)
    (h : check17Tree r fuel lo len = true) :
    ∀ y : ℕ, lo ≤ y → y < lo + len → check17Y r y = true := by
  induction fuel generalizing lo len with
  | zero => simp [check17Tree] at h
  | succ fuel ih =>
    cases len with
    | zero => intro y h1 h2; omega
    | succ len1 =>
      cases len1 with
      | zero =>
        intro y h1 h2
        have hy : y = lo := by omega
        subst hy
        simpa [check17Tree] using h
      | succ len2 =>
        unfold check17Tree at h
        simp only [Bool.and_eq_true] at h
        intro y h1 h2
        let half := (len2 + 2) / 2
        by_cases hlt : y < lo + half
        · exact ih lo half h.1 y h1 hlt
        · exact ih (lo + half) (len2 + 2 - half) h.2 y (by omega) (by omega)

private lemma prime17_elim {m x y r : ℕ}
    (hr : r < 4913)
    (hr4 : ((17 ^ 3 : ℕ) : ℤ) ∣ (r : ℤ) ^ 4 + 1)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = 17 ^ 3 * m ^ 2)
    (htree : check17Tree r 15 65 8128 = true) : False := by
  have hp17 : Nat.Prime 17 := by decide
  have hny17 : y % 17 ≠ 0 := by
    intro h0
    have hd : (17 : ℤ) ∣ (y : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    exact not_dvd_of_coprime_quartic hp17 hcop ⟨m ^ 2, heq⟩ hd
  have hmod3_fin : ∀ a b c : Fin 3,
      ((a.val ^ 4 % 3 + b.val ^ 4 % 3) % 3 = (2 * (c.val ^ 2 % 3)) % 3) →
      ¬ (a.val = 0 ∧ b.val = 0) → a.val ≠ 0 ∧ b.val ≠ 0 := by decide
  have hmod5_fin : ∀ a b c : Fin 5,
      ((a.val ^ 4 % 5 + b.val ^ 4 % 5) % 5 = (3 * (c.val ^ 2 % 5)) % 5) →
      ¬ (a.val = 0 ∧ b.val = 0) → a.val ≠ 0 ∧ b.val ≠ 0 := by decide
  have hmod3 : x % 3 ≠ 0 ∧ y % 3 ≠ 0 := by
    have hm3 : (x ^ 4 + y ^ 4) % 3 = (17 ^ 3 * m ^ 2) % 3 := congrArg (· % 3) heq
    have hsum : (x ^ 4 + y ^ 4) % 3 = ((x % 3) ^ 4 % 3 + (y % 3) ^ 4 % 3) % 3 := by
      rw [Nat.add_mod, Nat.pow_mod x 4 3, Nat.pow_mod y 4 3]
    have hrhs : (17 ^ 3 * m ^ 2) % 3 = (2 * ((m % 3) ^ 2 % 3)) % 3 := by
      rw [Nat.mul_mod, Nat.pow_mod m 2 3]; rfl
    rw [hsum, hrhs] at hm3
    have hnot_both : ¬ (x % 3 = 0 ∧ y % 3 = 0) := by
      rintro ⟨h1, h2⟩
      have h3 : 3 ∣ x.gcd y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
      rw [hcop.gcd_eq_one] at h3
      omega
    exact hmod3_fin ⟨x % 3, Nat.mod_lt x (by decide)⟩ ⟨y % 3, Nat.mod_lt y (by decide)⟩
      ⟨m % 3, Nat.mod_lt m (by decide)⟩ hm3 hnot_both
  have hmod5 : x % 5 ≠ 0 ∧ y % 5 ≠ 0 := by
    have hm5 : (x ^ 4 + y ^ 4) % 5 = (17 ^ 3 * m ^ 2) % 5 := congrArg (· % 5) heq
    have hsum : (x ^ 4 + y ^ 4) % 5 = ((x % 5) ^ 4 % 5 + (y % 5) ^ 4 % 5) % 5 := by
      rw [Nat.add_mod, Nat.pow_mod x 4 5, Nat.pow_mod y 4 5]
    have hrhs : (17 ^ 3 * m ^ 2) % 5 = (3 * ((m % 5) ^ 2 % 5)) % 5 := by
      rw [Nat.mul_mod, Nat.pow_mod m 2 5]; rfl
    rw [hsum, hrhs] at hm5
    have hnot_both : ¬ (x % 5 = 0 ∧ y % 5 = 0) := by
      rintro ⟨h1, h2⟩
      have h5 : 5 ∣ x.gcd y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
      rw [hcop.gcd_eq_one] at h5
      omega
    exact hmod5_fin ⟨x % 5, Nat.mod_lt x (by decide)⟩ ⟨y % 5, Nat.mod_lt y (by decide)⟩
      ⟨m % 5, Nat.mod_lt m (by decide)⟩ hm5 hnot_both
  have hy_ok := check17Tree_spec r 15 65 8128 htree y (by omega) (by omega)
  unfold check17Y at hy_ok
  have hcond : (y % 3 == 0 || y % 5 == 0 || y % 17 == 0) = false := by
    simp [hmod3.2, hmod5.2, hny17]
  rw [hcond] at hy_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hy_ok
  simp only [Bool.and_eq_true] at hy_ok
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hy_ok
  have check_root : ∀ s : ℕ, s < 4913 →
      ((4913 : ℕ) : ℤ) ∣ (x : ℤ) - (s : ℤ) * (y : ℤ) →
      check17Root s y = true → False := by
    intro s hs hdvd hc
    unfold check17Root at hc
    simp only [Bool.and_eq_true] at hc
    have hmod_eq : x % 4913 = (s * y) % 4913 := by
      have h1 : Int.ModEq 4913 ((s * y : ℕ) : ℤ) (x : ℤ) := by
        rw [Int.modEq_iff_dvd]
        simpa [Nat.cast_mul] using hdvd
      exact (Int.natCast_modEq_iff.mp h1).symm
    have hx_cases : x = (s * y) % 4913 ∨ x = (s * y) % 4913 + 4913 := by
      have hdiv := Nat.div_add_mod x 4913
      have hq_le : x / 4913 ≤ 1 := by omega
      interval_cases (x / 4913)
      · left; omega
      · right; omega
    have hchk : check17X x y = true := by
      rcases hx_cases with h | h
      · rw [h]; exact hc.1
      · rw [h]; exact hc.2
    unfold check17X at hchk
    have hif : (0 < x && x < y && x % 2 != y % 2 && x % 3 != 0 && x % 5 != 0) = true := by
      simp [hx, hxy, hpar, hmod3.1, hmod5.1]
    rw [hif] at hchk
    simp only [↓reduceIte] at hchk
    have hq : (x ^ 4 + y ^ 4) / 4913 = m ^ 2 := by
      rw [heq]
      change (4913 * m ^ 2) / 4913 = m ^ 2
      exact Nat.mul_div_right _ (by decide)
    exact notSquareB_spec hchk hq
  have hxy_dvd : ((17 ^ 3 : ℕ) : ℤ) ∣ (x : ℤ) ^ 4 + (y : ℤ) ^ 4 := by
    exact_mod_cast (⟨m ^ 2, heq⟩ : 17 ^ 3 ∣ x ^ 4 + y ^ 4)
  have h4 := dvd_pow3_of_quartic hp17 (by decide) hr4 hxy_dvd
    (not_dvd_of_coprime_quartic hp17 hcop ⟨m ^ 2, heq⟩)
  let r3 : ℕ := (r * r % 4913) * r % 4913
  have hr3_lt : r3 < 4913 := Nat.mod_lt _ (by decide)
  have hr3_mod : ((4913 : ℕ) : ℤ) ∣ (r3 : ℤ) - (r : ℤ) ^ 3 := by
    have hnat : r3 ≡ r ^ 3 [MOD 4913] := by
      dsimp [r3]
      rw [Nat.ModEq, Nat.mod_mod, pow_succ, pow_two]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hZ := Int.natCast_modEq_iff.mpr hnat
    exact Int.ModEq.dvd hZ.symm
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    norm_num at hr4
  have hr3_pos : 0 < r3 := by
    by_contra h0
    have h30 : r3 = 0 := by omega
    rw [h30] at hr3_mod
    have hr3_dvd : ((17 ^ 3 : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 := by
      have hneg : ((4913 : ℕ) : ℤ) ∣ -((r : ℤ) ^ 3) := by simpa using hr3_mod
      have hpos : ((4913 : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 := dvd_neg.mp hneg
      simpa using hpos
    have hp_dvd_r : (17 : ℤ) ∣ (r : ℤ) :=
      (Nat.prime_iff_prime_int.mp hp17).dvd_of_dvd_pow
        (dvd_trans (by exact_mod_cast (⟨17 ^ 2, by ring⟩ : 17 ∣ 17 ^ 3)) hr3_dvd)
    have hp_dvd_1 : (17 : ℤ) ∣ 1 := by
      have h1 : (17 : ℤ) ∣ (r : ℤ) ^ 4 + 1 :=
        dvd_trans (by exact_mod_cast (⟨17 ^ 2, by ring⟩ : 17 ∣ 17 ^ 3)) hr4
      have : (1 : ℤ) = ((r : ℤ) ^ 4 + 1) - (r : ℤ) * (r : ℤ) ^ 3 := by ring
      rw [this]
      exact dvd_sub h1 (dvd_mul_of_dvd_left hp_dvd_r _)
    exact (Nat.prime_iff_prime_int.mp hp17).not_isUnit (isUnit_of_dvd_one hp_dvd_1)
  rcases h4 with h | h | h | h
  · exact check_root r hr h hc1
  · refine check_root (4913 - r) (by omega) ?_ hc2
    have hsub : ((4913 - r : ℕ) : ℤ) = (4913 : ℤ) - (r : ℤ) := by
      exact_mod_cast Nat.cast_sub hr.le
    rw [hsub]
    have hid : (x : ℤ) - ((4913 : ℤ) - (r : ℤ)) * (y : ℤ) =
        ((x : ℤ) + (r : ℤ) * (y : ℤ)) - (4913 : ℤ) * (y : ℤ) := by ring
    rw [hid]
    exact dvd_sub h (dvd_mul_right _ _)
  · refine check_root r3 hr3_lt ?_ hc3
    have hid : (x : ℤ) - (r3 : ℤ) * (y : ℤ) =
        ((x : ℤ) - (r : ℤ) ^ 3 * (y : ℤ)) - ((r3 : ℤ) - (r : ℤ) ^ 3) * (y : ℤ) := by ring
    rw [hid]
    exact dvd_sub h (dvd_mul_of_dvd_left hr3_mod _)
  · refine check_root (4913 - r3) (by omega) ?_ hc4
    have hsub : ((4913 - r3 : ℕ) : ℤ) = (4913 : ℤ) - (r3 : ℤ) := by
      exact_mod_cast Nat.cast_sub hr3_lt.le
    rw [hsub]
    have hid : (x : ℤ) - ((4913 : ℤ) - (r3 : ℤ)) * (y : ℤ) =
        ((x : ℤ) + (r : ℤ) ^ 3 * (y : ℤ)) + ((r3 : ℤ) - (r : ℤ) ^ 3) * (y : ℤ) -
          (4913 : ℤ) * (y : ℤ) := by ring
    rw [hid]
    exact dvd_sub (dvd_add h (dvd_mul_of_dvd_left hr3_mod _)) (dvd_mul_right _ _)

private inductive Cert where
  | badSq (p : ℕ)
  | badPr (p : ℕ)
  | pr17 (r : ℕ)
  | prLarge (r : ℕ) (u0 u1 : ℤ)
  | prMed (r : ℕ) (u0 u1 v0 v1 : ℤ) (amax bmax : ℕ)
  | semi (p1 p2 r1 r2 : ℕ) (a0 a1 b0 b1 c0 c1 d0 d1 : ℤ)

private def checkSemiVec (p1 p2 : ℕ) (r1 s2 : ℤ) (u0 u1 : ℤ) : Bool :=
  let d := p1 * p2
  let d3 := d ^ 3
  let g := Nat.gcd u0.natAbs u1.natAbs
  decide ((u0 - r1 * u1) % ((p1 ^ 3 : ℕ) : ℤ) == 0) &&
  decide ((u0 - s2 * u1) % ((p2 ^ 3 : ℕ) : ℤ) == 0) &&
  decide (0 < u0.natAbs + u1.natAbs) &&
  decide (8192 * (u0.natAbs + u1.natAbs) < d3) &&
  badPointB d3 (u0.natAbs / g) (u1.natAbs / g)

private def checkCert (d : ℕ) : Cert → Bool
  | .badSq p => decide (2 ≤ p) && decide (d % (p * p) == 0)
  | .badPr p => isPrimeB p && decide (d % p == 0) && decide (p % 8 != 1)
  | .pr17 r =>
      decide (d == 17) && decide (r < 4913) &&
      decide ((r ^ 4 + 1) % 4913 == 0) &&
      check17Tree r 15 65 8128
  | .prLarge r u0 u1 =>
      let d3 := d ^ 3
      let g := Nat.gcd u0.natAbs u1.natAbs
      isPrimeB d &&
      decide ((r ^ 4 + 1) % d3 == 0) &&
      decide ((u0 - (r : ℤ) * u1) % (d3 : ℤ) == 0) &&
      decide (0 < u0.natAbs + u1.natAbs) &&
      decide (8192 * (u0.natAbs + u1.natAbs) < d3) &&
      badPointB d3 (u0.natAbs / g) (u1.natAbs / g)
  | .prMed r u0 u1 v0 v1 amax bmax =>
      let d3 := d ^ 3
      isPrimeB d &&
      decide ((r ^ 4 + 1) % d3 == 0) &&
      decide ((u0 - (r : ℤ) * u1) % (d3 : ℤ) == 0) &&
      decide ((v0 - (r : ℤ) * v1) % (d3 : ℤ) == 0) &&
      decide (u0 * v1 - u1 * v0 == (d3 : ℤ)) &&
      decide (8192 * (v0.natAbs + v1.natAbs) < (amax + 1) * d3) &&
      decide (8192 * (u0.natAbs + u1.natAbs) < (bmax + 1) * d3) &&
      checkBoxB d3 u0 u1 v0 v1 amax (bmax + 1)
  | .semi p1 p2 r1 r2 a0 a1 b0 b1 c0 c1 d0 d1 =>
      let p1_3 := p1 ^ 3
      let p2_3 := p2 ^ 3
      let r2_3 := (r2 * r2 % p2_3) * r2 % p2_3
      decide (p1 < p2) && decide (p1 * p2 == d) &&
      isPrimeB p1 && isPrimeB p2 &&
      decide (p1 % 8 == 1) && decide (p2 % 8 == 1) &&
      decide ((r1 ^ 4 + 1) % p1_3 == 0) &&
      decide ((r2 ^ 4 + 1) % p2_3 == 0) &&
      checkSemiVec p1 p2 (r1 : ℤ) (r2 : ℤ) a0 a1 &&
      checkSemiVec p1 p2 (r1 : ℤ) (-(r2 : ℤ)) b0 b1 &&
      checkSemiVec p1 p2 (r1 : ℤ) (r2_3 : ℤ) c0 c1 &&
      checkSemiVec p1 p2 (r1 : ℤ) (-(r2_3 : ℤ)) d0 d1

private lemma checkSemiVec_elim {p1 p2 m x y : ℕ} {r1 s2 x' y' u0 u1 : ℤ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = (p1 * p2) ^ 3 * m ^ 2)
    (hperm : (x'.natAbs = x ∧ y'.natAbs = y) ∨ (x'.natAbs = y ∧ y'.natAbs = x))
    (h1 : ((p1 ^ 3 : ℕ) : ℤ) ∣ x' - r1 * y')
    (h2 : ((p2 ^ 3 : ℕ) : ℤ) ∣ x' - s2 * y')
    (hchk : checkSemiVec p1 p2 r1 s2 u0 u1 = true) : False := by
  unfold checkSemiVec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hu1, hu2⟩, hucop⟩, hsmall⟩, hbad⟩ := hchk
  have hdvd_u1 : ((p1 ^ 3 : ℕ) : ℤ) ∣ u0 - r1 * u1 := Int.dvd_of_emod_eq_zero hu1
  have hdvd_u2 : ((p2 ^ 3 : ℕ) : ℤ) ∣ u0 - s2 * u1 := Int.dvd_of_emod_eq_zero hu2
  have hc1 : ((p1 ^ 3 : ℕ) : ℤ) ∣ x' * u1 - y' * u0 := by
    have hid : x' * u1 - y' * u0 = (x' - r1 * y') * u1 - y' * (u0 - r1 * u1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right hdvd_u1 _)
  have hc2 : ((p2 ^ 3 : ℕ) : ℤ) ∣ x' * u1 - y' * u0 := by
    have hid : x' * u1 - y' * u0 = (x' - s2 * y') * u1 - y' * (u0 - s2 * u1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right hdvd_u2 _)
  have hcop_p : (p1 ^ 3).Coprime (p2 ^ 3) :=
    ((Nat.coprime_primes hp1 hp2).mpr h12.ne).pow 3 3
  have hcop_Z : IsCoprime ((p1 ^ 3 : ℕ) : ℤ) ((p2 ^ 3 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_p
  have hc12 : (((p1 * p2) ^ 3 : ℕ) : ℤ) ∣ x' * u1 - y' * u0 := by
    have hmul : (((p1 * p2) ^ 3 : ℕ) : ℤ) = ((p1 ^ 3 : ℕ) : ℤ) * ((p2 ^ 3 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul]
    exact hcop_Z.mul_dvd hc1 hc2
  exact single_vec_elim (Nat.mul_pos hp1.pos hp2.pos) hx hxy hy64 hy8192 hpar hcop
    heq hperm hc12 hucop hsmall hbad

private lemma checkCert_elim {d m x y : ℕ} (c : Cert)
    (hchk : checkCert d c = true)
    (hd17 : 17 ≤ d) (hsf : Squarefree d) (hd16 : d % 16 = 1)
    (hpd : ∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1)
    (hx : 0 < x) (hxy : x < y) (hy64 : 64 < y) (hy8192 : y ≤ 8192)
    (hpar : x % 2 ≠ y % 2) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = d ^ 3 * m ^ 2) : False := by
  cases c with
  | badSq p =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨hp2, hmod⟩ := hchk
    have hdvd : p * p ∣ d := Nat.dvd_of_mod_eq_zero hmod
    have hunit := hsf p hdvd
    rw [Nat.isUnit_iff] at hunit
    omega
  | badPr p =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨hprB, hmod⟩, hne8⟩ := hchk
    have hp : p.Prime := isPrimeB_spec hprB
    have hdvd : p ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
    exact hne8 (hpd p hp hdvd)
  | pr17 r =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hd_eq, hr_lt⟩, hr4⟩, htree⟩ := hchk
    subst hd_eq
    have hr4Z : ((17 ^ 3 : ℕ) : ℤ) ∣ (r : ℤ) ^ 4 + 1 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hr4
    exact prime17_elim hr_lt hr4Z hx hxy hy64 hy8192 hpar hcop heq htree
  | prLarge r u0 u1 =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hprB, hr4⟩, hu_mod⟩, hu_cop⟩, hsmall⟩, hbad⟩ := hchk
    have hd_prime : d.Prime := isPrimeB_spec hprB
    have hr4Z : ((d ^ 3 : ℕ) : ℤ) ∣ (r : ℤ) ^ 4 + 1 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hr4
    have hxyZ : ((d ^ 3 : ℕ) : ℤ) ∣ (x : ℤ) ^ 4 + (y : ℤ) ^ 4 := by
      exact_mod_cast (⟨m ^ 2, heq⟩ : d ^ 3 ∣ x ^ 4 + y ^ 4)
    have hny := not_dvd_of_coprime_quartic hd_prime hcop ⟨m ^ 2, heq⟩
    have h4 := dvd_pow3_of_quartic hd_prime (by omega) hr4Z hxyZ hny
    obtain ⟨x', y', hxy', hperm⟩ := symmetrize_root hr4Z h4
    have hu_dvd : ((d ^ 3 : ℕ) : ℤ) ∣ u0 - (r : ℤ) * u1 := Int.dvd_of_emod_eq_zero hu_mod
    have hcross_dvd : ((d ^ 3 : ℕ) : ℤ) ∣ x' * u1 - y' * u0 := by
      have hid : x' * u1 - y' * u0 = (x' - (r : ℤ) * y') * u1 - y' * (u0 - (r : ℤ) * u1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left hxy' _) (dvd_mul_of_dvd_right hu_dvd _)
    exact single_vec_elim hd_prime.pos hx hxy hy64 hy8192 hpar hcop heq hperm
      hcross_dvd hu_cop hsmall hbad
  | prMed r u0 u1 v0 v1 amax bmax =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hprB, hr4⟩, hu_mod⟩, hv_mod⟩, hdet⟩, ha_bnd⟩, hb_bnd⟩, hbox⟩ := hchk
    have hd_prime : d.Prime := isPrimeB_spec hprB
    have hr4Z : ((d ^ 3 : ℕ) : ℤ) ∣ (r : ℤ) ^ 4 + 1 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hr4
    have hxyZ : ((d ^ 3 : ℕ) : ℤ) ∣ (x : ℤ) ^ 4 + (y : ℤ) ^ 4 := by
      exact_mod_cast (⟨m ^ 2, heq⟩ : d ^ 3 ∣ x ^ 4 + y ^ 4)
    have hny := not_dvd_of_coprime_quartic hd_prime hcop ⟨m ^ 2, heq⟩
    have h4 := dvd_pow3_of_quartic hd_prime (by omega) hr4Z hxyZ hny
    obtain ⟨x', y', hxy', hperm⟩ := symmetrize_root hr4Z h4
    exact med_box_elim hd_prime.pos hx hxy hy64 hy8192 hpar heq hperm hxy'
      (Int.dvd_of_emod_eq_zero hu_mod) (Int.dvd_of_emod_eq_zero hv_mod)
      hdet ha_bnd hb_bnd hbox
  | semi p1 p2 r1 r2 a0 a1 b0 b1 c0 c1 d0 d1 =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, hmul⟩, hp1B⟩, hp2B⟩, hp1_8⟩, hp2_8⟩, hr1⟩, hr2⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩ := hchk
    subst hmul
    have hp1 : p1.Prime := isPrimeB_spec hp1B
    have hp2 : p2.Prime := isPrimeB_spec hp2B
    have hr1Z : ((p1 ^ 3 : ℕ) : ℤ) ∣ (r1 : ℤ) ^ 4 + 1 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hr1
    have hr2Z : ((p2 ^ 3 : ℕ) : ℤ) ∣ (r2 : ℤ) ^ 4 + 1 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hr2
    have hxy_p1 : p1 ^ 3 ∣ x ^ 4 + y ^ 4 := by
      rw [heq, mul_pow]
      exact ⟨p2 ^ 3 * m ^ 2, by ring⟩
    have hxy_p2 : p2 ^ 3 ∣ x ^ 4 + y ^ 4 := by
      rw [heq, mul_pow]
      exact ⟨p1 ^ 3 * m ^ 2, by ring⟩
    have h4_1 := dvd_pow3_of_quartic hp1 hp1_8 hr1Z (by exact_mod_cast hxy_p1 : ((p1 ^ 3 : ℕ) : ℤ) ∣ (x : ℤ) ^ 4 + (y : ℤ) ^ 4)
      (not_dvd_of_coprime_quartic hp1 hcop hxy_p1)
    obtain ⟨x', y', hxy1', hperm⟩ := symmetrize_root hr1Z h4_1
    have hxy'_p2 : ((p2 ^ 3 : ℕ) : ℤ) ∣ x' ^ 4 + y' ^ 4 := by
      have hpow4 : ∀ z : ℤ, z ^ 4 = (z.natAbs : ℤ) ^ 4 := by
        intro z
        calc
          z ^ 4 = (z ^ 2) ^ 2 := by ring
          _ = ((z.natAbs : ℤ) ^ 2) ^ 2 := by rw [Int.natAbs_sq]
          _ = (z.natAbs : ℤ) ^ 4 := by ring
      rw [hpow4 x', hpow4 y']
      rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact_mod_cast hxy_p2
      · rw [h1, h2, add_comm]; exact_mod_cast hxy_p2
    have hny' : ¬ (p2 : ℤ) ∣ y' := by
      intro hd
      have hnat : p2 ∣ y'.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr hd
      have hcop' : x'.natAbs.Coprime y'.natAbs := by
        rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hcop
        · rw [h1, h2]; exact hcop.symm
      have hx'_dvd : p2 ∣ x'.natAbs ^ 4 + y'.natAbs ^ 4 := by
        rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact dvd_trans ⟨p2 ^ 2, by ring⟩ hxy_p2
        · rw [h1, h2, add_comm]; exact dvd_trans ⟨p2 ^ 2, by ring⟩ hxy_p2
      have hpx' : p2 ∣ x'.natAbs :=
        hp2.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hnat (by decide))).mp hx'_dvd)
      have hpg : p2 ∣ x'.natAbs.gcd y'.natAbs := Nat.dvd_gcd hpx' hnat
      rw [hcop'.gcd_eq_one] at hpg
      exact hp2.not_dvd_one hpg
    have h4_2 := dvd_pow3_of_quartic hp2 hp2_8 hr2Z hxy'_p2 hny'
    let r2_3 : ℕ := (r2 * r2 % p2 ^ 3) * r2 % p2 ^ 3
    have hr2_3_mod : ((p2 ^ 3 : ℕ) : ℤ) ∣ (r2_3 : ℤ) - (r2 : ℤ) ^ 3 := by
      have hnat : r2_3 ≡ r2 ^ 3 [MOD p2 ^ 3] := by
        dsimp [r2_3]
        rw [Nat.ModEq, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        ring
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hnat).symm
    rcases h4_2 with h | h | h | h
    · exact checkSemiVec_elim hp1 hp2 h12 hx hxy hy64 hy8192 hpar hcop heq hperm hxy1' h hv1
    · exact checkSemiVec_elim hp1 hp2 h12 hx hxy hy64 hy8192 hpar hcop heq hperm hxy1'
        (by simpa [sub_neg_eq_add] using h) hv2
    · refine checkSemiVec_elim hp1 hp2 h12 hx hxy hy64 hy8192 hpar hcop heq hperm hxy1' ?_ hv3
      have hid : x' - (r2_3 : ℤ) * y' =
          (x' - (r2 : ℤ) ^ 3 * y') - ((r2_3 : ℤ) - (r2 : ℤ) ^ 3) * y' := by ring
      rw [hid]
      exact dvd_sub h (dvd_mul_of_dvd_left hr2_3_mod _)
    · refine checkSemiVec_elim hp1 hp2 h12 hx hxy hy64 hy8192 hpar hcop heq hperm hxy1' ?_ hv4
      have hid : x' - (-(r2_3 : ℤ)) * y' =
          (x' + (r2 : ℤ) ^ 3 * y') + ((r2_3 : ℤ) - (r2 : ℤ) ^ 3) * y' := by ring
      rw [hid]
      exact dvd_add h (dvd_mul_of_dvd_left hr2_3_mod _)

private def checkChunk : ℕ → List Cert → Bool
  | _, [] => true
  | d, c :: cs => checkCert d c && checkChunk (d + 16) cs

private lemma checkChunk_spec (d0 : ℕ) (cs : List Cert) (h : checkChunk d0 cs = true) :
    ∀ k : ℕ, (hk : k < cs.length) → checkCert (d0 + 16 * k) (cs.get ⟨k, hk⟩) = true := by
  induction cs generalizing d0 with
  | nil => intro k hk; simp at hk
  | cons c cs ih =>
    unfold checkChunk at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have hk' : k < cs.length := by simpa using hk
      have hrec := ih (d0 + 16) h.2 k hk'
      have hd : d0 + 16 + 16 * k = d0 + 16 * (k + 1) := by omega
      rw [hd] at hrec
      simpa using hrec

private def chunk0 : List Cert := [
  .pr17 1022,
  .badPr 3,
  .badSq 7,
  .badPr 5,
  .badSq 3,
  .prMed 520729 (-238) (-163) 1781 (-2615) 39 3,
  .prMed 823562 513 650 (-1534) 869 13 6,
  .badPr 3,
  .badPr 5,
  .badPr 7,
  .badPr 3,
  .prMed 2156591 (-1261) 10 (-514) (-5697) 7 1,
  .badPr 11,
  .badSq 3,
  .prMed 3493062 (-1667) (-2769) 3721 (-2216) 3 2,
  .prMed 6407014 3052 1277 (-597) 5312 2 2,
  .badPr 3,
  .badSq 17,
  .badPr 5,
  .badPr 3,
  .prLarge 35979553 1037 484,
  .prLarge 31706530 1441 (-1225),
  .badSq 3,
  .badPr 5,
  .prLarge 37850836 (-2106) (-5741),
  .badPr 3,
  .prLarge 43963002 (-658) 5237,
  .prLarge 85094572 1481 9245,
  .badPr 3,
  .badPr 13,
  .badPr 7,
  .badSq 3,
  .badSq 23,
  .badPr 5,
  .badPr 3,
  .prLarge 98052070 11442 (-1967),
  .prLarge 106115630 1493 (-7151),
  .badPr 3,
  .badSq 5,
  .prLarge 128356660 (-6154) 8975,
  .badSq 3,
  .prLarge 161544292 2960 8627,
  .badPr 13,
  .badPr 3,
  .badPr 7,
  .badPr 11,
  .badPr 3,
  .prLarge 16138274 (-2686) 20965,
  .badPr 5,
  .badSq 3,
  .badPr 19,
  .badSq 7,
  .badPr 3,
  .badPr 5,
  .prLarge 480842048 9428 2975,
  .badPr 3,
  .badPr 11,
  .prLarge 277077055 (-16215) 15047,
  .badSq 3,
  .badSq 31,
  .prLarge 54821651 (-6858) (-30739),
  .badPr 3,
  .prLarge 365839376 29839 497,
  .badSq 5,
  .badPr 3,
  .badPr 7,
  .badPr 29,
  .badSq 3,
  .badPr 5,
  .badPr 19,
  .badPr 3,
  .prLarge 1029972669 (-24752) (-24789),
  .badPr 7,
  .badPr 3,
  .prLarge 222855165 (-25193) (-6001),
  .prLarge 1788448674 23893 33901,
  .badSq 3,
  .prLarge 946408855 (-31503) 21683,
  .badPr 5,
  .badPr 3,
  .prLarge 1228855626 7766 2159,
  .badPr 13,
  .badPr 3,
  .badPr 5,
  .prLarge 455951446 (-23315) (-31997),
  .badSq 3,
  .badPr 7,
  .prLarge 1502178651 (-52126) 959,
  .badPr 3,
  .badPr 11,
  .badPr 31,
  .badPr 3,
  .prLarge 3118570549 (-42849) 12629,
  .badPr 5,
  .badSq 3,
  .badPr 29,
  .prLarge 397242353 48784 33595,
  .badPr 3,
  .badPr 5,
  .prLarge 1158319007 (-52503) (-15854),
  .badPr 3,
  .badPr 23,
  .semi 17 97 1022 520729 41693 (-44306) (-17005) 142 5265 31507 (-808) (-6779),
  .badSq 3,
  .badSq 41,
  .prLarge 4611300817 (-23697) 62086,
  .badPr 3,
  .badPr 7,
  .badPr 5,
  .badPr 3,
  .prLarge 4614323569 28963 (-49603),
  .badPr 11,
  .badSq 3,
  .badSq 5,
  .badPr 7,
  .badPr 3,
  .prLarge 981298633 9514 14711,
  .prLarge 629324213 (-20113) 53811,
  .badPr 3,
  .semi 17 113 1022 823562 (-7675) 1526 20027 (-36626) (-32372) (-58805) (-1307) 5628,
  .badPr 13,
  .badSq 3,
  .badPr 11,
  .badPr 5,
  .badPr 3,
  .prLarge 2093160341 59090 (-13717),
  .badPr 19,
  .badPr 3,
  .badPr 5,
  .prLarge 3478107271 5153 (-83294),
  .badSq 3,
  .prLarge 4102028840 (-3097) 35604,
  .prLarge 1588191800 13103 86724,
  .badPr 3,
  .prLarge 9710624554 (-77288) 67715,
  .badPr 7,
  .badPr 3,
  .badSq 47,
  .badSq 5,
  .badSq 3,
  .badPr 37,
  .prLarge 4116014782 91066 (-65291),
  .badPr 3,
  .badPr 5,
  .badPr 11,
  .badPr 3,
  .badPr 13,
  .badPr 23,
  .badSq 3,
  .badSq 7,
  .prLarge 3126636379 (-23914) 49861,
  .badPr 3,
  .badPr 31,
  .badPr 5,
  .badPr 3,
  .badPr 11,
  .badPr 7,
  .badSq 3,
  .badPr 5,
  .badPr 13,
  .badPr 3,
  .prLarge 10593375407 (-67241) (-110001),
  .prLarge 6974934788 (-100321) 77120
]

private def chunk1 : List Cert := [
  .badPr 3,
  .badPr 19,
  .prLarge 3908394239 44948 (-41461),
  .badSq 3,
  .prLarge 5111284121 110038 41673,
  .badPr 5,
  .badPr 3,
  .badPr 7,
  .prLarge 14878787002 21032 (-25127),
  .badPr 3,
  .badPr 5,
  .prLarge 6457882539 (-88193) (-27458),
  .badSq 3,
  .prLarge 17013258988 (-97109) 82086,
  .badPr 7,
  .badPr 3,
  .badPr 43,
  .prLarge 19023895340 22016 108005,
  .badPr 3,
  .badPr 29,
  .badPr 5,
  .badSq 3,
  .badPr 13,
  .semi 41 73 46292 91625 61121 (-102271) 36973 132017 117859 (-107972) (-10619) (-34358),
  .badPr 3,
  .badSq 5,
  .prLarge 5666255952 65015 (-81509),
  .badPr 3,
  .badPr 7,
  .prLarge 26320396238 10845 86362,
  .badSq 3,
  .prLarge 23390475230 (-65809) 76031,
  .prLarge 16640208188 (-11181) 126035,
  .badPr 3,
  .prLarge 21054085080 (-116945) 65217,
  .badPr 5,
  .badPr 3,
  .prLarge 11698901012 (-64487) (-57830),
  .badPr 53,
  .badSq 3,
  .badPr 5,
  .semi 17 193 1022 2156591 147489 (-29675) (-21437) (-170) (-177107) (-47116) 5467 29517,
  .badPr 3,
  .prLarge 28019515735 48742 9797,
  .prLarge 36741064483 (-100279) 99943,
  .badPr 3,
  .prLarge 31008828022 (-55787) 110958,
  .badPr 11,
  .badSq 3,
  .badPr 7,
  .badSq 5,
  .badPr 3,
  .prLarge 40736366502 (-6609) 60142,
  .badPr 23,
  .badPr 3,
  .badPr 5,
  .badPr 7,
  .badSq 3,
  .badPr 11,
  .badPr 43,
  .badPr 3,
  .badPr 13,
  .prLarge 36229612453 150772 (-90523),
  .badPr 3,
  .semi 41 89 46292 664219 56971 (-82020) (-60591) 142532 (-33959) 24897 84959 23509,
  .badPr 5,
  .badSq 3,
  .prLarge 42113233656 (-16234) (-1687),
  .badPr 47,
  .badPr 3,
  .badPr 5,
  .prLarge 19244729088 (-124262) 172691,
  .badPr 3,
  .prLarge 42995343179 167455 68134,
  .badPr 13,
  .badSq 3,
  .badPr 23,
  .badPr 7,
  .badPr 3,
  .prLarge 49233931515 197455 (-110579),
  .badPr 5,
  .badPr 3,
  .badPr 31,
  .badPr 59,
  .badSq 3,
  .badPr 5,
  .prLarge 17476700153 54525 247412,
  .badPr 3,
  .badPr 37,
  .prLarge 8268301605 (-35911) 20946,
  .badPr 3,
  .badPr 7,
  .semi 17 241 1022 3493062 158336 (-98057) 238471 (-68640) (-20477) 98264 (-13268) (-154585),
  .badSq 3,
  .prLarge 8173847628 (-102086) (-61163),
  .badPr 5,
  .badPr 3,
  .prLarge 15423941471 (-31688) (-20237),
  .badPr 7,
  .badPr 3,
  .badSq 5,
  .prLarge 68532698674 (-45817) (-135773),
  .badSq 3,
  .prLarge 22024777163 (-221291) (-38257),
  .prLarge 65687656513 (-36785) (-213193),
  .badPr 3,
  .badPr 29,
  .prLarge 4754155122 148314 61361,
  .badPr 3,
  .semi 17 257 1022 6407014 (-135019) (-106550) (-22960) 165337 (-3521) (-137803) 55213 (-54138),
  .badPr 5,
  .badSq 3,
  .badPr 7,
  .badPr 11,
  .badPr 3,
  .badPr 5,
  .prLarge 15624835743 (-29869) 11517,
  .badPr 3,
  .prLarge 50163944876 (-73747) (-298159),
  .badPr 7,
  .badSq 3,
  .prLarge 87020304319 (-79037) 142752,
  .badPr 23,
  .badPr 3,
  .badPr 11,
  .badSq 5,
  .badPr 3,
  .prLarge 84520624337 214961 (-202204),
  .prLarge 33924073774 (-3656) 135559,
  .badSq 3,
  .badPr 5,
  .prLarge 16109545607 (-93025) (-73304),
  .badPr 3,
  .badSq 7,
  .badPr 19,
  .badPr 3,
  .prLarge 100134535300 (-230705) 190529,
  .prLarge 37165569288 93389 (-28910),
  .badSq 3,
  .badPr 13,
  .badPr 5,
  .badPr 3,
  .badPr 59,
  .badSq 17,
  .badPr 3,
  .badPr 5,
  .badSq 11,
  .badSq 3,
  .prLarge 98308825622 25881 (-279007),
  .prLarge 121341237805 (-287264) (-56011),
  .badPr 3,
  .badSq 71,
  .badPr 13,
  .badPr 3,
  .badPr 7,
  .badPr 5,
  .badSq 3,
  .badPr 11,
  .prLarge 8445092882 230038 (-269217),
  .badPr 3,
  .badPr 5,
  .badPr 7,
  .badPr 3
]

private def chunk2 : List Cert := [
  .prLarge 22546972525 (-68153) (-146855),
  .badPr 29,
  .badSq 3,
  .prLarge 137155328729 328163 152470,
  .prLarge 120961788876 (-241677) 198572,
  .badPr 3,
  .badSq 73,
  .badPr 5,
  .badPr 3,
  .badPr 19,
  .prLarge 146304502245 277797 (-3673),
  .badSq 3,
  .badSq 5,
  .prLarge 43087290778 352109 (-162333),
  .badPr 3,
  .badPr 13,
  .badPr 11,
  .badPr 3,
  .prLarge 4077669121 (-339299) (-246881),
  .badSq 7,
  .badSq 3,
  .prLarge 14799657493 161631 (-7609),
  .badPr 5,
  .badPr 3,
  .semi 41 137 46292 578698 312227 (-240051) (-171899) (-108946) (-57404) 270585 348362 (-253877),
  .badPr 43,
  .badPr 3,
  .badPr 5,
  .badPr 13,
  .badSq 3,
  .badPr 29,
  .semi 17 337 1022 35979553 242923 (-218785) 57405 (-285143) (-163325) 270858 (-387484) (-197601),
  .badPr 3,
  .badPr 7,
  .badPr 53,
  .badPr 3,
  .badPr 37,
  .badSq 5,
  .badSq 3,
  .prLarge 21919236902 (-320493) 71104,
  .badPr 7,
  .badPr 3,
  .badPr 5,
  .badPr 31,
  .badPr 3,
  .prLarge 144726164019 134622 427931,
  .badPr 47,
  .badSq 3,
  .semi 17 353 1022 31706530 250959 397165 141004 (-276961) (-110798) 192835 101786 347067,
  .badPr 11,
  .badPr 3,
  .badPr 23,
  .badPr 5,
  .badPr 3,
  .badPr 7,
  .prLarge 141768209091 (-381882) (-217747),
  .badSq 3,
  .badPr 5,
  .badPr 61,
  .badPr 3,
  .badPr 11,
  .badPr 7,
  .badPr 3,
  .badSq 79,
  .prLarge 208002015055 (-62985) 266311,
  .badSq 3,
  .badPr 19,
  .badPr 5,
  .badPr 3,
  .prLarge 247090061040 (-354593) (-100435),
  .prLarge 205175796032 215440 388131,
  .badPr 3,
  .badPr 5,
  .badPr 37,
  .badSq 3,
  .badPr 7,
  .prLarge 19506189323 101755 (-54354),
  .badPr 3,
  .prLarge 528629273 (-43574) (-268295),
  .semi 73 89 91625 664219 (-92939) (-2264) (-333217) 319918 (-455276) 172173 (-438359) (-80241),
  .badPr 3,
  .prLarge 121017954145 166091 (-452311),
  .badPr 5,
  .badSq 3,
  .prLarge 218214534841 (-21838) (-58809),
  .badPr 19,
  .badPr 3,
  .badSq 5,
  .badPr 29,
  .badPr 3,
  .prLarge 148943470805 228147 198520,
  .prLarge 221125559245 (-379478) (-408261),
  .badSq 3,
  .badPr 11,
  .prLarge 244562822366 57110 468537,
  .badPr 3,
  .badPr 7,
  .badPr 5,
  .badPr 3,
  .semi 17 401 1022 37850836 (-534327) 104924 (-241355) (-229979) 55209 (-42716) (-107447) (-466220),
  .prLarge 238711989706 207562 (-434113),
  .badSq 3,
  .badPr 5,
  .badPr 7,
  .badPr 3,
  .badPr 31,
  .badSq 13,
  .badPr 3,
  .prLarge 313903511128 (-545569) 224896,
  .prLarge 114654961844 (-237880) (-85323),
  .badSq 3,
  .badPr 43,
  .badSq 5,
  .badPr 3,
  .prLarge 242375495734 (-102511) 578710,
  .badPr 11,
  .badPr 3,
  .badPr 5,
  .prLarge 210768397891 (-370790) 92191,
  .badSq 3,
  .badPr 23,
  .badPr 67,
  .badPr 3,
  .badPr 19,
  .badPr 7,
  .badPr 3,
  .badPr 11,
  .badPr 5,
  .badSq 3,
  .prLarge 232512952715 (-244555) (-494468),
  .badPr 71,
  .badPr 3,
  .badPr 5,
  .semi 17 433 1022 43963002 (-575585) (-230681) 140639 502451 79783 (-36481) (-219629) (-158426),
  .badPr 3,
  .prLarge 275967235239 (-72983) 182649,
  .badPr 31,
  .badSq 3,
  .badPr 7,
  .prLarge 108488060399 (-329146) 508353,
  .badPr 3,
  .prLarge 248368754048 214442 (-512007),
  .badPr 5,
  .badPr 3,
  .prLarge 136877868464 52030 (-635747),
  .badPr 7,
  .badSq 3,
  .badPr 5,
  .badPr 11,
  .badPr 3,
  .semi 17 449 1022 85094572 (-61651) (-79250) 341209 (-479722) 272861 (-53502) 178325 224389,
  .prLarge 119009476510 25731 (-124277),
  .badPr 3,
  .prLarge 330757180067 186792 (-165035),
  .badPr 43,
  .badSq 3,
  .badPr 59,
  .badPr 5,
  .badPr 3,
  .badPr 7,
  .prLarge 419302055095 (-88243) 88169,
  .badPr 3,
  .badSq 5
]

private def chunk3 : List Cert := [
  .prLarge 468395450497 (-695747) 113794,
  .badSq 3,
  .prLarge 334487210030 (-136942) (-670453),
  .badSq 7,
  .badPr 3,
  .badSq 89,
  .prLarge 21276354121 (-564386) (-53369),
  .badPr 3,
  .badPr 13,
  .badPr 5,
  .badSq 3,
  .prLarge 317439160118 (-209709) (-196394),
  .badPr 29,
  .badPr 3,
  .badPr 5,
  .prLarge 409685602385 (-696019) (-132790),
  .badPr 3,
  .badPr 7,
  .badPr 11,
  .badSq 3,
  .prLarge 53871177875 469709 (-142909),
  .badPr 13,
  .badPr 3,
  .prLarge 253754400809 (-211321) 628931,
  .badSq 5,
  .badPr 3,
  .badPr 23,
  .prLarge 49251214024 (-640471) (-22453),
  .badSq 3,
  .badPr 5,
  .badPr 53,
  .badPr 3,
  .prLarge 447710116703 (-652087) 355703,
  .prLarge 507829398534 (-692398) (-235681),
  .badPr 3,
  .badPr 31,
  .badPr 19,
  .badSq 3,
  .badPr 7,
  .badPr 5,
  .badPr 3,
  .badPr 29,
  .prLarge 542715676869 530234 254969,
  .badPr 3,
  .badPr 5,
  .badPr 7,
  .badSq 3,
  .badPr 13,
  .prLarge 119281096065 209209 (-418578),
  .badPr 3,
  .prLarge 572401608782 (-385251) 221660,
  .badPr 11,
  .badPr 3,
  .prLarge 275950321199 (-353062) 428743,
  .badPr 5,
  .badSq 3,
  .prLarge 423521325212 321686 (-390831),
  .prLarge 312488370257 182625 (-38678),
  .badPr 3,
  .badPr 5,
  .badPr 13,
  .badPr 3,
  .badSq 11,
  .prLarge 563853149139 736234 46579,
  .badSq 3,
  .badPr 83,
  .badPr 7,
  .badPr 3,
  .prLarge 610620623836 (-497066) (-518519),
  .badPr 5,
  .badPr 3,
  .badPr 47,
  .badSq 23,
  .badSq 3,
  .badSq 5,
  .prLarge 163255754013 441765 (-518528),
  .badPr 3,
  .badPr 43,
  .badPr 61,
  .badPr 3,
  .badPr 7,
  .prLarge 608392444991 436885 (-220771),
  .badSq 3,
  .badPr 53,
  .badPr 5,
  .badPr 3,
  .badPr 13,
  .badPr 7,
  .badPr 3,
  .badPr 5,
  .prLarge 336027330814 818625 131737,
  .badSq 3,
  .badPr 67,
  .badPr 19,
  .badPr 3,
  .badPr 11,
  .prLarge 214677414896 (-550833) 318809,
  .badPr 3,
  .badSq 97,
  .badSq 5,
  .badSq 3,
  .badSq 7,
  .prLarge 274012676400 (-548368) 69195,
  .badPr 3,
  .badPr 5,
  .prLarge 247416042957 570764 (-112419),
  .badPr 3,
  .semi 41 233 46292 11028601 370218 (-715331) (-615349) (-553220) (-55078) (-526199) 345568 196301,
  .badPr 7,
  .badSq 3,
  .prLarge 615038719295 218774 96915,
  .badPr 59,
  .badPr 3,
  .prLarge 680649869161 (-363645) 825479,
  .badPr 5,
  .badPr 3,
  .prLarge 603243389952 345489 (-805616),
  .badPr 11,
  .badSq 3,
  .badPr 5,
  .badPr 43,
  .badPr 3,
  .badPr 7,
  .semi 17 577 1022 98052070 577051 (-15256) 259447 262859 229036 453345 (-127663) 937936,
  .badPr 3,
  .badPr 13,
  .prLarge 910011006388 (-21371) (-957258),
  .badSq 3,
  .badPr 11,
  .badPr 5,
  .badPr 3,
  .badPr 19,
  .badPr 37,
  .badPr 3,
  .badPr 5,
  .semi 73 137 91625 578698 299950 49997 (-231293) (-68236) 837122 (-493309) (-599616) (-206677),
  .badSq 3,
  .badPr 79,
  .badPr 13,
  .badPr 3,
  .semi 17 593 1022 106115630 670183 (-695899) (-49757) (-98650) (-121567) (-25381) 470502 (-127393),
  .badPr 23,
  .badPr 3,
  .badPr 7,
  .badPr 5,
  .badSq 3,
  .prLarge 712468058367 793547 267994,
  .prLarge 928062387862 748949 753515,
  .badPr 3,
  .badSq 5,
  .badSq 7,
  .badPr 3,
  .prLarge 1046873826784 (-111411) (-19367),
  .prLarge 431090559800 (-353650) 857683,
  .badSq 3,
  .prLarge 258750122731 (-255921) (-868190),
  .prLarge 816415900731 (-764011) 303395,
  .badPr 3,
  .prLarge 361153797225 88683 204854,
  .badPr 5,
  .badPr 3,
  .badPr 11,
  .prLarge 45048588278 (-221047) 447778
]

private lemma chunk0_ok : chunk0.length = 163 ∧ checkChunk 17 chunk0 = true := by decide +kernel
private lemma chunk1_ok : chunk1.length = 163 ∧ checkChunk 2625 chunk1 = true := by decide +kernel
private lemma chunk2_ok : chunk2.length = 163 ∧ checkChunk 5233 chunk2 = true := by decide +kernel
private lemma chunk3_ok : chunk3.length = 163 ∧ checkChunk 7841 chunk3 = true := by decide +kernel

theorem main_proof : OMA.R_mo_191889_R2_H2_R1_H4_R1.H1 := by
  intro d m x y hd17 hsf hd16 hpd hm89 hx hxy hy64 hy8192 hpar hcop heq
  have hd_le : d ≤ 10437 := by
    by_contra hgt
    have hd_ge : 10438 ≤ d := by omega
    have hlhs : 10438 ^ 3 * 89 ^ 2 ≤ d ^ 3 * m ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hd_ge 3) (Nat.pow_le_pow_left hm89 2)
    have hrhs : x ^ 4 + y ^ 4 ≤ 8192 ^ 4 + 8192 ^ 4 :=
      Nat.add_le_add (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_left hy8192 4)
    omega
  let k : ℕ := (d - 17) / 16
  have hk_lt : k < 652 := by omega
  have hd_eq : d = 17 + 16 * k := by omega
  by_cases h0 : k < 163
  · have hk0 : k < chunk0.length := by rw [chunk0_ok.1]; exact h0
    have hchk := checkChunk_spec 17 chunk0 chunk0_ok.2 k hk0
    rw [← hd_eq] at hchk
    exact checkCert_elim _ hchk hd17 hsf hd16 hpd hx hxy hy64 hy8192 hpar hcop heq
  · by_cases h1 : k < 326
    · have hk1 : k - 163 < chunk1.length := by rw [chunk1_ok.1]; omega
      have hchk := checkChunk_spec 2625 chunk1 chunk1_ok.2 (k - 163) hk1
      have hdeq1 : 2625 + 16 * (k - 163) = d := by omega
      rw [hdeq1] at hchk
      exact checkCert_elim _ hchk hd17 hsf hd16 hpd hx hxy hy64 hy8192 hpar hcop heq
    · by_cases h2 : k < 489
      · have hk2 : k - 326 < chunk2.length := by rw [chunk2_ok.1]; omega
        have hchk := checkChunk_spec 5233 chunk2 chunk2_ok.2 (k - 326) hk2
        have hdeq2 : 5233 + 16 * (k - 326) = d := by omega
        rw [hdeq2] at hchk
        exact checkCert_elim _ hchk hd17 hsf hd16 hpd hx hxy hy64 hy8192 hpar hcop heq
      · have hk3 : k - 489 < chunk3.length := by rw [chunk3_ok.1]; omega
        have hchk := checkChunk_spec 7841 chunk3 chunk3_ok.2 (k - 489) hk3
        have hdeq3 : 7841 + 16 * (k - 489) = d := by omega
        rw [hdeq3] at hchk
        exact checkCert_elim _ hchk hd17 hsf hd16 hpd hx hxy hy64 hy8192 hpar hcop heq

end QuarticCensus

theorem OMA.solution : OMA.R_mo_191889_R2_H2_R1_H4_R1.H1 :=
  QuarticCensus.main_proof
