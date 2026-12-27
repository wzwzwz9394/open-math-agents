import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2

-- Step arxiv-1801.04770.R2.H3.R1.H1.R2.H1: hypothesis H1 of reduction arxiv-1801.04770.R2.H3.R1.H1.R2
-- Credit: @ebastos

namespace Arxiv1801H1Proof

open scoped nonZeroDivisors

/-! ### Section 1: Elementary ideal arithmetic in `Zsqrtd (-2 * d)` -/

private lemma intCast_zsqrtd_eq (D z : ℤ) : (z : Zsqrtd D) = ⟨z, 0⟩ := by
  ext <;> simp

private lemma natCast_zsqrtd_eq (D : ℤ) (n : ℕ) : ((n : ℤ) : Zsqrtd D) = ⟨(n : ℤ), 0⟩ :=
  intCast_zsqrtd_eq D (n : ℤ)

private lemma zsqrtd_norm_eq (d : ℕ) (z : Zsqrtd (-(2 * (d : ℤ)))) :
    z.norm = z.re ^ 2 + 2 * (d : ℤ) * z.im ^ 2 := by
  simp only [Zsqrtd.norm]
  ring

private lemma zsqrtd_norm_pos {d : ℕ} (hd : 0 < d) {z : Zsqrtd (-(2 * (d : ℤ)))} (hz : z ≠ 0) :
    0 < z.norm := by
  rw [zsqrtd_norm_eq]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_contra! hle
  have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz (by ext <;> simp [hre, him])

private lemma zsqrtd_nat_ne_zero {D : ℤ} {n : ℕ} (hn : 0 < n) :
    ((n : ℤ) : Zsqrtd D) ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp at this
  omega

private def quadIdeal (D : ℤ) (a : ℕ) (b : ℤ) : Ideal (Zsqrtd D) :=
  Ideal.span {((a : ℤ) : Zsqrtd D), (⟨b, 1⟩ : Zsqrtd D)}

private lemma mem_quadIdeal_a (D : ℤ) (a : ℕ) (b : ℤ) :
    ((a : ℤ) : Zsqrtd D) ∈ quadIdeal D a b :=
  Ideal.subset_span (Set.mem_insert _ _)

private lemma mem_quadIdeal_b (D : ℤ) (a : ℕ) (b : ℤ) :
    (⟨b, 1⟩ : Zsqrtd D) ∈ quadIdeal D a b :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma quadIdeal_shift (D : ℤ) (a : ℕ) (b t : ℤ) :
    quadIdeal D a (b + (a : ℤ) * t) = quadIdeal D a b := by
  apply le_antisymm
  · rw [quadIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact mem_quadIdeal_a D a b
    · have h : (⟨b + (a : ℤ) * t, 1⟩ : Zsqrtd D) =
          ⟨b, 1⟩ + (t : Zsqrtd D) * ((a : ℤ) : Zsqrtd D) := by
        ext
        · simp; ring
        · simp
      rw [h]
      exact Ideal.add_mem _ (mem_quadIdeal_b D a b) (Ideal.mul_mem_left _ _ (mem_quadIdeal_a D a b))
  · rw [quadIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact mem_quadIdeal_a D a (b + (a : ℤ) * t)
    · have h : (⟨b, 1⟩ : Zsqrtd D) =
          ⟨b + (a : ℤ) * t, 1⟩ - (t : Zsqrtd D) * ((a : ℤ) : Zsqrtd D) := by
        ext
        · simp; ring
        · simp
      rw [h]
      exact Ideal.sub_mem _ (mem_quadIdeal_b D a _) (Ideal.mul_mem_left _ _ (mem_quadIdeal_a D a _))

private lemma ideal_eq_mul_quadIdeal {d : ℕ} (hd : 0 < d)
    (I : Ideal (Zsqrtd (-(2 * (d : ℤ))))) (hI : I ≠ ⊥) :
    ∃ (c a : ℕ) (b : ℤ), 0 < c ∧ 0 < a ∧ (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) ∧
      I = Ideal.span {((c : ℤ) : Zsqrtd (-(2 * (d : ℤ))))} *
        quadIdeal (-(2 * (d : ℤ))) a b := by
  classical
  let D : ℤ := -(2 * (d : ℤ))
  obtain ⟨z₀, hz₀I, hz₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hnorm_pos : 0 < z₀.norm := zsqrtd_norm_pos hd hz₀ne
  have hnorm_mem : (z₀.norm : Zsqrtd D) ∈ I := by
    rw [Zsqrtd.norm_eq_mul_conj]
    exact Ideal.mul_mem_right _ I hz₀I
  have him_ex : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, (⟨x, (n : ℤ)⟩ : Zsqrtd D) ∈ I := by
    refine ⟨z₀.norm.toNat, by omega, 0, ?_⟩
    have hmul : (z₀.norm : Zsqrtd D) * ⟨0, 1⟩ = ⟨0, (z₀.norm.toNat : ℤ)⟩ := by
      ext <;> simp [Int.toNat_of_nonneg hnorm_pos.le]
    rw [← hmul]
    exact Ideal.mul_mem_right _ I hnorm_mem
  have hre_ex : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : Zsqrtd D) ∈ I := by
    refine ⟨z₀.norm.toNat, by omega, ?_⟩
    simpa [Int.toNat_of_nonneg hnorm_pos.le] using hnorm_mem
  let c : ℕ := Nat.find him_ex
  have hc_spec : 0 < c ∧ ∃ x : ℤ, (⟨x, (c : ℤ)⟩ : Zsqrtd D) ∈ I := Nat.find_spec him_ex
  have hc_pos : 0 < c := hc_spec.1
  obtain ⟨b₀, hb₀I⟩ := hc_spec.2
  let a₀ : ℕ := Nat.find hre_ex
  have ha₀_spec : 0 < a₀ ∧ ((a₀ : ℤ) : Zsqrtd D) ∈ I := Nat.find_spec hre_ex
  have ha₀_pos : 0 < a₀ := ha₀_spec.1
  have ha₀I : ((a₀ : ℤ) : Zsqrtd D) ∈ I := ha₀_spec.2
  have hc_dvd_im : ∀ z ∈ I, (c : ℤ) ∣ z.im := by
    intro z hzI
    let q : ℤ := z.im / (c : ℤ)
    let r : ℤ := z.im % (c : ℤ)
    have hrem : 0 ≤ r ∧ r < (c : ℤ) :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hmem : (⟨z.re - q * b₀, r⟩ : Zsqrtd D) ∈ I := by
      have heq : (⟨z.re - q * b₀, r⟩ : Zsqrtd D) = z - (q : Zsqrtd D) * ⟨b₀, (c : ℤ)⟩ := by
        ext
        · simp [q]
        · simp [q, r]
          linarith [Int.mul_ediv_add_emod z.im (c : ℤ)]
      rw [heq]
      exact Ideal.sub_mem _ hzI (Ideal.mul_mem_left _ _ hb₀I)
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hrpos : 0 < r.toNat := by omega
      have hrlt : r.toNat < c := by omega
      have hcontr := Nat.find_min him_ex hrlt
      apply hcontr
      refine ⟨hrpos, z.re - q * b₀, ?_⟩
      simpa [Int.toNat_of_nonneg hrem.1] using hmem
  have ha₀_dvd_re : ∀ x : ℤ, (x : Zsqrtd D) ∈ I → (a₀ : ℤ) ∣ x := by
    intro x hxI
    let q : ℤ := x / (a₀ : ℤ)
    let r : ℤ := x % (a₀ : ℤ)
    have hrem : 0 ≤ r ∧ r < (a₀ : ℤ) :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hmem : (r : Zsqrtd D) ∈ I := by
      have heq : (r : Zsqrtd D) = (x : Zsqrtd D) - (q : Zsqrtd D) * ((a₀ : ℤ) : Zsqrtd D) := by
        ext
        · simp [q, r]
          linarith [Int.mul_ediv_add_emod x (a₀ : ℤ)]
        · simp
      rw [heq]
      exact Ideal.sub_mem _ hxI (Ideal.mul_mem_left _ _ ha₀I)
    by_cases hr0 : r = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · exfalso
      have hrpos : 0 < r.toNat := by omega
      have hrlt : r.toNat < a₀ := by omega
      have hcontr := Nat.find_min hre_ex hrlt
      apply hcontr
      refine ⟨hrpos, ?_⟩
      simpa [Int.toNat_of_nonneg hrem.1] using hmem
  have hc_dvd_a₀ : (c : ℤ) ∣ (a₀ : ℤ) := by
    have hm : ((a₀ : ℤ) : Zsqrtd D) * ⟨0, 1⟩ ∈ I := Ideal.mul_mem_right _ I ha₀I
    have := hc_dvd_im _ hm
    simpa using this
  have hc_dvd_b₀ : (c : ℤ) ∣ b₀ := by
    have hm : (⟨b₀, (c : ℤ)⟩ : Zsqrtd D) * ⟨0, 1⟩ ∈ I := Ideal.mul_mem_right _ I hb₀I
    have := hc_dvd_im _ hm
    simpa using this
  obtain ⟨a_int, ha_int⟩ := hc_dvd_a₀
  obtain ⟨b, hb_eq⟩ := hc_dvd_b₀
  have ha_int_pos : 0 < a_int := by nlinarith
  let a : ℕ := a_int.toNat
  have ha_pos : 0 < a := by omega
  have ha₀_eq : (a₀ : ℤ) = (c : ℤ) * (a : ℤ) := by
    rw [ha_int, Int.toNat_of_nonneg ha_int_pos.le]
  have hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) := by
    let N : ℤ := (c : ℤ) * (b ^ 2 + 2 * (d : ℤ))
    have hm : (⟨b₀, (c : ℤ)⟩ : Zsqrtd D) * ⟨b, -1⟩ ∈ I := Ideal.mul_mem_right _ I hb₀I
    have heq : (⟨b₀, (c : ℤ)⟩ : Zsqrtd D) * ⟨b, -1⟩ = (N : Zsqrtd D) := by
      ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, D, N, hb_eq]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast, hb_eq]; ring
    rw [heq] at hm
    have hdiv := ha₀_dvd_re N hm
    rw [ha₀_eq] at hdiv
    exact (Int.mul_dvd_mul_iff_left (by omega : (c : ℤ) ≠ 0)).mp hdiv
  refine ⟨c, a, b, hc_pos, ha_pos, hdvd, ?_⟩
  apply le_antisymm
  · intro z hzI
    obtain ⟨q, hq⟩ := hc_dvd_im z hzI
    have hz0 : ((z.re - q * b₀ : ℤ) : Zsqrtd D) ∈ I := by
      have heq : ((z.re - q * b₀ : ℤ) : Zsqrtd D) = z - (q : Zsqrtd D) * ⟨b₀, (c : ℤ)⟩ := by
        ext
        · simp
        · simp [hq]; ring
      rw [heq]
      exact Ideal.sub_mem _ hzI (Ideal.mul_mem_left _ _ hb₀I)
    have hdiv : (a₀ : ℤ) ∣ z.re - q * b₀ := ha₀_dvd_re _ hz0
    obtain ⟨t, ht⟩ := hdiv
    have hdecomp : z = ((c : ℤ) : Zsqrtd D) * ((t : Zsqrtd D) * ((a : ℤ) : Zsqrtd D) +
        (q : Zsqrtd D) * ⟨b, 1⟩) := by
      ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          Zsqrtd.im_mul, Zsqrtd.im_add, mul_zero, zero_mul, add_zero, zero_add]
        have : z.re = q * ((c : ℤ) * b) + ((c : ℤ) * (a : ℤ)) * t := by
          rw [← hb_eq, ← ha₀_eq]; linarith
        linarith
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_add, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          Zsqrtd.re_mul, Zsqrtd.re_add, zero_mul, mul_zero, add_zero, zero_add, mul_one]
        exact hq
    rw [hdecomp]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl)
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_quadIdeal_a D a b))
        (Ideal.mul_mem_left _ _ (mem_quadIdeal_b D a b)))
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨u, rfl⟩ := hx
    have hmul_in : ∀ w ∈ quadIdeal D a b, ((c : ℤ) : Zsqrtd D) * w ∈ I := by
      intro w hw
      rw [quadIdeal, Ideal.mem_span_pair] at hw
      obtain ⟨r₁, r₂, rfl⟩ := hw
      rw [mul_add, mul_left_comm _ r₁, mul_left_comm _ r₂]
      have h1 : ((c : ℤ) : Zsqrtd D) * ((a : ℤ) : Zsqrtd D) = ((a₀ : ℤ) : Zsqrtd D) := by
        ext <;> simp [ha₀_eq]
      have h2 : ((c : ℤ) : Zsqrtd D) * ⟨b, 1⟩ = ⟨b₀, (c : ℤ)⟩ := by
        ext <;> simp [hb_eq]
      rw [h1, h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha₀I) (Ideal.mul_mem_left _ _ hb₀I)
    rw [mul_assoc, mul_comm u y, ← mul_assoc]
    exact Ideal.mul_mem_right _ I (hmul_in y hy)

private lemma not_four_dvd_sq_add_two_odd {d : ℕ} (hd_odd : Odd d) (b : ℤ) :
    ¬ ((4 : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) := by
  intro h
  obtain ⟨k, rfl⟩ := hd_odd
  obtain ⟨m, hm⟩ := h
  have hmod : (b ^ 2 + 2 * ((2 * k + 1 : ℕ) : ℤ)) % 4 = 0 := by omega
  have h1 : b ^ 2 % 4 = (b % 4) * (b % 4) % 4 := by rw [sq, Int.mul_emod]
  rw [Int.add_emod, h1] at hmod
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hb with h0 | h0 | h0 | h0 <;> rw [h0] at hmod <;> omega

private lemma not_prime_sq_dvd_sq_add_two_d {d p : ℕ} (hd_sf : Squarefree d) (hd_odd : Odd d)
    (hp : p.Prime) (b : ℤ) (hpb : (p : ℤ) ∣ 2 * b) (hp2 : ((p : ℤ) ^ 2) ∣ b ^ 2 + 2 * (d : ℤ)) :
    False := by
  by_cases hp2eq : p = 2
  · subst hp2eq
    exact not_four_dvd_sq_add_two_odd hd_odd b (by simpa using hp2)
  · have hp_odd : ¬ (p ∣ 2) := by
      intro h
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have := hp.two_le
      omega
    have hpb' : (p : ℤ) ∣ b := by
      have hcop : IsCoprime (p : ℤ) 2 := by
        have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hp_odd
        exact_mod_cast this.isCoprime
      exact hcop.dvd_of_dvd_mul_left hpb
    have hpb2 : (p : ℤ) ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hpb' 2
    have hp2d : (p : ℤ) ^ 2 ∣ 2 * (d : ℤ) := by
      have := dvd_sub hp2 hpb2
      simpa using this
    have hp2d_nat : p ^ 2 ∣ 2 * d := by exact_mod_cast hp2d
    have hcop2 : Nat.Coprime (p ^ 2) 2 := (hp.coprime_iff_not_dvd.mpr hp_odd).pow_left 2
    have hp2_dvd_d : p ^ 2 ∣ d := hcop2.dvd_of_dvd_mul_left hp2d_nat
    have hu : IsUnit p := hd_sf p (by rwa [← sq])
    exact hp.ne_one (Nat.isUnit_iff.mp hu)

private lemma int_bezout_three {a : ℕ} {x y : ℤ}
    (hg : Nat.gcd a (Nat.gcd x.natAbs y.natAbs) = 1) :
    ∃ r s t : ℤ, r * (a : ℤ) + s * x + t * y = 1 := by
  set g := Nat.gcd x.natAbs y.natAbs
  have h1 : (1 : ℤ) = (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g := by
    have := Nat.gcd_eq_gcd_ab a g
    rwa [hg, Nat.cast_one] at this
  have h2 : (g : ℤ) = (x.natAbs : ℤ) * Nat.gcdA x.natAbs y.natAbs +
      (y.natAbs : ℤ) * Nat.gcdB x.natAbs y.natAbs :=
    Nat.gcd_eq_gcd_ab x.natAbs y.natAbs
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy
  · refine ⟨Nat.gcdA a g, Nat.gcdB a g * Nat.gcdA x.natAbs y.natAbs,
      Nat.gcdB a g * Nat.gcdB x.natAbs y.natAbs, ?_⟩
    rw [← hx, ← hy] at h2; linear_combination -h1 - Nat.gcdB a g * h2
  · refine ⟨Nat.gcdA a g, Nat.gcdB a g * Nat.gcdA x.natAbs y.natAbs,
      -(Nat.gcdB a g * Nat.gcdB x.natAbs y.natAbs), ?_⟩
    have hy' : (y.natAbs : ℤ) = -y := by linarith
    rw [← hx, hy'] at h2; linear_combination -h1 - Nat.gcdB a g * h2
  · refine ⟨Nat.gcdA a g, -(Nat.gcdB a g * Nat.gcdA x.natAbs y.natAbs),
      Nat.gcdB a g * Nat.gcdB x.natAbs y.natAbs, ?_⟩
    have hx' : (x.natAbs : ℤ) = -x := by linarith
    rw [hx', ← hy] at h2; linear_combination -h1 - Nat.gcdB a g * h2
  · refine ⟨Nat.gcdA a g, -(Nat.gcdB a g * Nat.gcdA x.natAbs y.natAbs),
      -(Nat.gcdB a g * Nat.gcdB x.natAbs y.natAbs), ?_⟩
    have hx' : (x.natAbs : ℤ) = -x := by linarith
    have hy' : (y.natAbs : ℤ) = -y := by linarith
    rw [hx', hy'] at h2; linear_combination -h1 - Nat.gcdB a g * h2

private lemma quadIdeal_mul_conj {d a : ℕ} {b : ℤ}
    (hd_sf : Squarefree d) (hd_odd : Odd d) (_ha : 0 < a)
    (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    quadIdeal (-(2 * (d : ℤ))) a b * quadIdeal (-(2 * (d : ℤ))) a (-b) =
      Ideal.span {((a : ℤ) : Zsqrtd (-(2 * (d : ℤ))))} := by
  let D : ℤ := -(2 * (d : ℤ))
  obtain ⟨q, hq⟩ := hdvd
  apply le_antisymm
  · rw [quadIdeal, quadIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    change x * y ∈ Ideal.span {((a : ℤ) : Zsqrtd D)}
    rw [Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨((a : ℤ) : Zsqrtd D), rfl⟩
    · exact ⟨⟨-b, 1⟩, rfl⟩
    · exact ⟨⟨b, 1⟩, mul_comm _ _⟩
    · refine ⟨(-q : Zsqrtd D), ?_⟩
      ext
      · simp [D]; linarith
      · simp
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hg1 : Nat.gcd a (Nat.gcd (2 * b).natAbs q.natAbs) = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ Nat.gcd (2 * b).natAbs q.natAbs := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpb : (p : ℤ) ∣ 2 * b := Int.natCast_dvd.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _))
      have hpq : (p : ℤ) ∣ q := Int.natCast_dvd.mpr (dvd_trans hpg (Nat.gcd_dvd_right _ _))
      have hp2 : (p : ℤ) ^ 2 ∣ b ^ 2 + 2 * (d : ℤ) := by
        rw [hq, sq]
        exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hpa) hpq
      exact not_prime_sq_dvd_sq_add_two_d hd_sf hd_odd hp b hpb hp2
    obtain ⟨r, s, t, hbez⟩ := int_bezout_three hg1
    have h1 : (((a : ℤ) * (a : ℤ) : ℤ) : Zsqrtd D) ∈ quadIdeal D a b * quadIdeal D a (-b) := by
      have : (((a : ℤ) * (a : ℤ) : ℤ) : Zsqrtd D) = ((a : ℤ) : Zsqrtd D) * ((a : ℤ) : Zsqrtd D) := by
        ext <;> simp
      rw [this]
      exact Ideal.mul_mem_mul (mem_quadIdeal_a D a b) (mem_quadIdeal_a D a (-b))
    have h2 : (((a : ℤ) * (2 * b) : ℤ) : Zsqrtd D) ∈ quadIdeal D a b * quadIdeal D a (-b) := by
      have : (((a : ℤ) * (2 * b) : ℤ) : Zsqrtd D) =
          ⟨b, 1⟩ * ((a : ℤ) : Zsqrtd D) - ((a : ℤ) : Zsqrtd D) * ⟨-b, 1⟩ := by
        ext
        · simp; ring
        · simp
      rw [this]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_mul (mem_quadIdeal_b D a b) (mem_quadIdeal_a D a (-b)))
        (Ideal.mul_mem_mul (mem_quadIdeal_a D a b) (mem_quadIdeal_b D a (-b)))
    have h3 : (((a : ℤ) * q : ℤ) : Zsqrtd D) ∈ quadIdeal D a b * quadIdeal D a (-b) := by
      have : (((a : ℤ) * q : ℤ) : Zsqrtd D) = -((⟨b, 1⟩ : Zsqrtd D) * ⟨-b, 1⟩) := by
        ext
        · simp [D]; linarith
        · simp
      rw [this]
      exact neg_mem (Ideal.mul_mem_mul (mem_quadIdeal_b D a b) (mem_quadIdeal_b D a (-b)))
    have ha_eq : ((a : ℤ) : Zsqrtd D) =
        (r : Zsqrtd D) * (((a : ℤ) * (a : ℤ) : ℤ) : Zsqrtd D) +
        (s : Zsqrtd D) * (((a : ℤ) * (2 * b) : ℤ) : Zsqrtd D) +
        (t : Zsqrtd D) * (((a : ℤ) * q : ℤ) : Zsqrtd D) := by
      ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          mul_zero, add_zero]
        linear_combination -(a : ℤ) * hbez
      · simp
    rw [ha_eq]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2))
      (Ideal.mul_mem_left _ _ h3)

private lemma quadIdeal_mul_prime {d q m : ℕ} {b : ℤ}
    (hd_sf : Squarefree d) (hd_odd : Odd d) (hq : q.Prime) (_hm : 0 < m)
    (hdvd : ((q * m : ℕ) : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    quadIdeal (-(2 * (d : ℤ))) (q * m) b =
      quadIdeal (-(2 * (d : ℤ))) q b * quadIdeal (-(2 * (d : ℤ))) m b := by
  let D : ℤ := -(2 * (d : ℤ))
  obtain ⟨k, hk⟩ := hdvd
  apply le_antisymm
  · rw [quadIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · have : (((q * m : ℕ) : ℤ) : Zsqrtd D) = ((q : ℤ) : Zsqrtd D) * ((m : ℤ) : Zsqrtd D) := by
        ext <;> simp
      rw [this]
      exact Ideal.mul_mem_mul (mem_quadIdeal_a D q b) (mem_quadIdeal_a D m b)
    · have hg1 : Nat.gcd q (Nat.gcd (m : ℤ).natAbs (2 * b).natAbs) = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpq : p ∣ q := dvd_trans hpd (Nat.gcd_dvd_left _ _)
        have hpeq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
        subst hpeq
        have hpg : p ∣ Nat.gcd (m : ℤ).natAbs (2 * b).natAbs := dvd_trans hpd (Nat.gcd_dvd_right _ _)
        have hpm : p ∣ m := by simpa using dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hpb : (p : ℤ) ∣ 2 * b := Int.natCast_dvd.mpr (dvd_trans hpg (Nat.gcd_dvd_right _ _))
        have hp2 : (p : ℤ) ^ 2 ∣ b ^ 2 + 2 * (d : ℤ) := by
          rw [hk, Nat.cast_mul, sq]
          exact dvd_mul_of_dvd_left (mul_dvd_mul_left (p : ℤ) (Int.natCast_dvd_natCast.mpr hpm)) k
        exact not_prime_sq_dvd_sq_add_two_d hd_sf hd_odd hp b hpb hp2
      obtain ⟨r, s, t, hbez⟩ := int_bezout_three hg1
      have h1 : ((q : ℤ) : Zsqrtd D) * ⟨b, 1⟩ ∈ quadIdeal D q b * quadIdeal D m b :=
        Ideal.mul_mem_mul (mem_quadIdeal_a D q b) (mem_quadIdeal_b D m b)
      have h2 : ((m : ℤ) : Zsqrtd D) * ⟨b, 1⟩ ∈ quadIdeal D q b * quadIdeal D m b := by
        rw [mul_comm ((m : ℤ) : Zsqrtd D) ⟨b, 1⟩]
        exact Ideal.mul_mem_mul (mem_quadIdeal_b D q b) (mem_quadIdeal_a D m b)
      have h3 : ((2 * b : ℤ) : Zsqrtd D) * ⟨b, 1⟩ ∈ quadIdeal D q b * quadIdeal D m b := by
        have hsq : (⟨b, 1⟩ : Zsqrtd D) * ⟨b, 1⟩ ∈ quadIdeal D q b * quadIdeal D m b :=
          Ideal.mul_mem_mul (mem_quadIdeal_b D q b) (mem_quadIdeal_b D m b)
        have hqm : (((q * m : ℕ) : ℤ) : Zsqrtd D) ∈ quadIdeal D q b * quadIdeal D m b := by
          have : (((q * m : ℕ) : ℤ) : Zsqrtd D) = ((q : ℤ) : Zsqrtd D) * ((m : ℤ) : Zsqrtd D) := by
            ext <;> simp
          rw [this]
          exact Ideal.mul_mem_mul (mem_quadIdeal_a D q b) (mem_quadIdeal_a D m b)
        have hid : ((2 * b : ℤ) : Zsqrtd D) * ⟨b, 1⟩ =
            (⟨b, 1⟩ : Zsqrtd D) * ⟨b, 1⟩ + (k : Zsqrtd D) * (((q * m : ℕ) : ℤ) : Zsqrtd D) := by
          ext
          · simp [D]; push_cast at hk; linarith
          · simp; ring
        rw [hid]
        exact Ideal.add_mem _ hsq (Ideal.mul_mem_left _ _ hqm)
      have hcomb : (⟨b, 1⟩ : Zsqrtd D) =
          (r : Zsqrtd D) * (((q : ℤ) : Zsqrtd D) * ⟨b, 1⟩) +
          (s : Zsqrtd D) * (((m : ℤ) : Zsqrtd D) * ⟨b, 1⟩) +
          (t : Zsqrtd D) * (((2 * b : ℤ) : Zsqrtd D) * ⟨b, 1⟩) := by
        ext
        · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
            Zsqrtd.im_mul, mul_zero, zero_mul, add_zero]
          linear_combination -b * hbez
        · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
            Zsqrtd.re_mul, mul_zero, zero_mul, add_zero, mul_one]
          linear_combination -hbez
      rw [hcomb]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2))
        (Ideal.mul_mem_left _ _ h3)
  · rw [quadIdeal, quadIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have : ((q : ℤ) : Zsqrtd D) * ((m : ℤ) : Zsqrtd D) = (((q * m : ℕ) : ℤ) : Zsqrtd D) := by
        ext <;> simp
      rw [this]; exact mem_quadIdeal_a D (q * m) b
    · exact Ideal.mul_mem_left _ _ (mem_quadIdeal_b D (q * m) b)
    · exact Ideal.mul_mem_right _ _ (mem_quadIdeal_b D (q * m) b)
    · have hid : (⟨b, 1⟩ : Zsqrtd D) * ⟨b, 1⟩ =
          ((2 * b : ℤ) : Zsqrtd D) * ⟨b, 1⟩ - (k : Zsqrtd D) * (((q * m : ℕ) : ℤ) : Zsqrtd D) := by
        ext
        · simp [D]; push_cast at hk; linarith
        · simp; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (mem_quadIdeal_b D (q * m) b))
        (Ideal.mul_mem_left _ _ (mem_quadIdeal_a D (q * m) b))

private lemma quadIdeal_prime_pow {d q : ℕ} {b : ℤ}
    (hd_sf : Squarefree d) (hd_odd : Odd d) (hq : q.Prime) (k : ℕ)
    (hdvd : ((q ^ k : ℕ) : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    quadIdeal (-(2 * (d : ℤ))) (q ^ k) b = (quadIdeal (-(2 * (d : ℤ))) q b) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [Ideal.one_eq_top]
    exact Ideal.eq_top_of_isUnit_mem _ (mem_quadIdeal_a _ 1 b) (by simp)
  | succ k ih =>
    have hdiv_k : ((q ^ k : ℕ) : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q (Nat.le_succ k))) hdvd
    rw [pow_succ', pow_succ']
    have hdvd' : ((q * q ^ k : ℕ) : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) := by
      rwa [← pow_succ']
    rw [quadIdeal_mul_prime hd_sf hd_odd hq (pow_pos hq.pos k) hdvd', ih hdiv_k]

private lemma quadIdeal_descent {d a q : ℕ} {b : ℤ}
    (hq : b ^ 2 + 2 * (d : ℤ) = (a : ℤ) * (q : ℤ)) :
    Ideal.span {((a : ℤ) : Zsqrtd (-(2 * (d : ℤ))))} * quadIdeal (-(2 * (d : ℤ))) q (-b) =
      Ideal.span {(⟨-b, 1⟩ : Zsqrtd (-(2 * (d : ℤ))))} * quadIdeal (-(2 * (d : ℤ))) a b := by
  let D : ℤ := -(2 * (d : ℤ))
  apply le_antisymm
  · rw [quadIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
    subst hx
    rcases hy with rfl | rfl
    · have : ((a : ℤ) : Zsqrtd D) * ((q : ℤ) : Zsqrtd D) =
          (-1 : Zsqrtd D) * ((⟨-b, 1⟩ : Zsqrtd D) * ⟨b, 1⟩) := by
        ext
        · simp [D]; linarith
        · simp
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_quadIdeal_b D a b))
    · rw [mul_comm ((a : ℤ) : Zsqrtd D) ⟨-b, 1⟩]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_quadIdeal_a D a b)
  · rw [quadIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
    subst hx
    rcases hy with rfl | rfl
    · rw [mul_comm (⟨-b, 1⟩ : Zsqrtd D) ((a : ℤ) : Zsqrtd D)]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_quadIdeal_b D q (-b))
    · have : (⟨-b, 1⟩ : Zsqrtd D) * ⟨b, 1⟩ =
          (-1 : Zsqrtd D) * (((a : ℤ) : Zsqrtd D) * ((q : ℤ) : Zsqrtd D)) := by
        ext
        · simp [D]; linarith
        · simp
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_quadIdeal_a D q (-b)))

/-! ### Section 2: Connecting `quadIdeal` to `ClassGroup (Zsqrtd (-2 * d))` -/

section ClassGroupSection

variable {d : ℕ} [IsDomain (Zsqrtd (-(2 * (d : ℤ))))]

private abbrev R (d : ℕ) := Zsqrtd (-(2 * (d : ℤ)))
private abbrev K (d : ℕ) := FractionRing (R d)

omit [IsDomain (Zsqrtd (-(2 * (d : ℤ))))] in
private lemma coeIdeal_pow_eq (I : Ideal (R d)) (k : ℕ) :
    ((I ^ k : Ideal (R d)) : FractionalIdeal (R d)⁰ (K d)) =
      (I : FractionalIdeal (R d)⁰ (K d)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, FractionalIdeal.coeIdeal_mul, ih]

private noncomputable def mkQuadUnit (hd_sf : Squarefree d) (hd_odd : Odd d)
    (a : ℕ) (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    (FractionalIdeal (R d)⁰ (K d))ˣ where
  val := (quadIdeal (-(2 * (d : ℤ))) a b : FractionalIdeal (R d)⁰ (K d))
  inv := FractionalIdeal.spanSingleton (R d)⁰ (algebraMap (R d) (K d) ((a : ℤ) : R d))⁻¹ *
    (quadIdeal (-(2 * (d : ℤ))) a (-b) : FractionalIdeal (R d)⁰ (K d))
  val_inv := by
    have ha_ne : algebraMap (R d) (K d) ((a : ℤ) : R d) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K d)).not.mpr (zsqrtd_nat_ne_zero ha)
    rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul,
      quadIdeal_mul_conj hd_sf hd_odd ha hdvd, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha_ne,
      FractionalIdeal.spanSingleton_one]
  inv_val := by
    have ha_ne : algebraMap (R d) (K d) ((a : ℤ) : R d) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K d)).not.mpr (zsqrtd_nat_ne_zero ha)
    rw [mul_assoc, ← FractionalIdeal.coeIdeal_mul,
      mul_comm (quadIdeal (-(2 * (d : ℤ))) a (-b)) (quadIdeal (-(2 * (d : ℤ))) a b),
      quadIdeal_mul_conj hd_sf hd_odd ha hdvd, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha_ne,
      FractionalIdeal.spanSingleton_one]

private noncomputable def mkQuadClass (hd_sf : Squarefree d) (hd_odd : Odd d)
    (a : ℕ) (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    ClassGroup (R d) :=
  ClassGroup.mk (K d) (mkQuadUnit hd_sf hd_odd a b ha hdvd)

private lemma mkQuadClass_eq_of_ideal_eq (hd_sf : Squarefree d) (hd_odd : Odd d)
    {a₁ a₂ : ℕ} {b₁ b₂ : ℤ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂}
    {h₁ : (a₁ : ℤ) ∣ b₁ ^ 2 + 2 * (d : ℤ)} {h₂ : (a₂ : ℤ) ∣ b₂ ^ 2 + 2 * (d : ℤ)}
    (heq : quadIdeal (-(2 * (d : ℤ))) a₁ b₁ = quadIdeal (-(2 * (d : ℤ))) a₂ b₂) :
    mkQuadClass hd_sf hd_odd a₁ b₁ ha₁ h₁ = mkQuadClass hd_sf hd_odd a₂ b₂ ha₂ h₂ := by
  unfold mkQuadClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal rfl rfl]
  exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [heq]⟩

private lemma mkQuadClass_mul_conj (hd_sf : Squarefree d) (hd_odd : Odd d)
    (a : ℕ) (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) :
    mkQuadClass hd_sf hd_odd a b ha hdvd *
      mkQuadClass hd_sf hd_odd a (-b) ha (by simpa using hdvd) = 1 := by
  unfold mkQuadClass
  rw [← map_mul, ClassGroup.mk_eq_one_of_coe_ideal (I' := quadIdeal (-(2 * (d : ℤ))) a b *
      quadIdeal (-(2 * (d : ℤ))) a (-b))]
  · exact ⟨((a : ℤ) : R d), zsqrtd_nat_ne_zero ha, quadIdeal_mul_conj hd_sf hd_odd ha hdvd⟩
  · simp [mkQuadUnit, FractionalIdeal.coeIdeal_mul]

private lemma classGroup_eq_mkQuadClass (hd_sf : Squarefree d) (hd_odd : Odd d)
    (x : ClassGroup (R d)) :
    ∃ (a : ℕ) (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)),
      x = mkQuadClass hd_sf hd_odd a b ha hdvd := by
  have hd_pos : 0 < d := by obtain ⟨k, rfl⟩ := hd_odd; omega
  refine ClassGroup.induction (K d) (fun I => ?_) x
  obtain ⟨r, J, hr, hIJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (R d)⁰ (K d))
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot, mul_zero] at hIJ
    exact I.ne_zero hIJ
  obtain ⟨c, a, b, hc, ha, hdvd, hJ⟩ := ideal_eq_mul_quadIdeal hd_pos J hJ_ne
  refine ⟨a, b, ha, hdvd, ?_⟩
  have hr_map : algebraMap (R d) (K d) r ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K d)).not.mpr hr
  let ru : (K d)ˣ := Units.mk0 (algebraMap (R d) (K d) r) hr_map
  let I' : (FractionalIdeal (R d)⁰ (K d))ˣ := I * toPrincipalIdeal (R d) (K d) ru
  have hI'_val : (I' : FractionalIdeal (R d)⁰ (K d)) = (J : FractionalIdeal (R d)⁰ (K d)) := by
    dsimp only [I', ru]
    rw [Units.val_mul, coe_toPrincipalIdeal, hIJ, Units.val_mk0,
      mul_right_comm (FractionalIdeal.spanSingleton (R d)⁰ _) (J : FractionalIdeal (R d)⁰ (K d)),
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hr_map,
      FractionalIdeal.spanSingleton_one, one_mul]
  have hmk_eq : ClassGroup.mk (K d) I = ClassGroup.mk (K d) I' := by
    rw [ClassGroup.mk_eq_mk]
    exact ⟨ru, rfl⟩
  rw [hmk_eq]
  unfold mkQuadClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal hI'_val rfl]
  refine ⟨1, ((c : ℤ) : R d), one_ne_zero, zsqrtd_nat_ne_zero hc, ?_⟩
  rw [Ideal.span_singleton_one, Ideal.top_mul, hJ]

private lemma classGroup_eq_reduced_mkQuadClass (hd_sf : Squarefree d) (hd_odd : Odd d)
    (x : ClassGroup (R d)) :
    ∃ (a : ℕ) (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)),
      3 * a ^ 2 ≤ 8 * d ∧ 0 ≤ b ∧ b < (a : ℤ) ∧
      x = mkQuadClass hd_sf hd_odd a b ha hdvd := by
  have hd_pos : 0 < d := by obtain ⟨k, rfl⟩ := hd_odd; omega
  obtain ⟨a, b, ha, hdvd, rfl⟩ := classGroup_eq_mkQuadClass hd_sf hd_odd x
  have hmain : ∀ n : ℕ, ∀ a ≤ n, ∀ (b : ℤ) (ha : 0 < a) (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)),
      ∃ (a' : ℕ) (b' : ℤ) (ha' : 0 < a') (hdvd' : (a' : ℤ) ∣ b' ^ 2 + 2 * (d : ℤ)),
        3 * a' ^ 2 ≤ 8 * d ∧ 0 ≤ b' ∧ b' < (a' : ℤ) ∧
        mkQuadClass hd_sf hd_odd a b ha hdvd = mkQuadClass hd_sf hd_odd a' b' ha' hdvd' := by
    intro n
    induction n with
    | zero => intro a han; omega
    | succ n ih =>
      intro a han b ha hdvd
      let r0 : ℤ := b % (a : ℤ)
      have hr0_ge : 0 ≤ r0 := Int.emod_nonneg _ (by omega)
      have hr0_lt : r0 < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
      let b1 : ℤ := if 2 * r0 ≤ (a : ℤ) then r0 else r0 - (a : ℤ)
      have hb1_sq : 4 * b1 ^ 2 ≤ (a : ℤ) ^ 2 := by
        dsimp [b1]
        split_ifs with hle <;> nlinarith
      have hb1_shift : ∃ t : ℤ, b = b1 + (a : ℤ) * t := by
        dsimp [b1]
        split_ifs with hle
        · refine ⟨b / (a : ℤ), ?_⟩
          linarith [Int.mul_ediv_add_emod b (a : ℤ)]
        · refine ⟨b / (a : ℤ) + 1, ?_⟩
          linarith [Int.mul_ediv_add_emod b (a : ℤ)]
      obtain ⟨t, ht⟩ := hb1_shift
      have hdvd1 : (a : ℤ) ∣ b1 ^ 2 + 2 * (d : ℤ) := by
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k - 2 * b1 * t - (a : ℤ) * t ^ 2, ?_⟩
        rw [ht] at hk; linear_combination hk
      have heq1 : mkQuadClass hd_sf hd_odd a b ha hdvd =
          mkQuadClass hd_sf hd_odd a b1 ha hdvd1 := by
        apply mkQuadClass_eq_of_ideal_eq
        rw [ht, quadIdeal_shift]
      have ⟨q_int, hq_int⟩ := hdvd1
      have hq_pos : 0 < q_int := by nlinarith [sq_nonneg b1]
      let q : ℕ := q_int.toNat
      have hq_nat_pos : 0 < q := by omega
      have hq_eq : b1 ^ 2 + 2 * (d : ℤ) = (a : ℤ) * (q : ℤ) := by
        rw [hq_int, Int.toNat_of_nonneg hq_pos.le]
      by_cases haq : a ≤ q
      · have h3a : 3 * a ^ 2 ≤ 8 * d := by
          have h3z : 3 * (a : ℤ) ^ 2 ≤ 8 * (d : ℤ) := by
            have haqz : (a : ℤ) ≤ (q : ℤ) := by exact_mod_cast haq
            nlinarith
          exact_mod_cast h3z
        have hdvd0 : (a : ℤ) ∣ r0 ^ 2 + 2 * (d : ℤ) := by
          obtain ⟨k, hk⟩ := hdvd
          have hbr : b = r0 + (a : ℤ) * (b / (a : ℤ)) := by
            linarith [Int.mul_ediv_add_emod b (a : ℤ)]
          refine ⟨k - 2 * r0 * (b / (a : ℤ)) - (a : ℤ) * (b / (a : ℤ)) ^ 2, ?_⟩
          rw [hbr] at hk; linear_combination hk
        refine ⟨a, r0, ha, hdvd0, h3a, hr0_ge, hr0_lt, ?_⟩
        apply mkQuadClass_eq_of_ideal_eq
        have hbr : b = r0 + (a : ℤ) * (b / (a : ℤ)) := by
          linarith [Int.mul_ediv_add_emod b (a : ℤ)]
        conv_lhs => rw [hbr, quadIdeal_shift]
      · have hqlt : q < a := by omega
        have hdvdq : (q : ℤ) ∣ (-b1) ^ 2 + 2 * (d : ℤ) := ⟨(a : ℤ), by linarith⟩
        have hstep : mkQuadClass hd_sf hd_odd a b1 ha hdvd1 =
            mkQuadClass hd_sf hd_odd q (-b1) hq_nat_pos hdvdq := by
          unfold mkQuadClass
          rw [ClassGroup.mk_eq_mk_of_coe_ideal rfl rfl]
          refine ⟨⟨-b1, 1⟩, ((a : ℤ) : R d), ?_, zsqrtd_nat_ne_zero ha, (quadIdeal_descent hq_eq).symm⟩
          intro h0
          have := congrArg Zsqrtd.im h0
          simp at this
        obtain ⟨a', b', ha', hdvd', h3a', hb'0, hb'lt, hrest⟩ := ih q (by omega) (-b1) hq_nat_pos hdvdq
        exact ⟨a', b', ha', hdvd', h3a', hb'0, hb'lt, heq1.trans (hstep.trans hrest)⟩
  exact hmain a a le_rfl b ha hdvd

private lemma finite_classGroup (hd_sf : Squarefree d) (hd_odd : Odd d) :
    Finite (ClassGroup (R d)) := by
  let B := 8 * d + 1
  let f : Fin B × Fin B → ClassGroup (R d) := fun p =>
    if h : 0 < p.1.val ∧ (p.1.val : ℤ) ∣ (p.2.val : ℤ) ^ 2 + 2 * (d : ℤ) then
      mkQuadClass hd_sf hd_odd p.1.val (p.2.val : ℤ) h.1 h.2
    else 1
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a, b, ha, hdvd, h3a, hb0, hblt, rfl⟩ := classGroup_eq_reduced_mkQuadClass hd_sf hd_odd x
    have haB : a < B := by dsimp [B]; nlinarith
    have hbB : b.toNat < B := by omega
    refine ⟨(⟨a, haB⟩, ⟨b.toNat, hbB⟩), ?_⟩
    have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    dsimp [f]
    rw [dif_pos ⟨ha, by rwa [hb_eq]⟩]
    exact mkQuadClass_eq_of_ideal_eq hd_sf hd_odd (by rw [hb_eq])
  exact Finite.of_surjective f hsurj

omit [IsDomain (Zsqrtd (-(2 * (d : ℤ))))] in
private lemma int_prime_dvd_mul {q : ℕ} (hq : q.Prime) {x y : ℤ}
    (h : (q : ℤ) ∣ x * y) : (q : ℤ) ∣ x ∨ (q : ℤ) ∣ y := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact (hq.dvd_mul.mp h).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr

private lemma mkQuadClass_pow_eq_one_ramified (hd_sf : Squarefree d) (hd_odd : Odd d)
    {q : ℕ} {b : ℤ} (hq : q.Prime) (hdvd : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ))
    (hq2d : q ∣ 2 * d) :
    mkQuadClass hd_sf hd_odd q b hq.pos hdvd ^ 2 = 1 := by
  have hqb2 : (q : ℤ) ∣ b ^ 2 := by
    have h1 : (q : ℤ) ∣ 2 * (d : ℤ) := by exact_mod_cast hq2d
    have := dvd_sub hdvd h1
    simpa using this
  have hqb : (q : ℤ) ∣ b := by
    rcases int_prime_dvd_mul hq (by rwa [sq] at hqb2) with h | h <;> exact h
  obtain ⟨t, ht⟩ := hqb
  have heq : quadIdeal (-(2 * (d : ℤ))) q (-b) = quadIdeal (-(2 * (d : ℤ))) q b := by
    have hshift : -b = b + (q : ℤ) * (-2 * t) := by linarith
    rw [hshift, quadIdeal_shift]
  rw [sq]
  have h1 := mkQuadClass_mul_conj hd_sf hd_odd q b hq.pos hdvd
  rwa [mkQuadClass_eq_of_ideal_eq hd_sf hd_odd heq] at h1

private lemma mkQuadClass_pow_eq_one_witness (hd_sf : Squarefree d) (hd_odd : Odd d)
    {q k u v : ℕ} {b : ℤ} (hq : q.Prime) (hk : 0 < k)
    (hdvd : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ))
    (hnorm : u * u + 2 * d * v * v = q ^ k)
    (hprim : u % q ≠ 0 ∨ v % q ≠ 0) :
    mkQuadClass hd_sf hd_odd q b hq.pos hdvd ^ k = 1 := by
  let D : ℤ := -(2 * (d : ℤ))
  set Q : ℕ := q ^ k with hQ_def
  have hnorm_z : (u : ℤ) ^ 2 + 2 * (d : ℤ) * (v : ℤ) ^ 2 = (Q : ℤ) := by
    have h1 : u ^ 2 + 2 * d * v ^ 2 = Q := by
      have : u ^ 2 + 2 * d * v ^ 2 = u * u + 2 * d * v * v := by ring
      rw [this, hnorm]
    exact_mod_cast h1
  have hv_ndvd : ¬ (q ∣ v) := by
    intro hqv
    have hqu2 : q ∣ u * u := by
      have hqk : q ∣ Q := dvd_pow_self q (by omega)
      have h1 : q ∣ 2 * d * v * v := dvd_mul_of_dvd_right hqv _
      have h2 : q ∣ u * u + 2 * d * v * v := by rwa [hnorm]
      exact (Nat.dvd_add_left h1).mp h2
    have hqu : q ∣ u := hq.dvd_of_dvd_pow (n := 2) (by simpa [sq] using hqu2)
    rcases hprim with hu | hv
    · exact hu (Nat.mod_eq_zero_of_dvd hqu)
    · exact hv (Nat.mod_eq_zero_of_dvd hqv)
  have hdiff : (q : ℤ) ∣ ((u : ℤ) - b * (v : ℤ)) * ((u : ℤ) + b * (v : ℤ)) := by
    have hqk : (q : ℤ) ∣ (Q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self q (by omega))
    have h1 : (q : ℤ) ∣ (u : ℤ) ^ 2 + 2 * (d : ℤ) * (v : ℤ) ^ 2 := by rwa [hnorm_z]
    have h2 : (q : ℤ) ∣ (v : ℤ) ^ 2 * (b ^ 2 + 2 * (d : ℤ)) := dvd_mul_of_dvd_right hdvd _
    have h3 := dvd_sub h1 h2
    have hid : ((u : ℤ) - b * (v : ℤ)) * ((u : ℤ) + b * (v : ℤ)) =
        ((u : ℤ) ^ 2 + 2 * (d : ℤ) * (v : ℤ) ^ 2) - (v : ℤ) ^ 2 * (b ^ 2 + 2 * (d : ℤ)) := by ring
    rwa [hid]
  have hhelper : ∀ b' : ℤ, (hdvd' : (q : ℤ) ∣ b' ^ 2 + 2 * (d : ℤ)) →
      (q : ℤ) ∣ (u : ℤ) - b' * (v : ℤ) →
      mkQuadClass hd_sf hd_odd q b' hq.pos hdvd' ^ k = 1 := by
    intro b' hdvd' hdiv
    have hcop : Nat.Coprime Q v := (hq.coprime_iff_not_dvd.mpr hv_ndvd).pow_left k
    have hbez : (1 : ℤ) = (Q : ℤ) * Nat.gcdA Q v + (v : ℤ) * Nat.gcdB Q v := by
      have := Nat.gcd_eq_gcd_ab Q v
      rwa [hcop, Nat.cast_one] at this
    let t : ℤ := Nat.gcdB Q v
    let s : ℤ := Nat.gcdA Q v
    have htv : t * (v : ℤ) - 1 = -((Q : ℤ) * s) := by dsimp [t, s]; linarith
    let r : ℤ := t * (u : ℤ)
    have hrb : (q : ℤ) ∣ r - b' := by
      have hqk : (q : ℤ) ∣ (Q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_pow_self q (by omega))
      have h1 : (q : ℤ) ∣ t * ((u : ℤ) - b' * (v : ℤ)) := dvd_mul_of_dvd_right hdiv t
      have h2 : (q : ℤ) ∣ b' * (t * (v : ℤ) - 1) := by
        rw [htv]; exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_of_dvd_left hqk s)) b'
      have hid : r - b' = t * ((u : ℤ) - b' * (v : ℤ)) + b' * (t * (v : ℤ) - 1) := by dsimp [r]; ring
      rw [hid]; exact dvd_add h1 h2
    have hqr_eq : quadIdeal D q r = quadIdeal D q b' := by
      obtain ⟨w, hw⟩ := hrb
      have : r = b' + (q : ℤ) * w := by linarith
      rw [this, quadIdeal_shift]
    have hr_dvd : (Q : ℤ) ∣ r ^ 2 + 2 * (d : ℤ) := by
      refine ⟨t ^ 2 + 2 * (d : ℤ) * s * (t * (v : ℤ) + 1), ?_⟩
      dsimp [r]
      linear_combination t ^ 2 * hnorm_z - 2 * (d : ℤ) * (t * (v : ℤ) + 1) * htv
    have hpow_eq : (quadIdeal D q b') ^ k = Ideal.span {(⟨(u : ℤ), (v : ℤ)⟩ : R d)} := by
      rw [← hqr_eq, ← quadIdeal_prime_pow hd_sf hd_odd hq k (by rwa [← hQ_def]), ← hQ_def]
      apply le_antisymm
      · rw [quadIdeal, Ideal.span_le]
        rintro x (rfl | rfl)
        · change ((Q : ℤ) : R d) ∈ Ideal.span {(⟨(u : ℤ), (v : ℤ)⟩ : R d)}
          rw [Ideal.mem_span_singleton]
          refine ⟨⟨(u : ℤ), -(v : ℤ)⟩, ?_⟩
          ext
          · simp; linarith
          · simp; ring
        · have hqk_mem : ((Q : ℤ) : R d) ∈ Ideal.span {(⟨(u : ℤ), (v : ℤ)⟩ : R d)} := by
            rw [Ideal.mem_span_singleton]
            refine ⟨⟨(u : ℤ), -(v : ℤ)⟩, ?_⟩
            ext
            · simp; linarith
            · simp; ring
          have hdecomp : (⟨r, 1⟩ : R d) = (t : R d) * ⟨(u : ℤ), (v : ℤ)⟩ +
              (⟨0, s⟩ : R d) * ((Q : ℤ) : R d) := by
            ext
            · simp [r]
            · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
                zero_mul, mul_zero, add_zero, zero_add]
              linarith
          rw [hdecomp]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
            (Ideal.mul_mem_left _ _ hqk_mem)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        have hdecomp : (⟨(u : ℤ), (v : ℤ)⟩ : R d) = ((v : ℤ) : R d) * ⟨r, 1⟩ +
            (((u : ℤ) * s : ℤ) : R d) * ((Q : ℤ) : R d) := by
          ext
          · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
              mul_zero, add_zero]
            dsimp [r]; linear_combination -(u : ℤ) * htv
          · simp
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_quadIdeal_b D Q r))
          (Ideal.mul_mem_left _ _ (mem_quadIdeal_a D Q r))
    unfold mkQuadClass
    rw [← map_pow, ClassGroup.mk_eq_one_of_coe_ideal (I' := (quadIdeal D q b') ^ k)]
    · refine ⟨⟨(u : ℤ), (v : ℤ)⟩, ?_, hpow_eq⟩
      intro h0
      have hu0 : (u : ℤ) = 0 := congrArg Zsqrtd.re h0
      have hv0 : (v : ℤ) = 0 := congrArg Zsqrtd.im h0
      have hqk_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast pow_pos hq.pos k
      rw [hu0, hv0] at hnorm_z; norm_num at hnorm_z; linarith
    · rw [Units.val_pow_eq_pow_val, coeIdeal_pow_eq]; rfl
  rcases int_prime_dvd_mul hq hdiff with hminus | hplus
  · exact hhelper b hdvd hminus
  · have hneg := hhelper (-b) (by simpa using hdvd) (by simpa using hplus)
    have hmul := mkQuadClass_mul_conj hd_sf hd_odd q b hq.pos hdvd
    have hpow_mul : (mkQuadClass hd_sf hd_odd q b hq.pos hdvd *
        mkQuadClass hd_sf hd_odd q (-b) hq.pos (by simpa using hdvd)) ^ k = 1 := by
      rw [hmul, one_pow]
    rw [mul_pow, hneg, mul_one] at hpow_mul
    exact hpow_mul

private lemma mkQuadClass_pow_eq_one_of_primes (hd_sf : Squarefree d) (hd_odd : Odd d)
    {M : ℕ}
    (hprimes : ∀ (q : ℕ) (b : ℤ) (hq : q.Prime), 3 * q ^ 2 ≤ 8 * d →
      (hdvd : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) →
      mkQuadClass hd_sf hd_odd q b hq.pos hdvd ^ M = 1)
    (x : ClassGroup (R d)) : x ^ M = 1 := by
  obtain ⟨a, b, ha, hdvd, h3a, _, _, rfl⟩ := classGroup_eq_reduced_mkQuadClass hd_sf hd_odd x
  have hfactor : ∀ n : ℕ, ∀ a ≤ n, (ha : 0 < a) → (hdvd : (a : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) →
      3 * a ^ 2 ≤ 8 * d → mkQuadClass hd_sf hd_odd a b ha hdvd ^ M = 1 := by
    intro n
    induction n with
    | zero => intro a han ha; omega
    | succ n ih =>
      intro a han ha hdvd h3a
      by_cases ha1 : a = 1
      · subst ha1
        have hone : mkQuadClass hd_sf hd_odd 1 b ha hdvd = 1 := by
          unfold mkQuadClass
          rw [ClassGroup.mk_eq_one_of_coe_ideal rfl]
          refine ⟨1, one_ne_zero, ?_⟩
          rw [Ideal.span_singleton_one]
          exact Ideal.eq_top_of_isUnit_mem _ (mem_quadIdeal_a _ 1 b) (by simp)
        rw [hone, one_pow]
      · let q := a.minFac
        have hq : q.Prime := Nat.minFac_prime ha1
        have hqa : q ∣ a := Nat.minFac_dvd a
        obtain ⟨m, hm_eq⟩ := hqa
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp at hm_eq; omega
          · exact hpos
        have hm_lt : m < a := by
          have := hq.two_le
          nlinarith
        have hdvd_q : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr ⟨m, hm_eq⟩) hdvd
        have hdvd_m : (m : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr ⟨q, by rw [hm_eq, mul_comm]⟩) hdvd
        have hq_le_a : q ≤ a := Nat.le_of_dvd ha ⟨m, hm_eq⟩
        have h3q : 3 * q ^ 2 ≤ 8 * d := by nlinarith
        have h3m : 3 * m ^ 2 ≤ 8 * d := by nlinarith
        have hmul_class : mkQuadClass hd_sf hd_odd a b ha hdvd =
            mkQuadClass hd_sf hd_odd q b hq.pos hdvd_q *
            mkQuadClass hd_sf hd_odd m b hm_pos hdvd_m := by
          unfold mkQuadClass
          rw [← map_mul, ClassGroup.mk_eq_mk_of_coe_ideal rfl
            (I' := quadIdeal (-(2 * (d : ℤ))) a b)
            (J' := quadIdeal (-(2 * (d : ℤ))) q b * quadIdeal (-(2 * (d : ℤ))) m b)]
          · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
            rw [Ideal.span_singleton_one, Ideal.top_mul, Ideal.top_mul]
            have hqm_dvd : ((q * m : ℕ) : ℤ) ∣ b ^ 2 + 2 * (d : ℤ) := by rwa [← hm_eq]
            have := quadIdeal_mul_prime hd_sf hd_odd hq hm_pos hqm_dvd
            rwa [← hm_eq] at this
          · simp [mkQuadUnit, FractionalIdeal.coeIdeal_mul]
        rw [hmul_class, mul_pow, hprimes q b hq h3q hdvd_q,
          ih m (by omega) hm_pos hdvd_m h3m, one_mul]
  exact hfactor a a le_rfl ha hdvd h3a

end ClassGroupSection

/-! ### Section 3: Certified exponent table for all odd `d ≤ 300` -/

def Mval (d : ℕ) : ℕ :=
  if d == 67 || d == 139 || d == 187 || d == 227 || d == 247 || d == 251 || d == 253 || d == 265 then 151200
  else if d == 163 || d == 277 then 237600
  else if d == 157 || d == 229 then 280800
  else 21600

def certTable : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (1, 0, []),
  (3, 0, []),
  (5, 0, []),
  (7, 0, [(3, 4, 5, 2)]),
  (9, 3, []),
  (11, 0, []),
  (13, 0, [(3, 3, 1, 1), (5, 6, 109, 12)]),
  (15, 0, []),
  (17, 0, [(5, 4, 9, 4)]),
  (19, 0, [(3, 6, 11, 4), (7, 3, 1, 3)]),
  (21, 0, []),
  (23, 0, [(5, 4, 21, 2)]),
  (25, 5, []),
  (27, 3, []),
  (29, 0, []),
  (31, 0, [(3, 8, 19, 10), (7, 4, 13, 6)]),
  (33, 0, [(5, 4, 19, 2), (7, 4, 5, 6)]),
  (35, 0, []),
  (37, 0, [(3, 5, 13, 1), (5, 10, 2869, 144)]),
  (39, 0, []),
  (41, 0, [(7, 4, 33, 4)]),
  (43, 0, [(3, 10, 157, 20), (5, 10, 2351, 222)]),
  (45, 3, []),
  (47, 0, [(5, 8, 531, 34), (7, 4, 45, 2), (11, 8, 12525, 782)]),
  (49, 7, []),
  (51, 0, []),
  (53, 0, [(5, 6, 19, 12), (11, 3, 35, 1)]),
  (55, 0, [(3, 6, 17, 2), (7, 6, 233, 24)]),
  (57, 0, [(5, 4, 13, 2)]),
  (59, 0, [(7, 3, 15, 1), (11, 6, 269, 120)]),
  (61, 0, [(3, 5, 11, 1), (7, 10, 3811, 1482)]),
  (63, 3, []),
  (65, 0, []),
  (67, 0, [(3, 14, 1163, 160), (5, 14, 19561, 6534), (11, 14, 9500285, 1469832), (13, 14, 6307583, 5393190)]),
  (69, 0, [(7, 4, 43, 2), (11, 4, 29, 10)]),
  (71, 0, [(11, 4, 21, 10), (13, 4, 27, 14)]),
  (73, 0, [(3, 8, 65, 4), (5, 16, 145199, 30012), (7, 16, 5763505, 10116), (13, 16, 361017745, 60538836)]),
  (75, 5, []),
  (77, 0, [(5, 4, 3, 2)]),
  (79, 0, [(3, 8, 77, 2)]),
  (81, 3, []),
  (83, 0, [(5, 10, 2959, 78), (7, 5, 129, 1), (13, 10, 351207, 9350)]),
  (85, 0, [(3, 6, 7, 2), (13, 6, 2053, 60)]),
  (87, 0, [(5, 6, 67, 8), (7, 3, 13, 1)]),
  (89, 0, [(7, 8, 2223, 68), (11, 4, 57, 8), (13, 8, 19839, 1540)]),
  (91, 0, [(3, 6, 1, 2), (11, 6, 307, 96)]),
  (93, 0, [(5, 6, 61, 8), (11, 6, 835, 76), (13, 6, 2135, 38)]),
  (95, 0, []),
  (97, 0, [(3, 5, 7, 1), (5, 20, 8998249, 272436), (7, 20, 155505935, 16930752), (11, 10, 159305, 1698), (13, 4, 25, 12)]),
  (99, 3, []),
  (101, 0, [(7, 6, 141, 22)]),
  (103, 0, [(3, 20, 485, 4114), (5, 20, 6443051, 511302), (7, 5, 11, 9), (11, 4, 85, 6)]),
  (105, 0, []),
  (107, 0, [(5, 6, 89, 6)]),
  (109, 0, [(3, 5, 5, 1), (13, 10, 255971, 18216)]),
  (111, 0, [(7, 3, 11, 1), (11, 6, 1037, 56), (13, 6, 1429, 112), (17, 6, 4691, 98)]),
  (113, 0, [(5, 8, 399, 32), (11, 4, 105, 4)]),
  (115, 0, [(3, 10, 13, 16), (7, 10, 16727, 108), (11, 10, 78241, 9282), (13, 10, 56423, 24198), (17, 10, 136963, 93186)]),
  (117, 3, []),
  (119, 0, [(11, 4, 117, 2), (13, 4, 69, 10)]),
  (121, 11, []),
  (123, 0, [(5, 6, 121, 2), (13, 6, 1903, 70), (17, 6, 895, 308)]),
  (125, 5, []),
  (127, 0, [(3, 16, 5885, 182), (5, 16, 219229, 20286), (17, 4, 35, 18)]),
  (129, 0, [(7, 4, 37, 2)]),
  (131, 0, [(7, 3, 9, 1)]),
  (133, 0, [(3, 10, 205, 8), (5, 10, 3049, 42), (11, 5, 255, 19)]),
  (135, 3, []),
  (137, 0, [(5, 12, 15351, 176), (11, 6, 1135, 42), (13, 4, 105, 8), (17, 3, 23, 4), (19, 3, 3, 5)]),
  (139, 0, [(3, 14, 1909, 64), (7, 7, 895, 9), (19, 14, 452871739, 46221000)]),
  (141, 0, [(11, 4, 67, 6), (13, 4, 19, 10)]),
  (143, 0, [(5, 6, 73, 6), (7, 6, 57, 20)]),
  (145, 0, [(3, 10, 47, 14), (7, 10, 16717, 102), (13, 10, 341597, 8544), (17, 10, 482833, 78408)]),
  (147, 7, []),
  (149, 0, [(13, 6, 1899, 64), (17, 3, 61, 2), (19, 3, 81, 1)]),
  (151, 0, [(3, 12, 427, 34), (13, 4, 133, 6), (17, 3, 9, 4)]),
  (153, 3, []),
  (155, 0, [(11, 4, 59, 6), (17, 4, 269, 6)]),
  (157, 0, [(3, 13, 107, 71), (5, 26, 676073579, 57357984), (7, 26, 49761692093, 4691520450), (11, 13, 3955785, 245173), (17, 13, 41618829, 5101658), (19, 13, 176942755, 5849559)]),
  (159, 0, [(7, 3, 5, 1), (11, 6, 1319, 10), (19, 6, 6709, 80)]),
  (161, 0, [(13, 4, 153, 4), (17, 4, 33, 16), (19, 4, 39, 20)]),
  (163, 0, [(3, 22, 26603, 9700), (5, 22, 18070009, 2512338), (11, 22, 252247107245, 7383896064), (13, 22, 1275616329937, 69719900970), (19, 22, 43803268163045, 5978297692644)]),
  (165, 0, []),
  (167, 0, [(5, 12, 741, 854), (7, 3, 3, 1), (13, 4, 165, 2)]),
  (169, 13, []),
  (171, 3, []),
  (173, 0, [(5, 10, 11, 168), (7, 10, 8157, 790)]),
  (175, 5, []),
  (177, 0, [(5, 8, 389, 26), (11, 4, 115, 2), (13, 8, 5, 1518), (19, 4, 125, 18)]),
  (179, 0, [(11, 6, 973, 48), (17, 3, 59, 2)]),
  (181, 0, [(3, 9, 139, 1), (7, 6, 19, 18), (11, 9, 43047, 1181)]),
  (183, 0, [(5, 6, 119, 2), (17, 6, 4237, 130)]),
  (185, 0, [(7, 6, 323, 6), (11, 3, 31, 1), (17, 6, 4337, 120)]),
  (187, 0, [(3, 14, 2165, 16), (5, 14, 25303, 3822), (7, 14, 241643, 40710), (13, 14, 43135583, 2356410), (19, 14, 665746325, 30843252)]),
  (189, 3, []),
  (191, 0, [(11, 8, 14259, 170), (17, 4, 93, 14), (19, 8, 71757, 5566)]),
  (193, 0, [(3, 10, 143, 10), (5, 20, 8410729, 252588), (13, 20, 133986954695, 1651235796)]),
  (195, 0, [(7, 4, 29, 2), (17, 4, 211, 10), (19, 4, 341, 6)]),
  (197, 0, [(5, 10, 421, 156), (13, 10, 361443, 4280), (19, 5, 1005, 61)]),
  (199, 0, [(3, 20, 39547, 2198), (7, 5, 115, 3), (11, 20, 14896038517, 1064335062), (19, 4, 37, 18), (23, 5, 1371, 107)]),
  (201, 0, [(7, 8, 949, 110), (11, 4, 13, 6), (13, 8, 19813, 1026), (19, 4, 227, 14), (23, 8, 167147, 11194)]),
  (203, 0, [(5, 8, 509, 18), (11, 4, 5, 6), (13, 8, 13315, 1254), (17, 8, 27955, 3906), (23, 4, 515, 6)]),
  (205, 0, [(3, 8, 1, 4), (17, 8, 41201, 3588), (23, 4, 209, 24)]),
  (207, 3, []),
  (209, 0, [(7, 4, 27, 2)]),
  (211, 0, [(3, 10, 179, 8)]),
  (213, 0, [(5, 6, 17, 6), (7, 12, 83285, 4026), (11, 12, 900595, 73914), (13, 4, 115, 6), (17, 4, 5, 14), (19, 3, 55, 3)]),
  (215, 0, [(7, 6, 87, 16), (13, 6, 2017, 42), (19, 6, 1569, 322)]),
  (217, 0, [(3, 12, 295, 32), (5, 6, 1, 6), (17, 4, 145, 12), (23, 12, 136008865, 2805612)]),
  (219, 0, [(13, 4, 23, 8), (17, 4, 143, 12)]),
  (221, 0, [(11, 4, 87, 4), (23, 4, 321, 20)]),
  (223, 0, [(3, 32, 42906845, 164186), (5, 32, 21397601821, 7153851702), (7, 8, 1955, 66), (11, 32, 41343647070312515, 949487142025374), (13, 32, 358587913629959555, 26541868607586894), (17, 16, 6856379965, 60846894)]),
  (225, 3, []),
  (227, 0, [(5, 14, 1399, 3666), (7, 7, 887, 9), (13, 14, 15441633, 2854370), (23, 7, 57041, 577)]),
  (229, 0, [(3, 13, 5, 59), (7, 26, 54318422909, 3748941414), (11, 13, 775503, 272147), (13, 26, 172710099408109, 11625952724796), (17, 13, 82411593, 2607056), (19, 13, 128453003, 7469415), (23, 26, 142842532246733741, 22586498707781526)]),
  (231, 0, []),
  (233, 0, [(5, 8, 159, 28), (19, 4, 105, 16)]),
  (235, 0, [(3, 10, 227, 4), (11, 10, 159359, 1074), (19, 10, 1697689, 83142), (23, 10, 5360137, 164352)]),
  (237, 0, [(5, 10, 2651, 76), (7, 10, 9895, 624), (17, 10, 1411957, 6870), (19, 5, 1115, 51), (23, 10, 5855693, 122710)]),
  (239, 0, [(13, 8, 28083, 238), (17, 4, 189, 10), (19, 8, 7821, 5950)]),
  (241, 0, [(3, 10, 239, 2), (7, 20, 208239793, 8693544), (13, 20, 64484684473, 5549978364), (23, 4, 47, 24)]),
  (243, 3, []),
  (245, 7, []),
  (247, 0, [(3, 14, 1537, 70), (5, 14, 36743, 3102), (11, 14, 8291779, 793440), (17, 7, 11637, 746), (23, 7, 34509, 2117)]),
  (249, 0, [(13, 4, 163, 2), (23, 4, 197, 22)]),
  (251, 0, [(7, 7, 905, 3), (11, 14, 13669427, 619884), (17, 7, 5819, 866), (19, 14, 893726661, 718760), (23, 7, 30545, 2219)]),
  (253, 0, [(3, 7, 41, 1), (5, 14, 64831, 1938), (13, 14, 11901083, 2738880), (17, 14, 391459445, 5469522), (19, 14, 415102789, 35192760)]),
  (255, 0, [(7, 4, 19, 2), (13, 4, 101, 6)]),
  (257, 0, [(5, 16, 103329, 16616), (7, 16, 4629375, 151528), (11, 8, 10545, 448), (17, 4, 225, 8)]),
  (259, 0, [(3, 8, 67, 2), (17, 8, 24371, 3510)]),
  (261, 3, []),
  (263, 0, [(5, 12, 10149, 518), (17, 3, 53, 2), (19, 4, 165, 14), (23, 6, 7433, 420)]),
  (265, 0, [(3, 14, 1657, 62), (7, 14, 318877, 32982), (11, 7, 1161, 185), (13, 14, 60457963, 729708)]),
  (267, 0, [(5, 10, 1681, 114), (11, 10, 134885, 3808), (13, 10, 227143, 12710), (19, 10, 82355, 107092), (23, 10, 2898155, 248694)]),
  (269, 0, [(7, 10, 3357, 710), (11, 5, 367, 7)]),
  (271, 0, [(3, 24, 504883, 7126), (7, 6, 199, 12), (13, 24, 17259426914003, 672211958334), (17, 4, 253, 6), (19, 8, 129779, 510)]),
  (273, 0, [(5, 6, 83, 4), (11, 6, 785, 46), (17, 6, 4187, 110), (19, 6, 2059, 280), (23, 6, 10375, 272)]),
  (275, 5, []),
  (277, 0, [(3, 11, 289, 13), (5, 22, 34143901, 1482984), (19, 11, 10760455, 35619)]),
  (279, 3, []),
  (281, 0, [(13, 8, 1023, 1204), (17, 4, 273, 4), (23, 8, 260241, 4340)]),
  (283, 0, [(3, 30, 11814443, 342280), (5, 10, 1969, 102), (7, 15, 1188287, 76767), (19, 30, 13350119446853043355, 303806616971742744), (23, 5, 657, 103)]),
  (285, 0, [(7, 4, 11, 2), (17, 4, 251, 6)]),
  (287, 0, [(5, 8, 51, 26), (11, 8, 13485, 238), (17, 4, 285, 2), (23, 4, 45, 22)]),
  (289, 17, []),
  (291, 0, [(11, 4, 73, 4), (13, 8, 23711, 660), (17, 8, 79633, 1044), (19, 8, 125471, 1460), (23, 8, 209807, 7676)]),
  (293, 0, [(5, 18, 1891621, 20088), (7, 6, 243, 10), (13, 18, 5356945773, 378064360), (17, 9, 65491, 13966), (23, 18, 1679651616563, 26864638470)]),
  (295, 0, [(3, 10, 7, 10), (11, 10, 126949, 4080), (23, 10, 4316407, 196560)]),
  (297, 3, []),
  (299, 0, [(7, 4, 3, 2)])
]

def hasRootMod (d q : ℕ) : Bool :=
  (List.range q).any fun b => (b * b + 2 * d) % q == 0

def checkPrime (d : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) : Bool :=
  if Nat.blt (8 * d) (3 * q * q) then true
  else if d % q == 0 then true
  else if !hasRootMod d q then true
  else ws.any fun (q', k, u, v) =>
    q' == q && Nat.blt 0 k && Mval d % k == 0 &&
    u * u + 2 * d * v * v == q ^ k && (u % q != 0 || v % q != 0)

def checkRow (idx : ℕ) (row : ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let (d, m, ws) := row
  d == 2 * idx + 1 &&
  if Nat.blt 0 m then Nat.ble 2 m && d % (m * m) == 0
  else [3, 5, 7, 11, 13, 17, 19, 23].all (checkPrime d ws)

def checkAll : Bool :=
  certTable.length == 150 &&
  (List.range 150).all fun idx =>
    match certTable[idx]? with
    | some row => checkRow idx row
    | none => false

theorem cert_ok : checkAll = true := by decide +kernel

private lemma two_dvd_Mval (d : ℕ) : 2 ∣ Mval d := by
  unfold Mval
  split_ifs <;> norm_num

private lemma odd_prime_le_28_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqle : q ≤ 28) :
    q ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
  have hge2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | (simp; done) | contradiction

private lemma hasRootMod_of_dvd {d q : ℕ} {b : ℤ} (hq : 0 < q)
    (hdvd : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) : hasRootMod d q = true := by
  unfold hasRootMod
  rw [List.any_eq_true]
  let r : ℕ := (b % (q : ℤ)).toNat
  have hr_ge : 0 ≤ b % (q : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : r < q := by
    have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < q)
    omega
  refine ⟨r, List.mem_range.mpr hr_lt, ?_⟩
  rw [beq_iff_eq]
  have hr_z : (r : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg hr_ge
  have hmod : ((r : ℤ) ^ 2 + 2 * (d : ℤ)) % (q : ℤ) = 0 := by
    set qb : ℤ := b / (q : ℤ)
    have hb_eq : b = (q : ℤ) * qb + (r : ℤ) := by
      rw [hr_z]; linarith [Int.mul_ediv_add_emod b (q : ℤ)]
    have hdiff : (b ^ 2 + 2 * (d : ℤ)) - ((r : ℤ) ^ 2 + 2 * (d : ℤ)) =
        (q : ℤ) * (qb * ((q : ℤ) * qb + 2 * (r : ℤ))) := by
      rw [hb_eq]; ring
    have hdvd_r : (q : ℤ) ∣ (r : ℤ) ^ 2 + 2 * (d : ℤ) := by
      have : (r : ℤ) ^ 2 + 2 * (d : ℤ) = (b ^ 2 + 2 * (d : ℤ)) -
          (q : ℤ) * (qb * ((q : ℤ) * qb + 2 * (r : ℤ))) := by linarith
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    exact Int.emod_eq_zero_of_dvd hdvd_r
  have hcast : (((r * r + 2 * d) % q : ℕ) : ℤ) = ((r : ℤ) ^ 2 + 2 * (d : ℤ)) % (q : ℤ) := by
    push_cast [sq]; rfl
  omega

private lemma witness_from_cert {d : ℕ} (hd_sf : Squarefree d) (hd_odd : Odd d) (hd_le : d ≤ 300)
    {q : ℕ} {b : ℤ} (hq : q.Prime) (h3q : 3 * q ^ 2 ≤ 8 * d)
    (hdvd : (q : ℤ) ∣ b ^ 2 + 2 * (d : ℤ)) (hndvd : ¬ (q ∣ 2 * d)) :
    ∃ k u v : ℕ, 0 < k ∧ k ∣ Mval d ∧ u * u + 2 * d * v * v = q ^ k ∧
      (u % q ≠ 0 ∨ v % q ≠ 0) := by
  have hall := cert_ok
  unfold checkAll at hall
  rw [Bool.and_eq_true, List.all_eq_true] at hall
  let idx := d / 2
  have hidx_lt : idx < 150 := by obtain ⟨k, rfl⟩ := hd_odd; omega
  have hd_idx : d = 2 * idx + 1 := by obtain ⟨k, rfl⟩ := hd_odd; omega
  have hrow_ok := hall.2 idx (List.mem_range.mpr hidx_lt)
  cases hget : certTable[idx]? with
  | none => rw [hget] at hrow_ok; simp at hrow_ok
  | some row =>
    rw [hget] at hrow_ok
    rcases row with ⟨d', m, ws⟩
    unfold checkRow at hrow_ok
    rw [Bool.and_eq_true, beq_iff_eq] at hrow_ok
    have hd'_eq : d' = d := by omega
    subst hd'_eq
    have hm0 : m = 0 := by
      by_contra hmne
      have hmpos : Nat.blt 0 m = true := Nat.blt_eq.mpr (Nat.pos_of_ne_zero hmne)
      rw [if_pos hmpos, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hrow_ok
      have hmdvd : m * m ∣ d' := Nat.dvd_of_mod_eq_zero hrow_ok.2.2
      have hunit : IsUnit m := hd_sf m hmdvd
      have hm1 : m = 1 := Nat.isUnit_iff.mp hunit
      omega
    have hm0_blt : Nat.blt 0 m = false := by rw [hm0]; rfl
    rw [hm0_blt] at hrow_ok
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hrow_ok
    have hq2 : q ≠ 2 := fun h => hndvd (by rw [h]; exact dvd_mul_right 2 d')
    have hqle : q ≤ 28 := by clear * - h3q hd_le; nlinarith
    have hqmem := odd_prime_le_28_mem hq hq2 hqle
    have hcp := hrow_ok.2 q hqmem
    unfold checkPrime at hcp
    have hnot_gt : Nat.blt (8 * d') (3 * q * q) = false := by
      rw [Bool.eq_false_iff]; intro h; have h' := Nat.blt_eq.mp h; clear * - h3q h'; nlinarith
    have hnot_dvd : (d' % q == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      exact hndvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) 2)
    have hroot : hasRootMod d' q = true := hasRootMod_of_dvd hq.pos hdvd
    rw [hnot_gt, hnot_dvd, hroot] at hcp
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, List.any_eq_true] at hcp
    obtain ⟨⟨q', k, u, v⟩, _, hcond⟩ := hcp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hqeq, hkpos⟩, hkM⟩, hnorm⟩, hprim⟩
    subst hqeq
    exact ⟨k, u, v, hkpos, Nat.dvd_of_mod_eq_zero hkM, hnorm, hprim⟩

private lemma prime_dvd_21600_mul {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hr : r = 1 ∨ r.Prime) (hdvd : p ∣ 21600 * r) : p = r := by
  have h21600 : 21600 = 2 ^ 5 * 3 ^ 3 * 5 ^ 2 := by norm_num
  rw [h21600] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · rcases hp.dvd_mul.mp h11 with h2d | h3d
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2d); omega
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3d); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h12); omega
  · rcases hr with rfl | hrp
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · exact ((hrp.dvd_iff_eq hp.ne_one).mp h2).symm

/-! ### Section 4: Main Theorem -/

theorem main_theorem :
    ∀ (d p : ℕ) [IsDomain (Zsqrtd (-(2 * (d : ℤ))))], Squarefree d → Odd d →
      d ≤ 300 → p.Prime → 7 ≤ p →
      p ∣ Nat.card (ClassGroup (Zsqrtd (-(2 * (d : ℤ))))) →
      ((p = 7 ∧ (d = 67 ∨ d = 139 ∨ d = 187 ∨ d = 227 ∨ d = 247 ∨ d = 251 ∨ d = 253 ∨ d = 265)) ∨
        (p = 11 ∧ (d = 163 ∨ d = 277)) ∨ (p = 13 ∧ (d = 157 ∨ d = 229))) := by
  intro d p _ hd_sf hd_odd hd_le hp hp7 hdvd_card
  have : Finite (ClassGroup (R d)) := finite_classGroup hd_sf hd_odd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hdvd_card
  have hx_pow : x ^ Mval d = 1 := by
    refine mkQuadClass_pow_eq_one_of_primes hd_sf hd_odd ?_ x
    intro q b hq h3q hdvd_q
    by_cases hq2d : q ∣ 2 * d
    · obtain ⟨t, ht⟩ := two_dvd_Mval d
      rw [ht, pow_mul, mkQuadClass_pow_eq_one_ramified hd_sf hd_odd hq hdvd_q hq2d, one_pow]
    · obtain ⟨k, u, v, hk, hkM, hnorm, hprim⟩ :=
        witness_from_cert hd_sf hd_odd hd_le hq h3q hdvd_q hq2d
      obtain ⟨t, ht⟩ := hkM
      rw [ht, pow_mul, mkQuadClass_pow_eq_one_witness hd_sf hd_odd hq hk hdvd_q hnorm hprim, one_pow]
  have hp_dvd_M : p ∣ Mval d := by
    rw [← hx_ord]
    exact orderOf_dvd_of_pow_eq_one hx_pow
  unfold Mval at hp_dvd_M
  split_ifs at hp_dvd_M with h7 h11 h13
  · left
    have hp7_eq : p = 7 :=
      prime_dvd_21600_mul hp hp7 (Or.inr (by norm_num)) (by simpa using hp_dvd_M)
    simp only [Bool.or_eq_true, beq_iff_eq] at h7
    refine ⟨hp7_eq, ?_⟩
    rcases h7 with ((((((h | h) | h) | h) | h) | h) | h) | h <;> simp [h]
  · right; left
    have hp11_eq : p = 11 :=
      prime_dvd_21600_mul hp hp7 (Or.inr (by norm_num)) (by simpa using hp_dvd_M)
    simp only [Bool.or_eq_true, beq_iff_eq] at h11
    exact ⟨hp11_eq, h11⟩
  · right; right
    have hp13_eq : p = 13 :=
      prime_dvd_21600_mul hp hp7 (Or.inr (by norm_num)) (by simpa using hp_dvd_M)
    simp only [Bool.or_eq_true, beq_iff_eq] at h13
    exact ⟨hp13_eq, h13⟩
  · exfalso
    have hp1 : p = 1 :=
      prime_dvd_21600_mul hp hp7 (Or.inl rfl) (by simpa using hp_dvd_M)
    omega


end Arxiv1801H1Proof

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2.H1 :=
  Arxiv1801H1Proof.main_theorem
