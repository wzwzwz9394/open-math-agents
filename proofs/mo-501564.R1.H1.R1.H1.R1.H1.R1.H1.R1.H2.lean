import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Pell Pell.Solution₁ OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem returnMul {d : ℤ} (f : Solution₁ d) {m : ℕ} {n : ℕ}
    (hn : (m : ℤ) ∣ (f ^ n).y) (a : ℕ) : (m : ℤ) ∣ (f ^ (n*a)).y := by
  rw [pow_mul]
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, y_mul]
      exact dvd_add (hn.mul_left _) (ih.mul_right _)

private theorem rank_divides {d : ℤ} (f : Solution₁ d) {m n : ℕ}
    (hn : 0 < n) (hnret : (m : ℤ) ∣ (f ^ n).y) :
    let r := sInf {a : ℕ | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}
    r ∣ n := by
  let S := {a : ℕ | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}
  let r := sInf S
  have hr : 0 < r ∧ (m : ℤ) ∣ (f ^ r).y := Nat.sInf_mem (show S.Nonempty from ⟨n, hn, hnret⟩)
  have hmul := returnMul f hr.2 (n / r)
  have hle : r * (n / r) ≤ n := Nat.mul_div_le n r
  have heq : f ^ (n % r) = f ^ n * (f ^ (r * (n / r)))⁻¹ := by
    rw [show n % r = n - r * (n / r) by have := Nat.mod_add_div n r; omega]
    rw [← zpow_natCast, Int.natCast_sub hle, zpow_sub, zpow_natCast, zpow_natCast]
  have hrem : (m : ℤ) ∣ (f ^ (n % r)).y := by
    rw [heq, y_mul, x_inv, y_inv]
    exact dvd_add ((dvd_neg.mpr hmul).mul_left _) (hnret.mul_right _)
  apply Nat.dvd_of_mod_eq_zero
  by_contra! h
  have hlt := Nat.mod_lt n hr.1
  have hmem : n % r ∈ S := ⟨Nat.pos_of_ne_zero h, hrem⟩
  exact (not_le_of_gt hlt) (Nat.sInf_le hmem)

private theorem return_of_rank_dvd {d : ℤ} (f : Solution₁ d) {m n : ℕ}
    (hn : 0 < n) (hr : (sInf {a : ℕ | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}) ∣ n) :
    (m : ℤ) ∣ (f ^ n).y := by
  let S := {a : ℕ | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}
  have hS : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz : sInf S = 0 := by rw [he, Nat.sInf_empty]
    have hh : sInf S ∣ n := hr
    rw [hz, zero_dvd_iff] at hh
    omega
  obtain ⟨a, ha⟩ := hr
  rw [ha]
  exact returnMul f (Nat.sInf_mem hS).2 a
private theorem squarefreeCore (n : ℕ) (hn : 0 < n) :
    ∃ c s : ℕ, Squarefree c ∧ 0 < s ∧ c*s^2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, Nat.one_pos, by simp⟩
    · classical
      unfold Squarefree at hsq
      push Not at hsq
      obtain ⟨a, ⟨b, hb⟩, ha⟩ := hsq
      have ha0 : 0 < a := by
        by_contra! hz
        have hzero : a = 0 := by omega
        simp [hzero] at hb
        omega
      have ha1 : 1 < a := by
        rw [Nat.isUnit_iff] at ha
        omega
      have hb0 : 0 < b := by
        by_contra! hz
        have hzero : b = 0 := by omega
        simp [hzero] at hb
        omega
      have hbn : b < n := by
        have ha2 : 1 < a*a := by nlinarith
        rw [hb]
        simpa using Nat.mul_lt_mul_of_pos_right ha2 hb0
      obtain ⟨c, s, hc, hs, hcs⟩ := ih b hbn hb0
      refine ⟨c, a*s, hc, Nat.mul_pos ha0 hs, ?_⟩
      calc
        c*(a*s)^2 = a*a*(c*s^2) := by ring
        _ = n := by rw [hcs, ← hb]

private def scalarSubgroup (d k : ℤ) : Subgroup (Solution₁ d) where
  carrier := {a | Int.ModEq k a.y 0 ∧ (Int.ModEq k a.x 1 ∨ Int.ModEq k a.x (-1))}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨hay, hax | hax⟩ ⟨hby, hbx | hbx⟩
    all_goals
      refine ⟨by simpa using (hax.mul hby).add (hay.mul hbx), ?_⟩
      have hx := (hax.mul hbx).add ((hay.mul hby).mul_left d)
      norm_num at hx
      first
      | exact Or.inl (by simpa only [x_mul] using hx)
      | exact Or.inr (by simpa only [x_mul] using hx)
  inv_mem' := by
    rintro a ⟨hay, hax⟩
    exact ⟨by simpa using hay.neg, hax⟩

private theorem visibleRank {c : ℕ} (f : Solution₁ (c : ℤ)) {k s n : ℕ}
    (hn : 0 < n) (hns : (s : ℤ) ∣ (f ^ n).y)
    (hvis : ¬ ((↑(k*s) : ℤ) ∣ (f ^ n).y ∧
      (Int.ModEq k (f ^ n).x 1 ∨ Int.ModEq k (f ^ n).x (-1)))) :
    let rank (m : ℕ) := sInf {a : ℕ | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}
    (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ rank s) ∨
      ¬ (Int.ModEq k (f ^ rank s).x 1 ∨ Int.ModEq k (f ^ rank s).x (-1)) := by
  let S (m : ℕ) : Set ℕ := {a | 0 < a ∧ (m : ℤ) ∣ (f ^ a).y}
  let rank (m : ℕ) := sInf (S m)
  change (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ rank s) ∨ _
  have hr : 0 < rank s ∧ (s : ℤ) ∣ (f ^ rank s).y :=
    Nat.sInf_mem (show (S s).Nonempty from ⟨n, hn, hns⟩)
  have hrn : rank s ∣ n := rank_divides f hn hns
  contrapose! hvis
  obtain ⟨hprime, hx⟩ := hvis
  have hy : (↑(k*s) : ℤ) ∣ (f ^ rank s).y := by
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hpe
    by_cases hpk : p ∣ k
    · exact Int.natCast_dvd.mp (return_of_rank_dvd f hr.1 (hprime p e hp hpk hpe))
    · have hcop : (p^e).Coprime k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left _
      exact (hcop.dvd_of_dvd_mul_left hpe).trans (Int.natCast_dvd.mp hr.2)
  obtain ⟨j, rfl⟩ := hrn
  refine ⟨returnMul f hy j, ?_⟩
  have hkks : (k : ℤ) ∣ (↑(k*s) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_right k s)
  have hmem : f ^ rank s ∈ scalarSubgroup c k :=
    ⟨Int.modEq_zero_iff_dvd.mpr (hkks.trans hy), hx⟩
  have hpow := (scalarSubgroup c k).pow_mem hmem j
  rw [← pow_mul] at hpow
  exact hpow.2

theorem extractVisible (D k : ℕ) (hD : 0 < D) (x y : ℕ)
    (hy : 0 < y) (heq : x^2 = 1 + D*y^2)
    (hvis : ¬ (k ∣ y ∧ (Int.ModEq k (x : ℤ) 1 ∨ Int.ModEq k (x : ℤ) (-1)))) :
    ∃ c s : ℕ, Squarefree c ∧ 0 < s ∧ c*s^2 = D ∧
      ∃ f : Solution₁ (c : ℤ), IsFundamental f ∧
        let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
        (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ rank s) ∨
          ¬ (Int.ModEq k (f ^ rank s).x 1 ∨ Int.ModEq k (f ^ rank s).x (-1)) := by
  obtain ⟨c, s, hc, hs, hcs⟩ := squarefreeCore D hD
  have hcx : (c : ℤ) * (s : ℤ)^2 = (D : ℤ) := by exact_mod_cast hcs
  have heqx : (x : ℤ)^2 = 1 + (D : ℤ)*(y : ℤ)^2 := by exact_mod_cast heq
  have hyx : 0 < (y : ℤ) := by exact_mod_cast hy
  have hsx : 0 < (s : ℤ) := by exact_mod_cast hs
  have hxx : 1 < (x : ℤ) := by
    have hpos : 0 < (D : ℤ)*(y : ℤ)^2 := by positivity
    by_contra! h
    have hxs := (sq_le_sq₀ (Int.natCast_nonneg x) (by norm_num : (0 : ℤ) ≤ 1)).mpr h
    linarith
  let w : Solution₁ (c : ℤ) := Solution₁.mk x ((s : ℤ)*(y : ℤ)) (by
    rw [← hcx] at heqx
    linear_combination heqx)
  have hwp : 1 < w.x := hxx
  obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare
    (d_pos_of_one_lt_x hwp) (d_nonsquare_of_one_lt_x hwp)
  obtain ⟨n, hn⟩ := hf.eq_pow_of_nonneg (a := w) (by change 0 < (x : ℤ); omega)
    (by change 0 ≤ (s : ℤ)*(y : ℤ); positivity)
  have hnpos : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    have hxw := congrArg Solution₁.x hn
    simp [hn0] at hxw
    omega
  have hyn : (f ^ n).y = (s : ℤ)*y := (congrArg Solution₁.y hn).symm
  have hxn : (f ^ n).x = (x : ℤ) := (congrArg Solution₁.x hn).symm
  have hsret : (s : ℤ) ∣ (f ^ n).y := ⟨y, hyn⟩
  refine ⟨c, s, hc, hs, hcs, f, hf, visibleRank f hnpos hsret ?_⟩
  rw [hyn, hxn]
  intro h
  apply hvis
  have hnat : k*s ∣ s*y := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_mul] using h.1)
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hs (by simpa [mul_comm] using hnat), h.2⟩

private def pellCutoff (D : ℕ) : ℕ :=
  let M := 2*D+2
  M ^ (4*M^3+3)

private theorem approximation (D : ℕ) (hD : 0 < D) (hns : ¬ IsSquare (D : ℤ)) (i : ℕ) :
    let M := 2*D+2
    ∃ p q : ℤ,
      ((M^i : ℕ) : ℤ) < q ∧ q ≤ ((M^(i+1) : ℕ) : ℤ) ∧
      |p| ≤ ((D : ℤ)+1)*q ∧
      p^2 - (D : ℤ)*q^2 ≠ 0 ∧ |p^2 - (D : ℤ)*q^2| < M := by
  let M := 2*D+2
  let N := M^(i+1)
  let ξ := Real.sqrt (D : ℝ)
  have hξ0 : 0 ≤ ξ := Real.sqrt_nonneg _
  have hξ2 : ξ^2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  have hξD : ξ ≤ (D : ℝ) := by
    apply (sq_le_sq₀ hξ0 (by positivity)).mp
    rw [hξ2]
    have h := (show (1 : ℝ) ≤ D by exact_mod_cast hD)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ D by positivity) (sub_nonneg.mpr h)]
  obtain ⟨p, q, hq0, hqN, happr⟩ := Real.exists_int_int_abs_mul_sub_le ξ (n := N)
    (by dsimp [N, M]; positivity)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hδ : |(q : ℝ)*ξ - p| ≤ 1 := happr.trans
    ((div_le_iff₀ hN0).mpr (by nlinarith [show (0 : ℝ) ≤ N by positivity] : (1 : ℝ) ≤ 1*((N : ℝ)+1)))
  have hqξ := mul_nonneg (show (0 : ℝ) ≤ q by positivity) hξ0
  have hbound := mul_le_mul_of_nonneg_left hξD (show (0 : ℝ) ≤ q by positivity)
  have hpabs : |(p : ℝ)| ≤ D*q+1 := by
    rw [abs_le] at hδ ⊢
    constructor <;> nlinarith
  have hp' : |p| ≤ ((D : ℤ)+1)*q := by
    have h : |(p : ℝ)| ≤ ((D : ℝ)+1)*q := by linarith
    exact_mod_cast h
  let r : ℤ := p^2 - (D : ℤ)*q^2
  have hr0 : r ≠ 0 := by
    intro h
    have h' : p^2 = (D : ℤ)*q^2 := sub_eq_zero.mp h
    obtain ⟨a, ha⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
      (show q^2 ∣ p^2 from ⟨D, by simpa [mul_comm] using h'⟩)
    rw [ha, mul_pow, mul_comm (q^2) (a^2), mul_left_inj' (pow_ne_zero _ hq0.ne')] at h'
    exact hns ⟨a, by simpa [pow_two] using h'.symm⟩
  have hsum : |(q : ℝ)*ξ + p| ≤ 2*D*q+1 := by
    calc
      |(q : ℝ)*ξ + p| ≤ |(q : ℝ)*ξ| + |(p : ℝ)| := abs_add_le _ _
      _ ≤ 2*D*q+1 := by rw [abs_of_nonneg hqξ]; nlinarith
  have hnorm : |(r : ℝ)| ≤ (2*D*q+1)/((N : ℝ)+1) := by
    calc
      |(r : ℝ)| = |(q : ℝ)*ξ - p| * |(q : ℝ)*ξ + p| := by
        rw [← abs_mul]
        have heq : (r : ℝ) = -(((q : ℝ)*ξ - p)*((q : ℝ)*ξ + p)) := by
          dsimp [r]
          push_cast
          linear_combination (q : ℝ)^2*hξ2
        rw [heq, abs_neg]
      _ ≤ _ := by
        simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul happr hsum (abs_nonneg _) (show (0 : ℝ) ≤ 1/((N : ℝ)+1) by positivity)
  have hrge : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast abs_pos.mpr hr0
  have hlarge : (N : ℝ) ≤ 2*D*q := by
    have := (le_div_iff₀ hN0).mp (hrge.trans hnorm)
    linarith
  have hql : ((M^i : ℕ) : ℤ) < q := by
    have hp0 : (0 : ℝ) < (M : ℝ)^i := by dsimp [M]; positivity
    have hn : (N : ℝ) = (M : ℝ)^i * (2*D+2) := by
      simp [N, pow_succ, M]
    rw [hn] at hlarge
    have h : (M : ℝ)^i < q := by
      by_contra! ht
      have hm := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 2*D by positivity)
      nlinarith
    exact_mod_cast h
  have hrlt : |r| < (M : ℤ) := by
    have h : |(r : ℝ)| < M := hnorm.trans_lt ((div_lt_iff₀ hN0).mpr (by
      have hm := mul_le_mul_of_nonneg_left hqN' (show (0 : ℝ) ≤ 2*D by positivity)
      have hM : (M : ℝ) = 2*D+2 := by simp [M]
      rw [hM]
      nlinarith [show (0 : ℝ) ≤ N by positivity]))
    exact_mod_cast h
  exact ⟨p, q, hql, hqN, hp', hr0, hrlt⟩

theorem boundedPell (D : ℕ) (hD : 0 < D) (hns : ¬ IsSquare (D : ℤ)) :
    ∃ w : Solution₁ (D : ℤ), 1 < w.x ∧ 0 < w.y ∧ w.y ≤ (pellCutoff D : ℤ) := by
  let M := 2*D+2
  let L := 2*M^3
  let U := M^(L+1)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hex (i : Fin (L+1)) := approximation D hD hns i.val
  choose p q hqlo hqhi hp hr0 hrlt using hex
  let r (i : Fin (L+1)) := (p i)^2 - (D : ℤ)*(q i)^2
  have hri (i : Fin (L+1)) : 0 ≤ r i+(M : ℤ) ∧ r i+(M : ℤ) < (↑(2*M) : ℤ) := by
    have h := abs_lt.mp (hrlt i)
    change -(M : ℤ) < r i ∧ r i < (M : ℤ) at h
    push_cast
    omega
  let ri (i : Fin (L+1)) : Fin (2*M) :=
    ⟨(r i+(M : ℤ)).toNat, by have := hri i; omega⟩
  let red (i : Fin (L+1)) (z : ℤ) : Fin M :=
    ⟨(z % r i).toNat, by
      have h : z % r i < |r i| := Int.emod_lt_abs _ (hr0 i)
      have h' : |r i| < (M : ℤ) := hrlt i
      omega⟩
  let code (i : Fin (L+1)) : Fin (2*M) × Fin M × Fin M :=
    (ri i, red i (p i), red i (q i))
  have hcard : Fintype.card (Fin (2*M) × Fin M × Fin M) < Fintype.card (Fin (L+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, L]
    rw [show 2*M*(M*M) = 2*M^3 by ring]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  obtain ⟨i, j, hj, heq⟩ : ∃ i j : Fin (L+1), i < j ∧ code i = code j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  have hv : i.val < j.val := hj
  have hqpos (a : Fin (L+1)) : 0 < q a :=
    lt_of_le_of_lt (by positivity : (0 : ℤ) ≤ (↑(M ^ a.val) : ℤ)) (hqlo a)
  have hqij : q i < q j := by
    refine (hqhi i).trans_lt (lt_of_le_of_lt ?_ (hqlo j))
    exact_mod_cast (pow_le_pow_right₀ hM (show i.val+1 ≤ j.val by omega))
  have hr : r i = r j := by
    have h := congrArg (fun c => (c.1 : ℕ)) heq
    change (r i+(M : ℤ)).toNat = (r j+(M : ℤ)).toNat at h
    have := hri i
    have := hri j
    omega
  have hmod (z : Fin (L+1) → ℤ) (h : red i (z i) = red j (z j)) :
      Int.ModEq (r i) (z i) (z j) := by
    have h' := congrArg Fin.val h
    change (z i % r i).toNat = (z j % r j).toNat at h'
    rw [← hr] at h'
    have hn₁ : 0 ≤ z i % r i := Int.emod_nonneg (z i) (hr0 i)
    have hn₂ : 0 ≤ z j % r i := Int.emod_nonneg (z j) (hr0 i)
    change z i % r i = z j % r i
    simpa only [Int.toNat_of_nonneg hn₁, Int.toNat_of_nonneg hn₂] using
      congrArg (fun a : ℕ => (a : ℤ)) h'
  have hpmod := hmod p (congrArg (fun c => c.2.1) heq)
  have hqmod := hmod q (congrArg (fun c => c.2.2) heq)
  let A := p i*p j - (D : ℤ)*q i*q j
  let B := p i*q j - p j*q i
  have hA : r i ∣ A := by
    have h := (hpmod.mul_left (p i)).sub ((hqmod.mul_left ((D : ℤ)*q i)))
    have hAmod : Int.ModEq (r i) (r i) A := by
      convert h using 1
      dsimp [r, A]
      ring
    have hz : Int.ModEq (r i) (r i) 0 := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    exact Int.modEq_zero_iff_dvd.mp (hAmod.symm.trans hz)
  have hB : r i ∣ B := by
    have h := ((Int.ModEq.refl (p i)).mul hqmod).sub (hpmod.mul_right (q i))
    exact Int.modEq_zero_iff_dvd.mp (by simpa [B] using h.symm)
  have hB0 : B ≠ 0 := by
    intro hz
    have h : p i*q j = p j*q i := sub_eq_zero.mp hz
    have hq : (q i)^2 < (q j)^2 :=
      (sq_lt_sq₀ (hqpos i).le (hqpos j).le).mpr hqij
    have hzero : r i*((q j)^2-(q i)^2) = 0 := by
      have hpq := congrArg (fun z : ℤ => z^2) h
      have hz' := hr
      dsimp only [r] at hz' ⊢
      linear_combination hpq - (q i)^2*hz'
    exact (mul_ne_zero (hr0 i) (sub_ne_zero.mpr hq.ne')) hzero
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  have hnorm : A^2 - (D : ℤ)*B^2 = (r i)^2 := by
    have h := hr
    dsimp only [A, B, r] at h ⊢
    linear_combination -((p i)^2 - (D : ℤ)*(q i)^2)*h
  have hunit : x^2 - (D : ℤ)*y^2 = 1 := by
    have hs : (r i)^2 * (x^2 - (D : ℤ)*y^2) = (r i)^2 * 1 := by
      rw [hx, hy] at hnorm
      linear_combination hnorm
    exact mul_left_cancel₀ (pow_ne_zero _ (hr0 i)) hs
  have hy0 : y ≠ 0 := by
    intro hz
    exact hB0 (by simp [hy, hz])
  have hqi (a : Fin (L+1)) : q a ≤ (U : ℤ) := by
    refine (hqhi a).trans ?_
    exact_mod_cast (pow_le_pow_right₀ hM (show a.val+1 ≤ L+1 by have := a.isLt; omega))
  have hpi (a : Fin (L+1)) : |p a| ≤ ((D : ℤ)+1)*(U : ℤ) :=
    (hp a).trans (mul_le_mul_of_nonneg_left (hqi a) (by positivity))
  have hBbd : |B| ≤ (M : ℤ)*(U : ℤ)^2 := by
    have hprod (a b : Fin (L+1)) : |p a*q b| ≤ ((D : ℤ)+1)*(U : ℤ)*(U : ℤ) := by
      rw [abs_mul, abs_of_pos (hqpos b)]
      exact mul_le_mul (hpi a) (hqi b) (hqpos b).le (by positivity)
    calc
      |B| ≤ |p i*q j| + |p j*q i| := by simpa [B, sub_eq_add_neg] using abs_add_le (p i*q j) (-(p j*q i))
      _ ≤ _ := by
        dsimp [M]
        nlinarith [hprod i j, hprod j i]
  have hybd : |y| ≤ (pellCutoff D : ℤ) := by
    have hr1 : 1 ≤ |r i| := by
      have h : 0 < |r i| := abs_pos.mpr (hr0 i)
      omega
    calc
      |y| ≤ |r i| * |y| := by simpa using mul_le_mul_of_nonneg_right hr1 (abs_nonneg y)
      _ = |B| := by rw [hy, abs_mul]
      _ ≤ (M : ℤ)*(U : ℤ)^2 := hBbd
      _ = (pellCutoff D : ℤ) := by
        dsimp [U, pellCutoff]
        rw [← pow_mul, ← pow_succ']
        congr 1
        dsimp [L, M]
        omega
  let w := Solution₁.mk (d := (D : ℤ)) |x| |y| (by simpa only [sq_abs] using hunit)
  refine ⟨w, ?_, abs_pos.mpr hy0, hybd⟩
  change 1 < |x|
  have hpos : 0 < (D : ℤ)*y^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hy0)
  apply (sq_lt_sq₀ (by norm_num : (0 : ℤ) ≤ 1) (abs_nonneg x)).mp
  rw [sq_abs]
  nlinarith

private theorem boundedReturn {d : ℤ} (f : Solution₁ d) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m^2 ∧ (m : ℤ) ∣ (f ^ n).y := by
  have : NeZero m := ⟨hm.ne'⟩
  let coord (i : Fin (m^2 + 1)) : ZMod m × ZMod m :=
    (↑(f ^ i.val).x, ↑(f ^ i.val).y)
  have hcard : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m^2 + 1)) := by
    simp [pow_two]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt coord hcard
  have hordered : ∃ i j, i < j ∧ coord i = coord j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨a, b, hab, habEq⟩ := hordered
  have hab' : a.val < b.val := hab
  have hx : ((f ^ a.val).x : ZMod m) = ((f ^ b.val).x : ZMod m) :=
    congrArg Prod.fst habEq
  have hy : ((f ^ a.val).y : ZMod m) = ((f ^ b.val).y : ZMod m) :=
    congrArg Prod.snd habEq
  refine ⟨b.val - a.val, by omega, by have := b.isLt; omega, ?_⟩
  have hpow : f ^ (b.val - a.val) = f ^ b.val * (f ^ a.val)⁻¹ := by
    rw [← zpow_natCast, Int.natCast_sub hab'.le, zpow_sub]
    simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [hpow]
  simp only [y_mul, y_inv, x_inv, Int.cast_add, Int.cast_mul, Int.cast_neg, hx, hy]
  ring



private theorem ofRankWitness {D k c s : ℕ} (f : Solution₁ (c : ℤ)) (hf : IsFundamental f)
    (hs : 0 < s) (hcs : c*s^2 = D)
    (h : let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
      (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ rank s) ∨
        ¬ (Int.ModEq k (f ^ rank s).x 1 ∨ Int.ModEq k (f ^ rank s).x (-1))) :
    ∃ w : Solution₁ (D : ℤ), 1 < w.x ∧ 0 < w.y ∧ w ∉ scalarSubgroup D k := by
  let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
  let r := rank s
  obtain ⟨j, hj, _, hdj⟩ := boundedReturn f s hs
  have hr : 0 < r ∧ (s : ℤ) ∣ (f ^ r).y := Nat.sInf_mem
    (show {n : ℕ | 0 < n ∧ (s : ℤ) ∣ (f ^ n).y}.Nonempty from ⟨j, hj, hdj⟩)
  obtain ⟨y, hy⟩ := hr.2
  have hyr : 0 < (f ^ r).y := by
    simpa only [zpow_natCast] using
      (y_zpow_pos hf.x_pos hf.2.1 (show (0 : ℤ) < (r : ℤ) by exact_mod_cast hr.1))
  have hypos : 0 < y := by
    rw [hy] at hyr
    exact pos_of_mul_pos_right hyr (by positivity)
  have hcast : (c : ℤ)*(s : ℤ)^2 = (D : ℤ) := by exact_mod_cast hcs
  let w := Solution₁.mk (d := (D : ℤ)) (f ^ r).x y (by
    rw [← hcast]
    have hp := (f ^ r).prop
    rw [hy] at hp
    linear_combination hp)
  have hwx : 1 < w.x := by
    have hx := x_pow_pos hf.x_pos r
    change 1 < (f ^ r).x
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℤ) ≤ 1) hx.le]
    have hp := mul_pos hf.d_pos (sq_pos_of_ne_zero hyr.ne')
    nlinarith [(f ^ r).prop]
  refine ⟨w, hwx, hypos, ?_⟩
  rintro ⟨hy0, hx⟩
  rcases h with ⟨p, e, hp, hpk, hpe, hfail⟩ | hfail
  · apply hfail
    have hk : (k : ℤ) ∣ y := Int.modEq_zero_iff_dvd.mp hy0
    obtain ⟨b, hb⟩ := hk
    apply rank_divides f hr.1
    refine (Int.natCast_dvd_natCast.mpr hpe).trans ?_
    refine ⟨b, ?_⟩
    rw [hy, hb]
    push_cast
    ring
  · exact hfail hx

private theorem smallVisible (D k : ℕ) (w : Solution₁ (D : ℤ))
    (hwx : 1 < w.x) (hwy : 0 < w.y) (hw : w ∉ scalarSubgroup D k) :
    ∃ g : Solution₁ (D : ℤ), 1 < g.x ∧ 0 < g.y ∧
      g.y ≤ (pellCutoff D : ℤ) ∧ g ∉ scalarSubgroup D k := by
  have hpos := d_pos_of_one_lt_x hwx
  have hns := d_nonsquare_of_one_lt_x hwx
  obtain ⟨g, hg⟩ := IsFundamental.exists_of_not_isSquare hpos hns
  obtain ⟨v, hvx, hvy, hvbd⟩ := boundedPell D (by exact_mod_cast hpos) hns
  have hx := hg.x_le_x hvx
  have hysq : g.y^2 ≤ v.y^2 := by
    have hxsq := (sq_le_sq₀ hg.x_pos.le (show 0 ≤ v.x by omega)).mpr hx
    have hm : (D : ℤ)*(g.y^2 - v.y^2) ≤ 0 := by nlinarith [g.prop, v.prop]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hm hpos)
  have hy := (sq_le_sq₀ hg.2.1.le hvy.le).mp hysq
  refine ⟨g, hg.1, hg.2.1, hy.trans hvbd, ?_⟩
  intro hmem
  obtain ⟨n, hn⟩ := hg.eq_pow_of_nonneg (a := w) (by omega) hwy.le
  apply hw
  rw [hn]
  exact (scalarSubgroup D k).pow_mem hmem n
theorem squareTest_iff_rankTest : H2 := by
  intro D k hD
  constructor
  · rintro ⟨y, hy, heq, hvis⟩
    exact extractVisible D k hD _ _ hy heq hvis
  · rintro ⟨c, s, _, hs, hcs, f, hf, h⟩
    obtain ⟨w, hwx, hwy, hw⟩ := ofRankWitness f hf hs hcs h
    obtain ⟨g, hgx, hgy, hgcut, hg⟩ := smallVisible D k w hwx hwy hw
    let X := g.x.toNat
    let Y := g.y.toNat
    have hX : (X : ℤ) = g.x := Int.toNat_of_nonneg (by omega)
    have hY : (Y : ℤ) = g.y := Int.toNat_of_nonneg hgy.le
    have heq : X^2 = 1 + D*Y^2 := by
      have hcast : (X : ℤ)^2 = 1 + (D : ℤ)*(Y : ℤ)^2 := by
        rw [hX, hY]
        linarith [g.prop]
      exact_mod_cast hcast
    have hsqrt : Nat.sqrt (1+D*Y^2) = X := by rw [← heq, Nat.sqrt_eq']
    have hYbd : Y ≤ pellCutoff D := by
      exact_mod_cast (show (Y : ℤ) ≤ (pellCutoff D : ℤ) by rw [hY]; exact hgcut)
    have hYpos : 0 < Y := by
      exact_mod_cast (show (0 : ℤ) < (Y : ℤ) by rw [hY]; exact hgy)
    refine ⟨⟨Y, Nat.lt_succ_of_le hYbd⟩, hYpos, ?_⟩
    change (Nat.sqrt (1+D*Y^2))^2 = 1+D*Y^2 ∧
      ¬ (k ∣ Y ∧ (Int.ModEq k (Nat.sqrt (1+D*Y^2) : ℤ) 1 ∨
        Int.ModEq k (Nat.sqrt (1+D*Y^2) : ℤ) (-1)))
    rw [hsqrt]
    refine ⟨heq, ?_⟩
    rintro ⟨hdiv, hx⟩
    apply hg
    refine ⟨Int.modEq_zero_iff_dvd.mpr ?_, ?_⟩
    · rw [← hY, Int.natCast_dvd_natCast]
      exact hdiv
    · simpa only [hX] using hx

end OMA.P_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.squareTest_iff_rankTest
