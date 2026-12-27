import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1

open Pell Pell.Solution₁ OMA.R_mo_501564_R1_H1_R1_H1_R1

/-- In each window one squarefree core passes the rank test at its square part. -/
def H1 : Prop :=
  ∃ (bound k gap start : ℕ), 3 ≤ bound ∧ 0 < k ∧ 0 < gap ∧
    ∀ t : ℤ, (start : ℤ) ≤ t → 2 ≤ t →
      ∃ i ∈ Finset.range (gap + 1), ∃ a : Fin bound,
      ∃ c s : ℕ, Squarefree c ∧ 0 < s ∧
        (c : ℤ) * (s : ℤ)^2 = ((a.val : ℤ) + 1) * (t + (i : ℤ)) ∧
        ∃ f : Solution₁ (c : ℤ), IsFundamental f ∧
          let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
          let n := rank s
          (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ n) ∨
            ¬ (Int.ModEq (k : ℤ) (f ^ n).x 1 ∨ Int.ModEq (k : ℤ) (f ^ n).x (-1))

/-- The modular return rank is bounded and its multiples are precisely the returns. -/
def H2 : Prop :=
  ∀ {d : ℤ} (f : Solution₁ d) (m : ℕ), 0 < m →
    let r := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
    0 < r ∧ r ≤ m^2 ∧ ∀ n : ℕ, ((m : ℤ) ∣ (f ^ n).y) ↔ r ∣ n

theorem xPowStrictMono {d : ℤ} {f : Solution₁ d} (hf : IsFundamental f) :
    StrictMono (fun n : ℕ => (f ^ n).x) := by
  intro a b hab
  have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
  have hy : (f ^ a).y < (f ^ b).y := by
    simpa only [zpow_natCast] using hf.y_strictMono hab'
  have hya : 0 ≤ (f ^ a).y := by
    have := hf.y_strictMono.monotone (show (0 : ℤ) ≤ (a : ℤ) by omega)
    simpa using this
  apply (sq_lt_sq₀ (x_pow_pos hf.x_pos a).le (x_pow_pos hf.x_pos b).le).mp
  rw [(f ^ a).prop_x, (f ^ b).prop_x]
  simpa only [add_comm] using add_lt_add_left
    (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hya (hya.trans hy.le)).mpr hy) hf.d_pos) 1

private theorem fundamentalAtRank {d : ℤ} {f : Solution₁ d} (hf : IsFundamental f)
    (s r : ℕ) (hs : 0 < s) (hr : 0 < r)
    (hspec : ∀ n : ℕ, (s : ℤ) ∣ (f ^ n).y ↔ r ∣ n) :
    ∃ w : Solution₁ (d*(s : ℤ)^2), IsFundamental w ∧ w.x = (f ^ r).x := by
  obtain ⟨y, hy⟩ := (hspec r).mpr dvd_rfl
  let w : Solution₁ (d*(s : ℤ)^2) := Solution₁.mk (f ^ r).x y (by
    have h := (f ^ r).prop
    rw [hy] at h
    linear_combination h)
  refine ⟨w, ⟨?_, ?_, ?_⟩, rfl⟩
  · change 1 < (f ^ r).x
    simpa using xPowStrictMono hf hr
  · change 0 < y
    have hypos : 0 < (f ^ r).y := by
      simpa only [zpow_natCast] using
        (y_zpow_pos hf.x_pos hf.2.1 (show (0 : ℤ) < (r : ℤ) by exact_mod_cast hr))
    rw [hy] at hypos
    exact pos_of_mul_pos_right hypos (show (0 : ℤ) ≤ (s : ℤ) by omega)
  · intro b hb
    let v : Solution₁ d := Solution₁.mk b.x ((s : ℤ) * |b.y|) (by
      rw [mul_pow, sq_abs]
      linear_combination b.prop)
    obtain ⟨n, hn⟩ := hf.eq_pow_of_nonneg (a := v)
      (show 0 < b.x by omega) (show 0 ≤ (s : ℤ) * |b.y| by
        exact mul_nonneg (by omega) (abs_nonneg _))
    have hrn : r ∣ n := (hspec n).mp (by
      rw [← hn]
      exact ⟨|b.y|, rfl⟩)
    have hnpos : 0 < n := by
      by_contra! h
      have hnzero : n = 0 := by omega
      have hx := congrArg Solution₁.x hn
      change b.x = (f ^ n).x at hx
      simp [hnzero] at hx
      omega
    change (f ^ r).x ≤ b.x
    calc
      (f ^ r).x ≤ (f ^ n).x := (xPowStrictMono hf).monotone (Nat.le_of_dvd hnpos hrn)
      _ = b.x := (congrArg Solution₁.x hn).symm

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

private theorem primeRankFailure {d : ℤ} (f : Solution₁ d) (hrank : H2)
    {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
    (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧
      ¬ rank (p^e) ∣ rank s) ↔
    ¬ rank (k*s) ∣ rank s := by
  let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
  let n := rank s
  have hsret := ((hrank f s hs).2.2 n).mpr (show rank s ∣ n from dvd_rfl)
  have hspec := (hrank f (k*s) (Nat.mul_pos hk hs)).2.2 n
  constructor
  · rintro ⟨p, e, hp, _, hpks, hfail⟩ hret
    apply hfail
    apply ((hrank f (p^e) (Nat.pow_pos hp.pos)).2.2 n).mp
    exact (Int.natCast_dvd_natCast.mpr hpks).trans (hspec.mpr hret)
  · intro hfail
    have hnot : ¬ k*s ∣ (f ^ n).y.natAbs :=
      fun h => hfail (hspec.mp (Int.natCast_dvd.mpr h))
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hnot
    push Not at hnot
    obtain ⟨p, e, hp, hpks, hy⟩ := hnot
    refine ⟨p, e, hp, ?_, hpks, ?_⟩
    · by_contra hpk
      have hcop : (p^e).Coprime k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left _
      have hd := hcop.dvd_of_dvd_mul_left hpks
      exact hy (Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr hd).trans hsret))
    · intro hret
      exact hy (Int.natCast_dvd.mp (((hrank f (p^e) (Nat.pow_pos hp.pos)).2.2 n).mpr hret))

private theorem rankScale {d : ℤ} {f : Solution₁ d} (hf : IsFundamental f)
    (hrank : H2) (s : ℕ) (hs : 0 < s) :
    let r := sInf {n : ℕ | 0 < n ∧ (s : ℤ) ∣ (f ^ n).y}
    ∃ w : Solution₁ (d*(s : ℤ)^2), IsFundamental w ∧ w.x = (f ^ r).x := by
  let r := sInf {n : ℕ | 0 < n ∧ (s : ℤ) ∣ (f ^ n).y}
  obtain ⟨hr, _, hspec⟩ := hrank f s hs
  exact fundamentalAtRank hf s r hs hr hspec

private theorem scaleProduct (d : ℤ) (k s : ℕ) :
    d * (s : ℤ)^2 * (k : ℤ)^2 = d * ((k*s : ℕ) : ℤ)^2 := by
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_mo_501564_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨bound, k, gap, start, hb, hk, hg, hcover⟩ hrank
  refine ⟨bound, k, gap, start, hb, hk, hg, ?_⟩
  intro t hstart ht
  obtain ⟨i, hi, a, c, s, _, hs, heq, f, hf, hgood⟩ := hcover t hstart ht
  let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
  have hks := Nat.mul_pos hk hs
  obtain ⟨w, hw, hxw⟩ := rankScale hf hrank s hs
  obtain ⟨v, hv, hxv⟩ := rankScale hf hrank (k*s) hks
  refine ⟨i, hi, a, ?_⟩
  dsimp only
  rw [← heq, scaleProduct, leastX_eq hw, leastX_eq hv, hxw, hxv]
  refine ⟨hw.d_nonsquare, ?_⟩
  rcases hgood with hn | hx
  · left
    have hn := (primeRankFailure f hrank hk hs).mp hn
    have hret := ((hrank f (k*s) hks).2.2 (rank (k*s))).mpr dvd_rfl
    have hsdvd : (s : ℤ) ∣ ((k*s : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_left s k)
    have hdiv := ((hrank f s hs).2.2 (rank (k*s))).mp (hsdvd.trans hret)
    have hle := Nat.le_of_dvd (hrank f (k*s) hks).1 hdiv
    have hne : rank s ≠ rank (k*s) := by
      intro he
      apply hn
      show rank (k*s) ∣ rank s
      rw [he]
    exact xPowStrictMono hf (lt_of_le_of_ne hle hne)
  · exact Or.inr hx


theorem rankWindow_of_leastX (hrank : H2) (hwin : OMA.R_mo_501564_R1_H1_R1_H1_R1.H1) :
    H1 := by
  obtain ⟨bound, k, gap, start, hb, hk, hg, hcover⟩ := hwin
  refine ⟨bound, k, gap, start, hb, hk, hg, ?_⟩
  intro t hstart ht
  obtain ⟨i, hi, a, hns, hgood⟩ := hcover t hstart ht
  let d : ℤ := ((a.val : ℤ) + 1) * (t + (i : ℤ))
  have hd : 0 < d := mul_pos (by omega) (by omega)
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  obtain ⟨c, s, hc, hs, hcs⟩ := squarefreeCore d.toNat (by omega)
  have heq : (c : ℤ) * (s : ℤ)^2 = d := by
    rw [← hcast]
    exact_mod_cast hcs
  change ¬ IsSquare d at hns
  have hc0 : 0 < (c : ℤ) := by
    by_contra! h
    have hc0 : (c : ℤ) = 0 := by omega
    rw [hc0, zero_mul] at heq
    omega
  have hcns : ¬ IsSquare (c : ℤ) := by
    rintro ⟨u, hu⟩
    apply hns
    refine ⟨u*(s : ℤ), ?_⟩
    rw [← heq, hu]
    ring
  obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare hc0 hcns
  obtain ⟨w, hw, hxw⟩ := rankScale hf hrank s hs
  obtain ⟨v, hv, hxv⟩ := rankScale hf hrank (k*s) (Nat.mul_pos hk hs)
  change (c : ℤ) * (s : ℤ)^2 = ((a.val : ℤ) + 1) * (t + (i : ℤ)) at heq
  rw [← heq, scaleProduct, leastX_eq hw, leastX_eq hv, hxw, hxv] at hgood
  refine ⟨i, hi, a, c, s, hc, hs, heq, f, hf, ?_⟩
  rcases hgood with hlt | hmod
  · left
    apply (primeRankFailure f hrank hk hs).mpr
    intro hdiv
    have hle := Nat.le_of_dvd (hrank f s hs).1 hdiv
    exact (not_le_of_gt hlt) ((xPowStrictMono hf).monotone hle)
  · exact Or.inr hmod

end OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1
