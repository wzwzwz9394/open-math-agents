import OMAReductions.R_oeis_a275345_R1_H1_R1
import Mathlib

open OMA.S_oeis_a275345 Finset

namespace OeisA275345H1

private def chainCount (d : ℕ) : ℕ → ℕ
  | 0 => if d = 1 then 1 else 0
  | r + 1 =>
    if d ≤ 1 then 0
    else ∑ e ∈ d.properDivisors, chainCount e r

private noncomputable def chainF (d : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d + 1), (chainCount d r : ℝ) * t⁻¹ ^ r

private lemma chainCount_zero_of_gt {d : ℕ} (hd : 1 < d) : chainCount d 0 = 0 := by
  simp [chainCount, hd.ne']

private lemma chainCount_one_eq_one {d : ℕ} (hd : 1 < d) : chainCount d 1 = 1 := by
  have hle : ¬ d ≤ 1 := by omega
  simp only [chainCount, if_neg hle]
  have hmem : 1 ∈ d.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd d, hd⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro e _ he; simp [he]
  · intro h; exact absurd hmem h

private lemma chainCount_eq_zero_of_gt {d r : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    d ≠ 1 → chainCount d r = 0 := by
  induction d using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hne
    cases r with
    | zero => omega
    | succ r =>
      have hle : ¬ d ≤ 1 := by omega
      simp only [chainCount, if_neg hle]
      apply Finset.sum_eq_zero
      intro e he
      have ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hd
      by_cases he1 : e = 1
      · subst he1
        cases r with
        | zero => omega
        | succ r => simp [chainCount]
      · exact ih e hlt he_pos (by omega) he1

private lemma chainCount_eq_zero_of_lt {d r : ℕ} (hd : 0 < d) (hr : d < r) :
    chainCount d r = 0 := by
  by_cases h1 : d = 1
  · subst h1
    cases r with
    | zero => omega
    | succ r => simp [chainCount]
  · exact chainCount_eq_zero_of_gt hd (by omega) h1

private lemma chainF_one (t : ℝ) : chainF 1 t = 1 := by
  simp [chainF, Finset.sum_range_succ, chainCount]

private lemma chainF_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ chainF d t := by
  unfold chainF
  exact Finset.sum_nonneg fun r _ => by positivity

private lemma chainF_eq_sum_range {d M : ℕ} (hd : 0 < d) (hM : d < M) (t : ℝ) :
    chainF d t = ∑ r ∈ Finset.range M, (chainCount d r : ℝ) * t⁻¹ ^ r := by
  unfold chainF
  apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M))
  intro r _ hr
  have : d < r := by
    simp only [Finset.mem_range, not_lt] at hr
    omega
  simp [chainCount_eq_zero_of_lt hd this]

private lemma sum_properDivisors_chainF {d : ℕ} (hd : 1 < d) {t : ℝ} (ht : t ≠ 0) :
    ∑ e ∈ d.properDivisors, chainF e t = t * chainF d t := by
  have hd_pos : 0 < d := by omega
  have h1 : ∑ e ∈ d.properDivisors, chainF e t =
      ∑ e ∈ d.properDivisors, ∑ r ∈ Finset.range d, (chainCount e r : ℝ) * t⁻¹ ^ r := by
    apply Finset.sum_congr rfl
    intro e he
    have ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
    exact chainF_eq_sum_range (Nat.pos_of_dvd_of_pos hdvd hd_pos) hlt t
  rw [h1, Finset.sum_comm]
  have h2 : ∑ r ∈ Finset.range d, ∑ e ∈ d.properDivisors, (chainCount e r : ℝ) * t⁻¹ ^ r =
      ∑ r ∈ Finset.range d, (chainCount d (r + 1) : ℝ) * t⁻¹ ^ r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_mul]
    congr 1
    have hle : ¬ d ≤ 1 := by omega
    simp only [chainCount, if_neg hle, Nat.cast_sum]
  rw [h2]
  unfold chainF
  rw [Finset.sum_range_succ']
  simp only [chainCount_zero_of_gt hd, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ']
  field_simp [ht]

private lemma chainCount_le_of_dvd {d n : ℕ} (hd : 1 < d) (hn : 0 < n) (hdvd : d ∣ n) (r : ℕ) :
    chainCount d r ≤ chainCount n r := by
  have hdn : d ≤ n := Nat.le_of_dvd hn hdvd
  cases r with
  | zero =>
    rw [chainCount_zero_of_gt hd, chainCount_zero_of_gt (lt_of_lt_of_le hd hdn)]
  | succ r =>
    have h1 : ¬ d ≤ 1 := by omega
    have h2 : ¬ n ≤ 1 := by omega
    simp only [chainCount, if_neg h1, if_neg h2]
    refine Finset.sum_le_sum_of_subset fun e he => ?_
    obtain ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
    exact Nat.mem_properDivisors.mpr ⟨hed.trans hdvd, lt_of_lt_of_le helt hdn⟩

private lemma chainF_le_of_dvd {d n : ℕ} (hd : 1 < d) (hn : 0 < n) (hdvd : d ∣ n)
    {t : ℝ} (ht : 0 < t) : chainF d t ≤ chainF n t := by
  have hdn : d ≤ n := Nat.le_of_dvd hn hdvd
  rw [chainF_eq_sum_range (by omega : 0 < d) (by omega : d < n + 1) t]
  unfold chainF
  refine Finset.sum_le_sum fun r _ => ?_
  have hle : (chainCount d r : ℝ) ≤ (chainCount n r : ℝ) := by
    exact_mod_cast chainCount_le_of_dvd hd hn hdvd r
  exact mul_le_mul_of_nonneg_right hle (by positivity)

private lemma chainF_antitone {d : ℕ} (_hd : 1 < d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    chainF d t₂ ≤ chainF d t₁ := by
  unfold chainF
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h
  refine Finset.sum_le_sum fun r _ => ?_
  have hinv : t₂⁻¹ ≤ t₁⁻¹ := inv_anti₀ ht₁ h
  have hpow : t₂⁻¹ ^ r ≤ t₁⁻¹ ^ r := pow_le_pow_left₀ (by positivity) hinv r
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

private lemma root_lt_of_eval_lt {d : ℕ} (hd : 1 < d) {t s : ℝ}
    (_ht : 0 < t) (hs : 0 < s) (hroot : chainF d t = 1 + t) (heval : chainF d s < 1 + s) :
    t < s := by
  by_contra hge
  push Not at hge
  have hmono := chainF_antitone hd hs hge
  linarith

private lemma lt_root_of_eval_gt {d : ℕ} (hd : 1 < d) {t s : ℝ}
    (ht : 0 < t) (_hs : 0 < s) (hroot : chainF d t = 1 + t) (heval : 1 + s < chainF d s) :
    s < t := by
  by_contra hle
  push Not at hle
  have hmono := chainF_antitone hd ht hle
  linarith

private lemma chainF_prime {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    chainF p t = t⁻¹ := by
  have hpd : p.properDivisors = {1} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, hlt⟩; exact (hp.eq_one_or_self_of_dvd e hdvd).resolve_right hlt.ne
    · rintro rfl; exact ⟨one_dvd p, hp.one_lt⟩
  have hsum := sum_properDivisors_chainF hp.one_lt ht.ne'
  rw [hpd, Finset.sum_singleton, chainF_one] at hsum
  field_simp [ht.ne'] at hsum ⊢; linarith

private lemma chainF_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∀ {t : ℝ}, 0 < t →
      chainF (p ^ k) t = (1 + t) ^ (k - 1) / t ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro t ht
    cases k with
    | zero => simpa using chainF_prime hp ht
    | succ k =>
      have hgt1 : 1 < p ^ (k + 2) := Nat.one_lt_pow (by omega) hp.one_lt
      have hpd : ∀ m : ℕ, (p ^ m).properDivisors = (Finset.range m).image (p ^ ·) := by
        intro m
        ext e; simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hdvd, hlt⟩
          obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          exact ⟨j, lt_of_le_of_ne hj fun h => hlt.ne (by rw [h]), rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Nat.pow_dvd_pow p hj.le, Nat.pow_lt_pow_right hp.one_lt hj⟩
      have hsum := sum_properDivisors_chainF hgt1 ht.ne'
      rw [hpd (k + 2), Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h),
          Finset.sum_range_succ] at hsum
      have hgt1' : 1 < p ^ (k + 1) := Nat.one_lt_pow (by omega) hp.one_lt
      have hsum' := sum_properDivisors_chainF hgt1' ht.ne'
      rw [hpd (k + 1), Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)] at hsum'
      rw [hsum', ih (by omega) ht] at hsum
      have hsimp : t * chainF (p ^ (k + 2)) t = (1 + t) * ((1 + t) ^ k / t ^ (k + 1)) := by
        have : k + 1 - 1 = k := by omega
        rw [this] at hsum; linarith
      have hgoal : k + 2 - 1 = k + 1 := by omega
      rw [hgoal]
      have hp1 : (1 + t) ^ (k + 1) = (1 + t) * (1 + t) ^ k := by ring
      have ht1 : t ^ (k + 2) = t * t ^ (k + 1) := by ring
      rw [hp1, ht1]
      field_simp [ht.ne'] at hsimp ⊢
      linarith

private lemma chainF_mul_prime {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hnd : ¬ p ∣ a)
    {t : ℝ} (ht : 0 < t) :
    chainF (a * p) t =
      ((∑ e ∈ a.properDivisors, chainF e t) + chainF a t +
        ∑ e ∈ a.properDivisors, chainF (e * p) t) / t := by
  have hgt1 : 1 < a * p := by nlinarith [hp.one_lt]
  have hsum := sum_properDivisors_chainF hgt1 ht.ne'
  have hsplit : (a * p).properDivisors =
      a.divisors ∪ a.properDivisors.image (· * p) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, hlt⟩
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        right
        have he_dvd : e ∣ a := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hdvd)
        have he_lt : e < a := by nlinarith [hp.pos]
        exact ⟨e, ⟨he_dvd, he_lt⟩, mul_comm e p⟩
      · left
        have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact ⟨hcop_dp.dvd_of_dvd_mul_right hdvd, by omega⟩
    · rintro (⟨hdvd, _⟩ | ⟨e, he, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hdvd p,
          lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) (by nlinarith [hp.one_lt])⟩
      · exact ⟨Nat.mul_dvd_mul_right he.1 p, Nat.mul_lt_mul_of_pos_right he.2 hp.pos⟩
  have hdisj : Disjoint a.divisors (a.properDivisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd2
    exact hnd (dvd_trans (dvd_mul_left p e) hd_dvd)
  rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)] at hsum
  have ha_split : ∑ e ∈ a.divisors, chainF e t = (∑ e ∈ a.properDivisors, chainF e t) + chainF a t := by
    have hmem : a ∈ a.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hprop : a.divisors.erase a = a.properDivisors := by
      ext e; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]; constructor
      · rintro ⟨hne, he, _⟩; exact ⟨he, lt_of_le_of_ne (Nat.le_of_dvd (by omega) he) hne⟩
      · rintro ⟨he, hlt⟩; exact ⟨hlt.ne, he, by omega⟩
    rw [← hprop, ← Finset.add_sum_erase a.divisors (fun e => chainF e t) hmem, add_comm]
  rw [ha_split] at hsum
  field_simp [ht.ne']
  linarith

private lemma chainF_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (ht : 0 < t) :
    chainF (p * q) t = t⁻¹ + 2 * t⁻¹ ^ 2 := by
  have hnd : ¬ q ∣ p := fun h => hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hpd : p.properDivisors = {1} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, hlt⟩; exact (hp.eq_one_or_self_of_dvd e hdvd).resolve_right hlt.ne
    · rintro rfl; exact ⟨one_dvd p, hp.one_lt⟩
  rw [chainF_mul_prime hp.one_lt hq hnd ht, hpd]
  simp [chainF_one, chainF_prime hp ht, chainF_prime hq ht]
  field_simp [ht.ne']; ring

private lemma chainF_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (ht : 0 < t) :
    chainF (p ^ 2 * q) t = t⁻¹ + 4 * t⁻¹ ^ 2 + 3 * t⁻¹ ^ 3 := by
  have hnd : ¬ q ∣ p ^ 2 := fun h =>
    hpq ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one).symm
  have hpd : (p ^ 2).properDivisors = {1, p} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases j
      · left; simp
      · right; simp
      · omega
    · rintro (rfl | rfl)
      · exact ⟨one_dvd _, Nat.one_lt_pow (by omega) hp.one_lt⟩
      · exact ⟨dvd_pow_self _ (by omega), by nlinarith [hp.one_lt]⟩
  have hp1 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
  rw [chainF_mul_prime hp1 hq hnd ht, hpd, Finset.sum_pair hp.one_lt.ne, Finset.sum_pair hp.one_lt.ne]
  simp only [one_mul]
  rw [chainF_one, chainF_prime hp ht, chainF_prime hq ht, chainF_pq hp hq hpq ht,
      chainF_prime_pow hp 2 (by omega) ht]
  field_simp [ht.ne']; ring

private lemma chainF_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {t : ℝ} (ht : 0 < t) :
    chainF (p * q * r) t = t⁻¹ + 6 * t⁻¹ ^ 2 + 6 * t⁻¹ ^ 3 := by
  have hnd : ¬ r ∣ p * q := by
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact hpr ((hp.eq_one_or_self_of_dvd r h1).resolve_left hr.ne_one).symm
    · exact hqr ((hq.eq_one_or_self_of_dvd r h2).resolve_left hr.ne_one).symm
  have hpd : (p * q).properDivisors = {1, p, q} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
      · left; ring
      · right; right; ring
      · right; left; ring
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨one_dvd _, by nlinarith [hp.one_lt, hq.one_lt]⟩
      · exact ⟨dvd_mul_right _ q, by nlinarith [hp.pos, hq.one_lt]⟩
      · exact ⟨dvd_mul_left _ p, by nlinarith [hp.one_lt, hq.pos]⟩
  have hpq1 : 1 < p * q := by nlinarith [hp.one_lt, hq.one_lt]
  rw [chainF_mul_prime hpq1 hr hnd ht, hpd]
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h1p, h1q, hpq, or_self, not_false_eq_true, one_mul]
  rw [chainF_one, chainF_prime hp ht, chainF_prime hq ht, chainF_prime hr ht,
      chainF_pq hp hq hpq ht, chainF_pq hp hr hpr ht, chainF_pq hq hr hqr ht]
  field_simp [ht.ne']; ring

private lemma chainF_p3q_two_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    3 < chainF (p ^ 3 * q) 2 := by
  have hgt1 : 1 < p ^ 3 * q := by
    have : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.one_lt
    nlinarith [hq.one_lt]
  have hsum := sum_properDivisors_chainF hgt1 (by norm_num : (2 : ℝ) ≠ 0)
  let S : Finset ℕ := {1, p, q, p ^ 2, p ^ 3, p * q, p ^ 2 * q}
  have hsub : S ⊆ (p ^ 3 * q).properDivisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, hgt1⟩
    · exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) q, by
        have h1 : d < d ^ 3 := lt_trans (by nlinarith [hp.one_lt]) (Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < 3))
        nlinarith [hq.one_lt]⟩
    · exact ⟨dvd_mul_left _ _, by have : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.one_lt; nlinarith [hq.pos]⟩
    · exact ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) q, by
        have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
        nlinarith [hq.one_lt]⟩
    · exact ⟨dvd_mul_right _ q, by have : 0 < p ^ 3 := pow_pos hp.pos 3; nlinarith [hq.one_lt]⟩
    · exact ⟨Nat.mul_dvd_mul_right (dvd_pow_self p (by omega)) q, by
        have : p < p ^ 3 := lt_trans (by nlinarith [hp.one_lt]) (Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < 3))
        nlinarith [hq.pos]⟩
    · exact ⟨Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) q, by
        have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
        nlinarith [hq.pos]⟩
  have hle : ∑ e ∈ S, chainF e 2 ≤ 2 * chainF (p ^ 3 * q) 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => chainF_nonneg e (by norm_num)
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  have h1p2 : (1 : ℕ) ≠ p ^ 2 := (Nat.one_lt_pow (by omega) hp.one_lt).ne
  have h1p3 : (1 : ℕ) ≠ p ^ 3 := (Nat.one_lt_pow (by omega) hp.one_lt).ne
  have h1pq : (1 : ℕ) ≠ p * q := by nlinarith [hp.one_lt, hq.one_lt]
  have h1p2q : (1 : ℕ) ≠ p ^ 2 * q := by nlinarith [hp.one_lt, hq.one_lt]
  have hpp2 : p ≠ p ^ 2 := by nlinarith [hp.one_lt]
  have hpp3 : p ≠ p ^ 3 := by
    have : p < p ^ 2 := by nlinarith [hp.one_lt]
    have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hppq : p ≠ p * q := by nlinarith [hp.pos, hq.one_lt]
  have hpp2q : p ≠ p ^ 2 * q := by nlinarith [hp.one_lt, hq.one_lt]
  have hqp2 : q ≠ p ^ 2 := fun h => by
    have hpq' : p ∣ q := by rw [h]; exact dvd_pow_self p (by omega)
    exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
  have hqp3 : q ≠ p ^ 3 := fun h => by
    have hpq' : p ∣ q := by rw [h]; exact dvd_pow_self p (by omega)
    exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
  have hqpq : q ≠ p * q := by nlinarith [hp.one_lt, hq.pos]
  have hqp2q : q ≠ p ^ 2 * q := by have : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt; nlinarith [hq.pos]
  have hp2p3 : p ^ 2 ≠ p ^ 3 := (Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < 3)).ne
  have hp2pq : p ^ 2 ≠ p * q := fun h => hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith : p * p = p * q))
  have hp2p2q : p ^ 2 ≠ p ^ 2 * q := by have : 0 < p ^ 2 := pow_pos hp.pos 2; nlinarith [hq.one_lt]
  have hp3pq : p ^ 3 ≠ p * q := fun h => by
    have hq_eq : q = p ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [show p * p ^ 2 = p ^ 3 by ring])
    exact hqp2 hq_eq
  have hp3p2q : p ^ 3 ≠ p ^ 2 * q := fun h =>
    hpq (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linarith [show p ^ 2 * p = p ^ 3 by ring]))
  have hpqp2q : p * q ≠ p ^ 2 * q := by nlinarith [hp.one_lt, hq.pos]
  have hS_eval : ∑ e ∈ S, chainF e 2 = 27 / 4 := by
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      h1p, h1q, h1p2, h1p3, h1pq, h1p2q, hpq, hpp2, hpp3, hppq, hpp2q, hqp2, hqp3, hqpq, hqp2q,
      hp2p3, hp2pq, hp2p2q, hp3pq, hp3p2q, hpqp2q, or_self, not_false_eq_true]
    rw [chainF_one, chainF_prime hp (by norm_num), chainF_prime hq (by norm_num),
        chainF_prime_pow hp 2 (by omega) (by norm_num),
        chainF_prime_pow hp 3 (by omega) (by norm_num),
        chainF_pq hp hq hpq (by norm_num), chainF_p2q hp hq hpq (by norm_num)]
    norm_num
  linarith

private lemma chainF_p2q2_two_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    3 < chainF (p ^ 2 * q ^ 2) 2 := by
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow (by omega) hq.one_lt
  have hgt1 : 1 < p ^ 2 * q ^ 2 := by nlinarith
  have hsum := sum_properDivisors_chainF hgt1 (by norm_num : (2 : ℝ) ≠ 0)
  let S : Finset ℕ := {1, p ^ 2, q ^ 2, p ^ 2 * q, q ^ 2 * p}
  have hsub : S ⊆ (p ^ 2 * q ^ 2).properDivisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, hgt1⟩
    · exact ⟨dvd_mul_right _ _, by nlinarith⟩
    · exact ⟨dvd_mul_left _ _, by nlinarith⟩
    · exact ⟨Nat.mul_dvd_mul_left (p ^ 2) (dvd_pow_self q (by omega)), by nlinarith [hq.one_lt]⟩
    · exact ⟨by rw [mul_comm (p ^ 2)]; exact Nat.mul_dvd_mul_left (q ^ 2) (dvd_pow_self p (by omega)),
        by nlinarith [hp.one_lt]⟩
  have hle : ∑ e ∈ S, chainF e 2 ≤ 2 * chainF (p ^ 2 * q ^ 2) 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => chainF_nonneg e (by norm_num)
  have h1p2 : (1 : ℕ) ≠ p ^ 2 := hp2.ne
  have h1q2 : (1 : ℕ) ≠ q ^ 2 := hq2.ne
  have h1p2q : (1 : ℕ) ≠ p ^ 2 * q := by nlinarith [hq.one_lt]
  have h1q2p : (1 : ℕ) ≠ q ^ 2 * p := by nlinarith [hp.one_lt]
  have hp2q2 : p ^ 2 ≠ q ^ 2 := fun h => hpq (Nat.pow_left_injective (by omega : 2 ≠ 0) h)
  have hp2p2q : p ^ 2 ≠ p ^ 2 * q := by nlinarith [hq.one_lt]
  have hp2q2p : p ^ 2 ≠ q ^ 2 * p := fun h => by
    have heq : p = q ^ 2 := Nat.eq_of_mul_eq_mul_right hp.pos (by linarith [show p * p = p ^ 2 by ring])
    have hqp : q ∣ p := by rw [heq]; exact dvd_pow_self q (by omega)
    exact hpq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm
  have hq2p2q : q ^ 2 ≠ p ^ 2 * q := fun h => by
    have heq : q = p ^ 2 := Nat.eq_of_mul_eq_mul_right hq.pos (by linarith [show q * q = q ^ 2 by ring])
    have hpq' : p ∣ q := by rw [heq]; exact dvd_pow_self p (by omega)
    exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
  have hq2q2p : q ^ 2 ≠ q ^ 2 * p := by nlinarith [hp.one_lt]
  have hp2qq2p : p ^ 2 * q ≠ q ^ 2 * p := fun h => by
    have h1 : p * (p * q) = q * (p * q) := by linarith
    exact hpq (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hq.pos) h1)
  have hS_eval : ∑ e ∈ S, chainF e 2 = 25 / 4 := by
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      h1p2, h1q2, h1p2q, h1q2p, hp2q2, hp2p2q, hp2q2p, hq2p2q, hq2q2p, hp2qq2p,
      or_self, not_false_eq_true]
    rw [chainF_one, chainF_prime_pow hp 2 (by omega) (by norm_num),
        chainF_prime_pow hq 2 (by omega) (by norm_num),
        chainF_p2q hp hq hpq (by norm_num), chainF_p2q hq hp hpq.symm (by norm_num)]
    norm_num
  linarith

private lemma chainF_p2qr_two_gt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    3 < chainF (p ^ 2 * q * r) 2 := by
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
  have hgt1 : 1 < p ^ 2 * q * r := by
    have : 1 < p ^ 2 * q := by nlinarith [hq.one_lt]
    nlinarith [hr.one_lt]
  have hsum := sum_properDivisors_chainF hgt1 (by norm_num : (2 : ℝ) ≠ 0)
  let S : Finset ℕ := {1, p ^ 2 * q, p ^ 2 * r, p * q * r}
  have hsub : S ⊆ (p ^ 2 * q * r).properDivisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, hgt1⟩
    · exact ⟨dvd_mul_right _ r, by have : 0 < p ^ 2 * q := Nat.mul_pos (pow_pos hp.pos 2) hq.pos; nlinarith [hr.one_lt]⟩
    · exact ⟨⟨q, by ring⟩, by have : 0 < p ^ 2 * r := Nat.mul_pos (pow_pos hp.pos 2) hr.pos; nlinarith [hq.one_lt]⟩
    · exact ⟨⟨p, by ring⟩, by have : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos; nlinarith [hp.one_lt]⟩
  have hle : ∑ e ∈ S, chainF e 2 ≤ 2 * chainF (p ^ 2 * q * r) 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => chainF_nonneg e (by norm_num)
  have h1a : (1 : ℕ) ≠ p ^ 2 * q := by nlinarith [hq.one_lt]
  have h1b : (1 : ℕ) ≠ p ^ 2 * r := by nlinarith [hr.one_lt]
  have h1c : (1 : ℕ) ≠ p * q * r := by
    have : 1 < p * q := by nlinarith [hp.one_lt, hq.one_lt]
    nlinarith [hr.one_lt]
  have hab : p ^ 2 * q ≠ p ^ 2 * r := fun h => hqr (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h)
  have hac : p ^ 2 * q ≠ p * q * r := fun h =>
    hpr (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hq.pos) (by linarith : p * (p * q) = r * (p * q)))
  have hbc : p ^ 2 * r ≠ p * q * r := fun h =>
    hpq (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hr.pos) (by linarith : p * (p * r) = q * (p * r)))
  have hS_eval : ∑ e ∈ S, chainF e 2 = 15 / 2 := by
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      h1a, h1b, h1c, hab, hac, hbc, or_self, not_false_eq_true]
    rw [chainF_one, chainF_p2q hp hq hpq (by norm_num), chainF_p2q hp hr hpr (by norm_num),
        chainF_pqr hp hq hr hpq hpr hqr (by norm_num)]
    norm_num
  linarith

private lemma chainF_pqrs_two_gt {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    3 < chainF (p * q * r * s) 2 := by
  have hpqr : 1 < p * q * r := by
    have : 1 < p * q := by nlinarith [hp.one_lt, hq.one_lt]
    nlinarith [hr.one_lt]
  have hgt1 : 1 < p * q * r * s := by nlinarith [hs.one_lt]
  have hsum := sum_properDivisors_chainF hgt1 (by norm_num : (2 : ℝ) ≠ 0)
  let S : Finset ℕ := {p * q * r, p * q * s, p * r * s, q * r * s}
  have hsub : S ⊆ (p * q * r * s).properDivisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨⟨s, by ring⟩, lt_mul_of_one_lt_right (by omega : 0 < p * q * r) hs.one_lt⟩
    · exact ⟨⟨r, by ring⟩, by have : 0 < p * q * s := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hs.pos; nlinarith [hr.one_lt]⟩
    · exact ⟨⟨q, by ring⟩, by have : 0 < p * r * s := Nat.mul_pos (Nat.mul_pos hp.pos hr.pos) hs.pos; nlinarith [hq.one_lt]⟩
    · exact ⟨⟨p, by ring⟩, by have : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos; nlinarith [hp.one_lt]⟩
  have hle : ∑ e ∈ S, chainF e 2 ≤ 2 * chainF (p * q * r * s) 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => chainF_nonneg e (by norm_num)
  have h12 : p * q * r ≠ p * q * s := fun h => hrs (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) h)
  have h13 : p * q * r ≠ p * r * s := fun h => hqs (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hr.pos) (by linarith))
  have h14 : p * q * r ≠ q * r * s := fun h => hps (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos) (by linarith))
  have h23 : p * q * s ≠ p * r * s := fun h => hqr (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hs.pos) (by linarith))
  have h24 : p * q * s ≠ q * r * s := fun h => hpr (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hs.pos) (by linarith))
  have h34 : p * r * s ≠ q * r * s := fun h => hpq (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr.pos hs.pos) (by linarith))
  have hS_eval : ∑ e ∈ S, chainF e 2 = 11 := by
    simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
    rw [chainF_pqr hp hq hr hpq hpr hqr (by norm_num),
        chainF_pqr hp hq hs hpq hps hqs (by norm_num),
        chainF_pqr hp hr hs hpr hps hrs (by norm_num),
        chainF_pqr hq hr hs hqr hqs hrs (by norm_num)]
    norm_num
  linarith

private lemma eq_prod_primeFactors {k : ℕ} (hk : 0 < k) :
    k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
  simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hk.ne').symm

private lemma factorization_pos_of_mem {k p : ℕ} (hk : 0 < k) (hp : p ∈ k.primeFactors) :
    1 ≤ k.factorization p :=
  Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 hk.ne' (Nat.mem_primeFactors.mp hp).2.1

private lemma classify_m {m : ℕ} (hm : 0 < m) (hsum : (signature m).sum = 3)
    (hne3 : signature m ≠ {3}) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p ^ 2 * q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ m = p * q * r) := by
  have hsum_eq : ∑ p ∈ m.primeFactors, m.factorization p = 3 := hsum
  have hcard_le : m.primeFactors.card ≤ 3 := by
    have := Finset.sum_le_sum (s := m.primeFactors) fun p hp => factorization_pos_of_mem hm hp
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    omega
  have hcard_ne0 : m.primeFactors.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_eq
    omega
  have hcard_ne1 : m.primeFactors.card ≠ 1 := by
    intro h1
    obtain ⟨p, hS⟩ := Finset.card_eq_one.mp h1
    have hfp : m.factorization p = 3 := by
      rw [hS, Finset.sum_singleton] at hsum_eq; exact hsum_eq
    apply hne3
    change m.primeFactors.val.map m.factorization = {3}
    rw [hS]
    simp [hfp]
  rcases (show m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 by omega) with hc2 | hc3
  · left
    obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hc2
    have hp_mem : p ∈ m.primeFactors := by simp [hS]
    have hq_mem : q ∈ m.primeFactors := by simp [hS]
    have hp := (Nat.mem_primeFactors.mp hp_mem).1
    have hq := (Nat.mem_primeFactors.mp hq_mem).1
    have hfp_pos := factorization_pos_of_mem hm hp_mem
    have hfq_pos := factorization_pos_of_mem hm hq_mem
    rw [hS, Finset.sum_pair hpq] at hsum_eq
    have hm_prod := eq_prod_primeFactors hm
    rw [hS, Finset.prod_pair hpq] at hm_prod
    rcases (show (m.factorization p = 2 ∧ m.factorization q = 1) ∨
        (m.factorization p = 1 ∧ m.factorization q = 2) by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨p, q, hp, hq, hpq, by rw [hm_prod, e1, e2, pow_one]⟩
    · exact ⟨q, p, hq, hp, hpq.symm, by rw [hm_prod, e1, e2, pow_one, mul_comm]⟩
  · right
    obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := Finset.card_eq_three.mp hc3
    have hp_mem : p ∈ m.primeFactors := by simp [hS]
    have hq_mem : q ∈ m.primeFactors := by simp [hS]
    have hr_mem : r ∈ m.primeFactors := by simp [hS]
    have hp := (Nat.mem_primeFactors.mp hp_mem).1
    have hq := (Nat.mem_primeFactors.mp hq_mem).1
    have hr := (Nat.mem_primeFactors.mp hr_mem).1
    have hfp_pos := factorization_pos_of_mem hm hp_mem
    have hfq_pos := factorization_pos_of_mem hm hq_mem
    have hfr_pos := factorization_pos_of_mem hm hr_mem
    rw [hS] at hsum_eq
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      hpq, hpr, hqr, or_self, not_false_eq_true] at hsum_eq
    have e1 : m.factorization p = 1 := by omega
    have e2 : m.factorization q = 1 := by omega
    have e3 : m.factorization r = 1 := by omega
    have hm_prod := eq_prod_primeFactors hm
    rw [hS] at hm_prod
    simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
      hpq, hpr, hqr, or_self, not_false_eq_true, e1, e2, e3, pow_one] at hm_prod
    exact ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, by linarith [show p * (q * r) = p * q * r by ring]⟩

private lemma classify_n {n : ℕ} (hn : 0 < n) (h4 : 4 ≤ (signature n).sum) :
    (∃ p : ℕ, p.Prime ∧ n = p ^ 4) ∨
    (∃ p : ℕ, p.Prime ∧ n = p ^ 5) ∨
    (∃ d : ℕ, 1 < d ∧ d ∣ n ∧ 3 < chainF d 2) := by
  have hsum_eq : ∑ p ∈ n.primeFactors, n.factorization p = (signature n).sum := rfl
  by_cases hc1 : n.primeFactors.card ≤ 1
  · have hc_eq1 : n.primeFactors.card = 1 := by
      by_contra hne
      have h0 : n.primeFactors.card = 0 := by omega
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_eq
      omega
    obtain ⟨p, hS⟩ := Finset.card_eq_one.mp hc_eq1
    have hp := (Nat.mem_primeFactors.mp (by simp [hS] : p ∈ n.primeFactors)).1
    have hfp : 4 ≤ n.factorization p := by
      rw [hS, Finset.sum_singleton] at hsum_eq; omega
    have hn_eq : n = p ^ (n.factorization p) := by
      have h := eq_prod_primeFactors hn
      rw [hS, Finset.prod_singleton] at h; exact h
    rcases (show n.factorization p = 4 ∨ n.factorization p = 5 ∨ 6 ≤ n.factorization p by omega) with
      h4e | h5e | h6e
    · left; exact ⟨p, hp, by rw [hn_eq, h4e]⟩
    · right; left; exact ⟨p, hp, by rw [hn_eq, h5e]⟩
    · right; right
      refine ⟨p ^ 6, Nat.one_lt_pow (by omega) hp.one_lt,
        dvd_trans (Nat.pow_dvd_pow p h6e) (Nat.ordProj_dvd n p), ?_⟩
      rw [chainF_prime_pow hp 6 (by omega) (by norm_num)]
      norm_num
  · right; right
    push Not at hc1
    by_cases hc4 : 4 ≤ n.primeFactors.card
    · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hc4
      obtain ⟨p, s1, hp_not, rfl, hs1_card⟩ := Finset.card_eq_succ.mp hs_card
      obtain ⟨q, r, w, hqr, hqw, hrw, rfl⟩ := Finset.card_eq_three.mp hs1_card
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
      obtain ⟨hpq, hpr, hpw⟩ := hp_not
      have hmem : ∀ x ∈ ({p, q, r, w} : Finset ℕ), x ∈ n.primeFactors := fun x hx => hs_sub hx
      have hp := Nat.mem_primeFactors.mp (hmem p (by simp))
      have hq := Nat.mem_primeFactors.mp (hmem q (by simp))
      have hr := Nat.mem_primeFactors.mp (hmem r (by simp))
      have hw := Nat.mem_primeFactors.mp (hmem w (by simp))
      have h12 : p * q ∣ n := ((Nat.coprime_primes hp.1 hq.1).mpr hpq).mul_dvd_of_dvd_of_dvd hp.2.1 hq.2.1
      have h123 : p * q * r ∣ n :=
        (((Nat.coprime_primes hp.1 hr.1).mpr hpr).mul_left ((Nat.coprime_primes hq.1 hr.1).mpr hqr)).mul_dvd_of_dvd_of_dvd h12 hr.2.1
      have h1234 : p * q * r * w ∣ n :=
        ((((Nat.coprime_primes hp.1 hw.1).mpr hpw).mul_left ((Nat.coprime_primes hq.1 hw.1).mpr hqw)).mul_left
          ((Nat.coprime_primes hr.1 hw.1).mpr hrw)).mul_dvd_of_dvd_of_dvd h123 hw.2.1
      refine ⟨p * q * r * w, ?_, h1234, chainF_pqrs_two_gt hp.1 hq.1 hr.1 hw.1 hpq hpr hpw hqr hqw hrw⟩
      have : 1 < p * q := by nlinarith [hp.1.one_lt, hq.1.one_lt]
      have : 1 < p * q * r := by nlinarith [hr.1.one_lt]
      nlinarith [hw.1.one_lt]
    · by_cases hc3 : n.primeFactors.card = 3
      · obtain ⟨p, q, r, hpq, hpr, hqr, hS⟩ := Finset.card_eq_three.mp hc3
        have hp_mem : p ∈ n.primeFactors := by simp [hS]
        have hq_mem : q ∈ n.primeFactors := by simp [hS]
        have hr_mem : r ∈ n.primeFactors := by simp [hS]
        have hp := Nat.mem_primeFactors.mp hp_mem
        have hq := Nat.mem_primeFactors.mp hq_mem
        have hr := Nat.mem_primeFactors.mp hr_mem
        rw [hS] at hsum_eq
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          hpq, hpr, hqr, or_self, not_false_eq_true] at hsum_eq
        have mk : ∀ {a b c : ℕ}, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
            a ^ 2 ∣ n → b ∣ n → c ∣ n → ∃ d, 1 < d ∧ d ∣ n ∧ 3 < chainF d 2 := by
          intro a b c ha hb hc hab hac hbc ha2 hbd hcd
          have hd1 : a ^ 2 * b ∣ n :=
            (((Nat.coprime_primes ha hb).mpr hab).pow_left 2).mul_dvd_of_dvd_of_dvd ha2 hbd
          have hd2 : a ^ 2 * b * c ∣ n :=
            ((((Nat.coprime_primes ha hc).mpr hac).pow_left 2).mul_left
              ((Nat.coprime_primes hb hc).mpr hbc)).mul_dvd_of_dvd_of_dvd hd1 hcd
          refine ⟨a ^ 2 * b * c, ?_, hd2, chainF_p2qr_two_gt ha hb hc hab hac hbc⟩
          have : 1 < a ^ 2 := Nat.one_lt_pow (by omega) ha.one_lt
          have : 1 < a ^ 2 * b := by nlinarith [hb.one_lt]
          nlinarith [hc.one_lt]
        rcases (show 2 ≤ n.factorization p ∨ 2 ≤ n.factorization q ∨ 2 ≤ n.factorization r by omega) with
          h2 | h2 | h2
        · exact mk hp.1 hq.1 hr.1 hpq hpr hqr (dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd n p)) hq.2.1 hr.2.1
        · exact mk hq.1 hp.1 hr.1 hpq.symm hqr hpr (dvd_trans (Nat.pow_dvd_pow q h2) (Nat.ordProj_dvd n q)) hp.2.1 hr.2.1
        · exact mk hr.1 hp.1 hq.1 hpr.symm hqr.symm hpq (dvd_trans (Nat.pow_dvd_pow r h2) (Nat.ordProj_dvd n r)) hp.2.1 hq.2.1
      · have hc2 : n.primeFactors.card = 2 := by omega
        obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hc2
        have hp_mem : p ∈ n.primeFactors := by simp [hS]
        have hq_mem : q ∈ n.primeFactors := by simp [hS]
        have hp := Nat.mem_primeFactors.mp hp_mem
        have hq := Nat.mem_primeFactors.mp hq_mem
        rw [hS, Finset.sum_pair hpq] at hsum_eq
        rcases (show 3 ≤ n.factorization p ∨ 3 ≤ n.factorization q ∨
            (2 ≤ n.factorization p ∧ 2 ≤ n.factorization q) by omega) with h3 | h3 | ⟨hp2, hq2⟩
        · have hdvd : p ^ 3 * q ∣ n :=
            (((Nat.coprime_primes hp.1 hq.1).mpr hpq).pow_left 3).mul_dvd_of_dvd_of_dvd
              (dvd_trans (Nat.pow_dvd_pow p h3) (Nat.ordProj_dvd n p)) hq.2.1
          have : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.1.one_lt
          exact ⟨p ^ 3 * q, by nlinarith [hq.1.one_lt], hdvd, chainF_p3q_two_gt hp.1 hq.1 hpq⟩
        · have hdvd : q ^ 3 * p ∣ n :=
            (((Nat.coprime_primes hq.1 hp.1).mpr hpq.symm).pow_left 3).mul_dvd_of_dvd_of_dvd
              (dvd_trans (Nat.pow_dvd_pow q h3) (Nat.ordProj_dvd n q)) hp.2.1
          have : 1 < q ^ 3 := Nat.one_lt_pow (by omega) hq.1.one_lt
          exact ⟨q ^ 3 * p, by nlinarith [hp.1.one_lt], hdvd, chainF_p3q_two_gt hq.1 hp.1 hpq.symm⟩
        · have hdvd : p ^ 2 * q ^ 2 ∣ n :=
            ((((Nat.coprime_primes hp.1 hq.1).mpr hpq).pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
              (dvd_trans (Nat.pow_dvd_pow p hp2) (Nat.ordProj_dvd n p))
              (dvd_trans (Nat.pow_dvd_pow q hq2) (Nat.ordProj_dvd n q))
          have h1p : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.1.one_lt
          have h1q : 1 < q ^ 2 := Nat.one_lt_pow (by omega) hq.1.one_lt
          exact ⟨p ^ 2 * q ^ 2, by nlinarith, hdvd, chainF_p2q2_two_gt hp.1 hq.1 hpq⟩

private lemma chainF_eq_of_rec (f : ℕ → ℝ → ℝ)
    (h1 : ∀ t : ℝ, f 1 t = 1)
    (hrec : ∀ {d : ℕ}, 1 < d → ∀ {t : ℝ}, t ≠ 0 → ∑ e ∈ d.properDivisors, f e t = t * f d t)
    {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ≠ 0) :
    f d t = chainF d t := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1; rw [h1, chainF_one]
    · have hgt : 1 < d := by omega
      have hLHS := hrec hgt ht
      have hRHS := sum_properDivisors_chainF hgt ht
      have hsum : ∑ e ∈ d.properDivisors, f e t = ∑ e ∈ d.properDivisors, chainF e t := by
        apply Finset.sum_congr rfl
        intro e he
        have ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
        exact ih e hlt (Nat.pos_of_dvd_of_pos hdvd hd)
      have hmul : t * f d t = t * chainF d t := by rw [← hLHS, ← hRHS, hsum]
      exact mul_left_cancel₀ ht hmul

end OeisA275345H1

theorem OMA.solution : OMA.R_oeis_a275345_R1_H1_R1.H1 := by
  intro m n hm hn hmsum hmne3 hn4 ⟨t, ht, hFm, hFn⟩
  rw [OeisA275345H1.chainF_eq_of_rec _
      OMA.R_oeis_a275345_R1_H1_R1.chainF_one
      (fun {_} hd {_} ht => OMA.R_oeis_a275345_R1_H1_R1.sum_properDivisors_chainF hd ht)
      hm ht.ne'] at hFm
  rw [OeisA275345H1.chainF_eq_of_rec _
      OMA.R_oeis_a275345_R1_H1_R1.chainF_one
      (fun {_} hd {_} ht => OMA.R_oeis_a275345_R1_H1_R1.sum_properDivisors_chainF hd ht)
      hn ht.ne'] at hFn
  have hm_bounds :
      ((33 / 20 : ℝ) < t ∧ t < 7 / 4) ∨ ((191 / 100 : ℝ) < t ∧ t < 2) := by
    rcases OeisA275345H1.classify_m hm hmsum hmne3 with
      ⟨p, q, hp, hq, hpq, rfl⟩ | ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, rfl⟩
    · left
      have hgt1 : 1 < p ^ 2 * q := by
        have : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith [hq.one_lt]
      have hlo : 1 + (33 / 20 : ℝ) < OeisA275345H1.chainF (p ^ 2 * q) (33 / 20) := by
        rw [OeisA275345H1.chainF_p2q hp hq hpq (by norm_num)]; norm_num
      have hhi : OeisA275345H1.chainF (p ^ 2 * q) (7 / 4) < 1 + 7 / 4 := by
        rw [OeisA275345H1.chainF_p2q hp hq hpq (by norm_num)]; norm_num
      exact ⟨OeisA275345H1.lt_root_of_eval_gt hgt1 ht (by norm_num) hFm hlo,
             OeisA275345H1.root_lt_of_eval_lt hgt1 ht (by norm_num) hFm hhi⟩
    · right
      have hgt1 : 1 < p * q * r := by
        have : 1 < p * q := by nlinarith [hp.one_lt, hq.one_lt]
        nlinarith [hr.one_lt]
      have hlo : 1 + (191 / 100 : ℝ) < OeisA275345H1.chainF (p * q * r) (191 / 100) := by
        rw [OeisA275345H1.chainF_pqr hp hq hr hpq hpr hqr (by norm_num)]; norm_num
      have hhi : OeisA275345H1.chainF (p * q * r) 2 < 1 + 2 := by
        rw [OeisA275345H1.chainF_pqr hp hq hr hpq hpr hqr (by norm_num)]; norm_num
      exact ⟨OeisA275345H1.lt_root_of_eval_gt hgt1 ht (by norm_num) hFm hlo,
             OeisA275345H1.root_lt_of_eval_lt hgt1 ht (by norm_num) hFm hhi⟩
  rcases OeisA275345H1.classify_n hn hn4 with
    ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨d, hd1, hdvd, hgt3⟩
  · have hgt1 : 1 < p ^ 4 := Nat.one_lt_pow (by omega) hp.one_lt
    have hhi : OeisA275345H1.chainF (p ^ 4) (33 / 20) < 1 + 33 / 20 := by
      rw [OeisA275345H1.chainF_prime_pow hp 4 (by omega) (by norm_num)]; norm_num
    have ht_lt : t < 33 / 20 := OeisA275345H1.root_lt_of_eval_lt hgt1 ht (by norm_num) hFn hhi
    rcases hm_bounds with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · have hgt1 : 1 < p ^ 5 := Nat.one_lt_pow (by omega) hp.one_lt
    have hlo : 1 + (7 / 4 : ℝ) < OeisA275345H1.chainF (p ^ 5) (7 / 4) := by
      rw [OeisA275345H1.chainF_prime_pow hp 5 (by omega) (by norm_num)]; norm_num
    have hhi : OeisA275345H1.chainF (p ^ 5) (191 / 100) < 1 + 191 / 100 := by
      rw [OeisA275345H1.chainF_prime_pow hp 5 (by omega) (by norm_num)]; norm_num
    have ht_gt : (7 / 4 : ℝ) < t := OeisA275345H1.lt_root_of_eval_gt hgt1 ht (by norm_num) hFn hlo
    have ht_lt : t < 191 / 100 := OeisA275345H1.root_lt_of_eval_lt hgt1 ht (by norm_num) hFn hhi
    rcases hm_bounds with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · have hgt1 : 1 < n := lt_of_lt_of_le hd1 (Nat.le_of_dvd hn hdvd)
    have hle : OeisA275345H1.chainF d 2 ≤ OeisA275345H1.chainF n 2 :=
      OeisA275345H1.chainF_le_of_dvd hd1 hn hdvd (by norm_num)
    have hgt : 1 + (2 : ℝ) < OeisA275345H1.chainF n 2 := by linarith
    have ht_gt : (2 : ℝ) < t := OeisA275345H1.lt_root_of_eval_gt hgt1 ht (by norm_num) hFn hgt
    rcases hm_bounds with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
