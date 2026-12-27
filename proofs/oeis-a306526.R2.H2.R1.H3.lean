import OMAReductions.R_oeis_a306526_R2_H2_R1
import Mathlib

open Filter Finset OMA.S_oeis_a306526
open scoped Topology

namespace A306526H3

private noncomputable def phi (x : ℝ) : ℝ := Real.sqrt (x / Real.log x)

private lemma getElem_digits_eq {b n p : ℕ} (hb : 2 ≤ b) (hp : p < (Nat.digits b n).length) :
    (Nat.digits b n)[p] = (n / b ^ p) % b := by
  induction p generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    cases n with
    | zero => simp at hp
    | succ m =>
      simp only [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < m + 1), List.getElem_cons_zero]
  | succ p ih =>
    cases n with
    | zero => simp at hp
    | succ m =>
      have hdef := Nat.digits_def' (by omega : 1 < b) (by omega : 0 < m + 1)
      have hlen : p < (Nat.digits b ((m + 1) / b)).length := by
        rw [hdef, List.length_cons] at hp; omega
      have hget : (Nat.digits b (m + 1))[p + 1] = (Nat.digits b ((m + 1) / b))[p] := by
        simp only [hdef, List.getElem_cons_succ]
      rw [hget, ih hlen, Nat.div_div_eq_div_mul, pow_succ']

private lemma zeroDigitCount_le_union {b r k : ℕ} (hb : 2 ≤ b) (hk : k < b ^ (r + 1)) :
    (zeroDigitCount b k : ℝ) ≤ 1 + (r : ℝ) * ((k : ℝ) / (b : ℝ)) := by
  unfold zeroDigitCount
  let Zset := (Finset.range (k + 1)).filter fun n => n = 0 ∨ 0 ∈ Nat.digits b n
  let F : ℕ → Finset ℕ := fun p =>
    (Finset.range (k + 1)).filter fun n => b ^ (p + 1) ≤ n ∧ (n / b ^ p) % b = 0
  have hsub : Zset ⊆ insert 0 ((Finset.range r).biUnion F) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rcases hn.2 with rfl | h0
    · exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      have hn0 : n ≠ 0 := by intro h; subst h; simp at h0
      obtain ⟨p, hp_len, hp_eq⟩ := List.mem_iff_getElem.mp h0
      have hlen_le : (Nat.digits b n).length ≤ r + 1 := by
        rw [Nat.digits_len b n (by omega) hn0]
        have hlt : Nat.log b n < r + 1 := (Nat.log_lt_iff_lt_pow (by omega) hn0).mpr (by omega)
        omega
      have hlast_ne : (Nat.digits b n)[(Nat.digits b n).length - 1] ≠ 0 := by
        have hgl := Nat.getLast_digit_ne_zero b hn0
        rwa [List.getLast_eq_getElem] at hgl
      have hp_lt_last : p < (Nat.digits b n).length - 1 := by
        by_contra hge
        have heq : p = (Nat.digits b n).length - 1 := by omega
        subst heq
        exact hlast_ne hp_eq
      refine ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hn.1, ?_, ?_⟩
      · have hlog : p + 1 ≤ Nat.log b n := by
          rw [Nat.digits_len b n (by omega) hn0] at hp_lt_last
          omega
        exact (Nat.le_log_iff_pow_le (by omega) hn0).mp hlog
      · rw [← getElem_digits_eq hb hp_len, hp_eq]
  have hF_card : ∀ p : ℕ, ((F p).card : ℝ) ≤ (k : ℝ) / (b : ℝ) := by
    intro p
    let g : ℕ → ℕ × ℕ := fun n => (n / b ^ (p + 1), n % b ^ p)
    have hsub_img : (F p).image g ⊆ Finset.Icc 1 (k / b ^ (p + 1)) ×ˢ Finset.range (b ^ p) := by
      intro pr hpr
      rcases Finset.mem_image.mp hpr with ⟨n, hn, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      rw [Finset.mem_filter, Finset.mem_range] at hn
      dsimp only [g]
      have hbp_pos : 0 < b ^ p := pow_pos (by omega) p
      have hbp1_pos : 0 < b ^ (p + 1) := pow_pos (by omega) (p + 1)
      refine ⟨⟨Nat.div_pos hn.2.1 hbp1_pos, Nat.div_le_div_right (by omega)⟩, Nat.mod_lt n hbp_pos⟩
    have hinj : Set.InjOn g (F p : Set ℕ) := by
      intro x hx y hy hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hq : x / b ^ (p + 1) = y / b ^ (p + 1) := congrArg Prod.fst hEq
      have hr : x % b ^ p = y % b ^ p := congrArg Prod.snd hEq
      have hx1 : x = (x / b ^ p) * b ^ p + x % b ^ p := by
        rw [mul_comm]; exact (Nat.div_add_mod x (b ^ p)).symm
      have hy1 : y = (y / b ^ p) * b ^ p + y % b ^ p := by
        rw [mul_comm]; exact (Nat.div_add_mod y (b ^ p)).symm
      have hx2 : x / b ^ p = (x / b ^ (p + 1)) * b := by
        have h := (Nat.div_add_mod (x / b ^ p) b).symm
        rw [hx.2.2, add_zero, Nat.div_div_eq_div_mul, ← pow_succ, mul_comm] at h
        exact h
      have hy2 : y / b ^ p = (y / b ^ (p + 1)) * b := by
        have h := (Nat.div_add_mod (y / b ^ p) b).symm
        rw [hy.2.2, add_zero, Nat.div_div_eq_div_mul, ← pow_succ, mul_comm] at h
        exact h
      rw [hx1, hy1, hx2, hy2, hq, hr]
    have hcard_nat : (F p).card ≤ (k / b ^ (p + 1)) * b ^ p := by
      have h1 := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Icc, Finset.card_range] at h1
      simpa using h1
    have hnat_le : (k / b ^ (p + 1)) * b ^ p * b ≤ k := by
      calc (k / b ^ (p + 1)) * b ^ p * b = (k / b ^ (p + 1)) * b ^ (p + 1) := by
            rw [mul_assoc, ← pow_succ]
        _ ≤ k := Nat.div_mul_le_self k (b ^ (p + 1))
    have hreal : ((F p).card : ℝ) * (b : ℝ) ≤ (k : ℝ) := by
      have : (F p).card * b ≤ k := le_trans (Nat.mul_le_mul_right b hcard_nat) hnat_le
      exact_mod_cast this
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < b by omega))]
    exact hreal
  have hcard_total : Zset.card ≤ 1 + ∑ p ∈ Finset.range r, (F p).card := by
    calc Zset.card ≤ (insert 0 ((Finset.range r).biUnion F)).card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.range r).biUnion F).card := by
            have := Finset.card_insert_le 0 ((Finset.range r).biUnion F)
            omega
      _ ≤ 1 + ∑ p ∈ Finset.range r, (F p).card := by
            gcongr; exact Finset.card_biUnion_le
  have hcast : (Zset.card : ℝ) ≤ 1 + ∑ p ∈ Finset.range r, ((F p).card : ℝ) := by exact_mod_cast hcard_total
  calc (Zset.card : ℝ) ≤ 1 + ∑ p ∈ Finset.range r, ((F p).card : ℝ) := hcast
    _ ≤ 1 + ∑ _p ∈ Finset.range r, ((k : ℝ) / (b : ℝ)) := by gcongr with p _; exact hF_card p
    _ = 1 + (r : ℝ) * ((k : ℝ) / (b : ℝ)) := by simp

private def lowNonzero (b t x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun u => ∀ p < t, (u / b ^ p) % b ≠ 0

private lemma card_lowNonzero_eq (b t : ℕ) (hb : 2 ≤ b) :
    (lowNonzero b t (b ^ t - 1)).card = (b - 1) ^ t := by
  induction t with
  | zero =>
    simp [lowNonzero]
  | succ t ih =>
    let g : ℕ → ℕ × ℕ := fun u => (u / b, u % b)
    have hbij : (lowNonzero b (t + 1) (b ^ (t + 1) - 1)).image g =
        lowNonzero b t (b ^ t - 1) ×ˢ Finset.Icc 1 (b - 1) := by
      ext ⟨q, d⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, lowNonzero,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨u, ⟨hu_lt, hu_nz⟩, hEq⟩
        have hq : u / b = q := congrArg Prod.fst hEq
        have hd : u % b = d := congrArg Prod.snd hEq
        subst hq; subst hd
        have hbp : 0 < b ^ (t + 1) := pow_pos (by omega) (t + 1)
        have hbt : 0 < b ^ t := pow_pos (by omega) t
        have hu_lt' : u < b * b ^ t := by rw [← pow_succ']; omega
        have hq_lt : u / b < b ^ t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hu_lt')
        have hd0 : u % b ≠ 0 := by simpa using hu_nz 0 (Nat.zero_lt_succ t)
        have hd_lt : u % b < b := Nat.mod_lt u (by omega)
        refine ⟨⟨by omega, fun p hp => ?_⟩, ⟨by omega, by omega⟩⟩
        have h := hu_nz (p + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · rintro ⟨⟨hq_lt, hq_nz⟩, ⟨hd1, hdb⟩⟩
        refine ⟨b * q + d, ⟨?_, ?_⟩, ?_⟩
        · have hbt : 0 < b ^ t := pow_pos (by omega) t
          have hq_lt' : q < b ^ t := by omega
          have hmul : b * q + d < b * b ^ t := by
            have h1 : b * (q + 1) ≤ b * b ^ t := Nat.mul_le_mul_left b hq_lt'
            have h2 : b * (q + 1) = b * q + b := by ring
            omega
          have hbp : 0 < b ^ (t + 1) := pow_pos (by omega) (t + 1)
          rw [pow_succ']
          omega
        · intro p hp
          cases p with
          | zero =>
            simp only [pow_zero, Nat.div_one, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : d < b)]
            omega
          | succ p' =>
            rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : d < b), add_zero]
            exact hq_nz p' (by omega)
        · dsimp only [g]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : d < b), add_zero,
              Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : d < b)]
    have hinj : Set.InjOn g (lowNonzero b (t + 1) (b ^ (t + 1) - 1) : Set ℕ) := by
      intro u _ v _ hEq
      have h1 : u / b = v / b := congrArg Prod.fst hEq
      have h2 : u % b = v % b := congrArg Prod.snd hEq
      have hu : u = b * (u / b) + u % b := (Nat.div_add_mod u b).symm
      have hv : v = b * (v / b) + v % b := (Nat.div_add_mod v b).symm
      rw [hu, hv, h1, h2]
    have hcard := congrArg Finset.card hbij
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Icc, ih] at hcard
    have hcb : b - 1 + 1 - 1 = b - 1 := by omega
    rw [hcb] at hcard
    rw [pow_succ]
    exact hcard

private lemma exact_M_on_block {b d k : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hk_lo : b ^ d - 1 ≤ k) (hk_hi : k ≤ b ^ d + b ^ (d - 1) - 1) :
    zeroDigitCount b k + ∑ j ∈ Finset.range d, (b - 1) ^ (j + 1) = k + 1 := by
  let Nset := (Finset.range (k + 1)).filter fun n => ¬ (n = 0 ∨ 0 ∈ Nat.digits b n)
  have hcompl : zeroDigitCount b k + Nset.card = k + 1 := by
    unfold zeroDigitCount
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (k + 1))
      (p := fun n => n = 0 ∨ 0 ∈ Nat.digits b n)
    rwa [Finset.card_range] at h
  rw [← hcompl]
  congr 1
  symm
  have hEq : Nset = (Finset.range d).biUnion (fun j => lowNonzero b (j + 1) (b ^ (j + 1) - 1)) := by
    ext n
    simp only [Nset, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, lowNonzero]
    constructor
    · rintro ⟨hn_le, hn_zl⟩
      have hn0 : n ≠ 0 := fun h => hn_zl (Or.inl h)
      have h0not : 0 ∉ Nat.digits b n := fun h => hn_zl (Or.inr h)
      have hn_lt_bd : n < b ^ d := by
        by_contra hge
        have hn_ge : b ^ d ≤ n := by omega
        have hlen : d < (Nat.digits b n).length := by
          rw [Nat.digits_len b n (by omega) hn0]
          have := (Nat.le_log_iff_pow_le (by omega) hn0).mpr hn_ge
          omega
        have hdig : (Nat.digits b n)[d - 1] = 0 := by
          rw [getElem_digits_eq hb (by omega)]
          have hpow : b ^ d = b * b ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
          have hsub_lt : n - b ^ d < b ^ (d - 1) := by
            have := pow_pos (by omega : 0 < b) (d - 1); omega
          have hn_eq : n = (n - b ^ d) + b * b ^ (d - 1) := by rw [← hpow]; omega
          rw [hn_eq, Nat.add_mul_div_right _ _ (pow_pos (by omega) (d - 1)),
              Nat.div_eq_of_lt hsub_lt, zero_add, Nat.mod_self]
        exact h0not (hdig ▸ List.getElem_mem (by omega))
      let j := Nat.log b n
      have hj_lt : j < d := (Nat.log_lt_iff_lt_pow (by omega) hn0).mpr hn_lt_bd
      refine ⟨j, hj_lt, ?_, ?_⟩
      · have h1 : n < b ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < b) n
        have h2 := pow_pos (by omega : 0 < b) (j + 1)
        omega
      · intro p hp
        have hlen : (Nat.digits b n).length = j + 1 := Nat.digits_len b n (by omega) hn0
        rw [← getElem_digits_eq hb (by omega)]
        intro h0
        exact h0not (h0 ▸ List.getElem_mem (by omega))
    · rintro ⟨j, hj_lt, hn_lt, hn_nz⟩
      have hbj1_le : b ^ (j + 1) ≤ b ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hbj1_pos : 0 < b ^ (j + 1) := pow_pos (by omega) (j + 1)
      have hn_lt_j1 : n < b ^ (j + 1) := by omega
      have htop : (n / b ^ j) % b ≠ 0 := hn_nz j (by omega)
      have hn_ge_bj : b ^ j ≤ n := by
        by_contra hlt
        have hdiv : n / b ^ j = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv, Nat.zero_mod] at htop
        exact htop rfl
      have hn0 : n ≠ 0 := by have := pow_pos (by omega : 0 < b) j; omega
      have hlog_eq : Nat.log b n = j := by
        have h1 : j ≤ Nat.log b n := (Nat.le_log_iff_pow_le (by omega) hn0).mpr hn_ge_bj
        have h2 : Nat.log b n < j + 1 := (Nat.log_lt_iff_lt_pow (by omega) hn0).mpr hn_lt_j1
        omega
      have hlen : (Nat.digits b n).length = j + 1 := by
        rw [Nat.digits_len b n (by omega) hn0, hlog_eq]
      refine ⟨by omega, ?_⟩
      rintro (rfl | h0)
      · exact hn0 rfl
      · obtain ⟨p, hp_len, hp_eq⟩ := List.mem_iff_getElem.mp h0
        rw [getElem_digits_eq hb hp_len] at hp_eq
        exact hn_nz p (by omega) hp_eq
  rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => card_lowNonzero_eq b (j + 1) hb
  · intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [lowNonzero, Finset.mem_filter, Finset.mem_range] at hn1 hn2
    have hge1 : b ^ j1 ≤ n := by
      by_contra hlt
      have h0 : (n / b ^ j1) % b = 0 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      exact hn1.2 j1 (by omega) h0
    have hge2 : b ^ j2 ≤ n := by
      by_contra hlt
      have h0 : (n / b ^ j2) % b = 0 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      exact hn2.2 j2 (by omega) h0
    have hlt1 : n < b ^ (j1 + 1) := by have := pow_pos (by omega : 0 < b) (j1 + 1); omega
    have hlt2 : n < b ^ (j2 + 1) := by have := pow_pos (by omega : 0 < b) (j2 + 1); omega
    rcases lt_or_gt_of_ne hne with h | h
    · have : b ^ (j1 + 1) ≤ b ^ j2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have : b ^ (j2 + 1) ≤ b ^ j1 := Nat.pow_le_pow_right (by omega) (by omega)
      omega

private lemma one_sub_pow_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ 1 - (n : ℝ) * x + (n : ℝ) ^ 2 * x ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdiff : (1 - (m : ℝ) * x + (m : ℝ) ^ 2 * x ^ 2 / 2) * (1 - x) ≤
        1 - ((m : ℝ) + 1) * x + ((m : ℝ) + 1) ^ 2 * x ^ 2 / 2 := by
      have hcube : 0 ≤ (m : ℝ) ^ 2 * x ^ 3 / 2 := by positivity
      have hsq : 0 ≤ x ^ 2 / 2 := by positivity
      nlinarith
    exact hmul.trans hdiff

-- Sharp upper bound on N(k) = k + 1 - zeroDigitCount b k for k = c * b^r + d1 * b^(r-1) + r'
private lemma zeroless_card_sharp {b r k : ℕ} (hb : 20 ≤ b) (hr : 2 ≤ r)
    (hk_lo : b ^ r ≤ k) (hk_hi : k < b ^ (r + 1)) :
    let c : ℕ := k / b ^ r
    let rem : ℕ := k % b ^ r
    let d1 : ℕ := rem / b ^ (r - 1)
    let r' : ℕ := rem % b ^ (r - 1)
    k + 1 - zeroDigitCount b k ≤
      (∑ j ∈ Finset.range r, (b - 1) ^ (j + 1)) +
      (c - 1) * (b - 1) ^ r +
      (if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (r - 1) + (r' + 1)) := by
  intro c rem d1 r'
  let Nset := (Finset.range (k + 1)).filter fun n => ¬ (n = 0 ∨ 0 ∈ Nat.digits b n)
  have hN_card : k + 1 - zeroDigitCount b k = Nset.card := by
    unfold zeroDigitCount
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (k + 1))
      (p := fun n => n = 0 ∨ 0 ∈ Nat.digits b n)
    rw [Finset.card_range] at h
    change _ + Nset.card = k + 1 at h
    omega
  rw [hN_card]
  have hc_pos : 1 ≤ c := Nat.div_pos hk_lo (pow_pos (by omega) r)
  have hk_eq : k = c * b ^ r + rem := by
    dsimp only [c, rem]; rw [mul_comm]; exact (Nat.div_add_mod k (b ^ r)).symm
  have hrem_eq : rem = d1 * b ^ (r - 1) + r' := by
    dsimp only [d1, r']; rw [mul_comm]; exact (Nat.div_add_mod rem (b ^ (r - 1))).symm
  have hpow : b ^ r = b * b ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  let N1 := Nset.filter fun n => n < b ^ r
  let N2 := Nset.filter fun n => b ^ r ≤ n ∧ n < c * b ^ r
  let N3 := Nset.filter fun n => c * b ^ r ≤ n
  have hsplit : Nset.card ≤ N1.card + N2.card + N3.card := by
    have hsub : Nset ⊆ N1 ∪ N2 ∪ N3 := by
      intro n hn
      simp only [N1, N2, N3, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : n < b ^ r
      · exact Or.inl (Or.inl ⟨hn, h1⟩)
      · by_cases h2 : n < c * b ^ r
        · exact Or.inl (Or.inr ⟨hn, by omega, h2⟩)
        · exact Or.inr ⟨hn, by omega⟩
    calc Nset.card ≤ (N1 ∪ N2 ∪ N3).card := Finset.card_le_card hsub
      _ ≤ (N1 ∪ N2).card + N3.card := Finset.card_union_le _ _
      _ ≤ N1.card + N2.card + N3.card := by gcongr; exact Finset.card_union_le _ _
  have hN1 : N1.card ≤ ∑ j ∈ Finset.range r, (b - 1) ^ (j + 1) := by
    have hbr_pos : 0 < b ^ r := pow_pos (by omega) r
    have hM := exact_M_on_block (b := b) (d := r) (k := b ^ r - 1) (by omega) (by omega) le_rfl (by omega)
    have hN1_eq : N1.card = b ^ r - zeroDigitCount b (b ^ r - 1) := by
      unfold zeroDigitCount
      have hN1_alt : N1 = (Finset.range (b ^ r)).filter fun n => ¬ (n = 0 ∨ 0 ∈ Nat.digits b n) := by
        ext n
        simp only [N1, Nset, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩
      rw [hN1_alt]
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (b ^ r))
        (p := fun n => n = 0 ∨ 0 ∈ Nat.digits b n)
      rw [Finset.card_range] at hc
      rw [show b ^ r - 1 + 1 = b ^ r by omega]
      omega
    omega
  have hN2 : N2.card ≤ (c - 1) * (b - 1) ^ r := by
    let g : ℕ → ℕ × ℕ := fun n => (n / b ^ r, n % b ^ r)
    have hsub : N2.image g ⊆ Finset.Icc 1 (c - 1) ×ˢ lowNonzero b r (b ^ r - 1) := by
      intro pr hpr
      rcases Finset.mem_image.mp hpr with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
      have hn0 : n ≠ 0 := fun h => hn.1.2 (Or.inl h)
      have h0not : 0 ∉ Nat.digits b n := fun h => hn.1.2 (Or.inr h)
      rw [Finset.mem_product, Finset.mem_Icc]
      dsimp only [g]
      have hbr_pos : 0 < b ^ r := pow_pos (by omega) r
      have hq_lo : 1 ≤ n / b ^ r := Nat.div_pos hn.2.1 hbr_pos
      have hq_hi : n / b ^ r < c := (Nat.div_lt_iff_lt_mul hbr_pos).mpr hn.2.2
      refine ⟨⟨hq_lo, by omega⟩, ?_⟩
      rw [lowNonzero, Finset.mem_filter, Finset.mem_range]
      have hmod_lt : n % b ^ r < b ^ r := Nat.mod_lt n hbr_pos
      refine ⟨by omega, fun p hp => ?_⟩
      have hlen : r < (Nat.digits b n).length := by
        rw [Nat.digits_len b n (by omega) hn0]
        have := (Nat.le_log_iff_pow_le (by omega) hn0).mpr hn.2.1
        omega
      have hmod_eq : (n % b ^ r / b ^ p) % b = (n / b ^ p) % b := by
        have h1 : b ^ r = b ^ (r - p) * b ^ p := by rw [← pow_add, Nat.sub_add_cancel hp.le]
        rw [h1, Nat.mod_mul_left_div_self]
        exact Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))
      rw [hmod_eq, ← getElem_digits_eq (by omega) (by omega)]
      intro h0; exact h0not (h0 ▸ List.getElem_mem (by omega))
    have hinj : Set.InjOn g (N2 : Set ℕ) := by
      intro x _ y _ hEq
      have h1 : x / b ^ r = y / b ^ r := congrArg Prod.fst hEq
      have h2 : x % b ^ r = y % b ^ r := congrArg Prod.snd hEq
      have hx : x = b ^ r * (x / b ^ r) + x % b ^ r := (Nat.div_add_mod x (b ^ r)).symm
      have hy : y = b ^ r * (y / b ^ r) + y % b ^ r := (Nat.div_add_mod y (b ^ r)).symm
      rw [hx, hy, h1, h2]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Icc, card_lowNonzero_eq b r (by omega)] at hcard
    have hcc : c - 1 + 1 - 1 = c - 1 := by omega
    rwa [hcc] at hcard
  have hN3 : N3.card ≤ if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (r - 1) + (r' + 1) := by
    have hbr1_pos : 0 < b ^ (r - 1) := pow_pos (by omega) (r - 1)
    have hno_zero_d1 : ∀ n ∈ N3, b ^ (r - 1) ≤ n - c * b ^ r := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
      have hn0 : n ≠ 0 := fun h => hn.1.2 (Or.inl h)
      have h0not : 0 ∉ Nat.digits b n := fun h => hn.1.2 (Or.inr h)
      have hge_br : b ^ r ≤ n := le_trans (by have := Nat.mul_le_mul_right (b ^ r) hc_pos; omega) hn.2
      have hlen : r < (Nat.digits b n).length := by
        rw [Nat.digits_len b n (by omega) hn0]
        have := (Nat.le_log_iff_pow_le (by omega) hn0).mpr hge_br
        omega
      by_contra hlt
      have hdiv_eq : n / b ^ (r - 1) = c * b := by
        have hn_eq : n = (n - c * b ^ r) + (c * b) * b ^ (r - 1) := by
          rw [mul_assoc, ← hpow]; omega
        rw [hn_eq, Nat.add_mul_div_right _ _ hbr1_pos, Nat.div_eq_of_lt (by omega), zero_add]
      have hdig : (Nat.digits b n)[r - 1] = 0 := by
        rw [getElem_digits_eq (by omega) (by omega), hdiv_eq, Nat.mul_mod_left]
      exact h0not (hdig ▸ List.getElem_mem (by omega))
    split_ifs with hd1
    · have hrem_lt : rem < b ^ (r - 1) := by
        rcases Nat.div_eq_zero_iff.mp hd1 with h | h
        · exact absurd h hbr1_pos.ne'
        · exact h
      have hEmpty : N3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have h1 := hno_zero_d1 n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
        omega
      rw [hEmpty, Finset.card_empty]
    · let N3a := N3.filter fun n => n < c * b ^ r + d1 * b ^ (r - 1)
      let N3b := N3.filter fun n => c * b ^ r + d1 * b ^ (r - 1) ≤ n
      have hsp3 : N3.card ≤ N3a.card + N3b.card := by
        have hsub : N3 ⊆ N3a ∪ N3b := by
          intro n hn; simp only [N3a, N3b, Finset.mem_union, Finset.mem_filter]
          by_cases h : n < c * b ^ r + d1 * b ^ (r - 1)
          · exact Or.inl ⟨hn, h⟩
          · exact Or.inr ⟨hn, by omega⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hN3b : N3b.card ≤ r' + 1 := by
        have hsub : N3b ⊆ Finset.Icc (c * b ^ r + d1 * b ^ (r - 1)) k := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
          exact Finset.mem_Icc.mpr ⟨hn.2, by omega⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have hk_sum : k = c * b ^ r + d1 * b ^ (r - 1) + r' := by
          rw [hk_eq, hrem_eq]; ring
        have hdiff : k + 1 - (c * b ^ r + d1 * b ^ (r - 1)) = r' + 1 := by
          rw [hk_sum, add_assoc, Nat.add_sub_cancel_left]
        rwa [hdiff] at hc
      have hN3a : N3a.card ≤ (d1 - 1) * (b - 1) ^ (r - 1) := by
        let g : ℕ → ℕ × ℕ := fun n => ((n - c * b ^ r) / b ^ (r - 1), n % b ^ (r - 1))
        have hsub : N3a.image g ⊆ Finset.Icc 1 (d1 - 1) ×ˢ lowNonzero b (r - 1) (b ^ (r - 1) - 1) := by
          intro pr hpr
          rcases Finset.mem_image.mp hpr with ⟨n, hn, rfl⟩
          have hn3 : n ∈ N3 := (Finset.mem_filter.mp hn).1
          have hge1 := hno_zero_d1 n hn3
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
          have hn0 : n ≠ 0 := fun h => hn.1.1.2 (Or.inl h)
          have h0not : 0 ∉ Nat.digits b n := fun h => hn.1.1.2 (Or.inr h)
          have hge_br : b ^ r ≤ n := le_trans (by have := Nat.mul_le_mul_right (b ^ r) hc_pos; omega) hn.1.2
          have hlen : r < (Nat.digits b n).length := by
            rw [Nat.digits_len b n (by omega) hn0]
            have := (Nat.le_log_iff_pow_le (by omega) hn0).mpr hge_br
            omega
          rw [Finset.mem_product, Finset.mem_Icc]
          dsimp only [g]
          have hq_lo : 1 ≤ (n - c * b ^ r) / b ^ (r - 1) := Nat.div_pos hge1 hbr1_pos
          have hq_hi : (n - c * b ^ r) / b ^ (r - 1) < d1 :=
            (Nat.div_lt_iff_lt_mul hbr1_pos).mpr (by omega)
          refine ⟨⟨hq_lo, by omega⟩, ?_⟩
          rw [lowNonzero, Finset.mem_filter, Finset.mem_range]
          refine ⟨by have := Nat.mod_lt n hbr1_pos; omega, fun p hp => ?_⟩
          have hmod_eq : (n % b ^ (r - 1) / b ^ p) % b = (n / b ^ p) % b := by
            have h1 : b ^ (r - 1) = b ^ (r - 1 - p) * b ^ p := by
              rw [← pow_add, Nat.sub_add_cancel hp.le]
            rw [h1, Nat.mod_mul_left_div_self]
            exact Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))
          rw [hmod_eq, ← getElem_digits_eq (by omega) (by omega)]
          intro h0; exact h0not (h0 ▸ List.getElem_mem (by omega))
        have hinj : Set.InjOn g (N3a : Set ℕ) := by
          intro x hx y hy hEq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx hy
          have h1 : (x - c * b ^ r) / b ^ (r - 1) = (y - c * b ^ r) / b ^ (r - 1) := congrArg Prod.fst hEq
          have h2 : x % b ^ (r - 1) = y % b ^ (r - 1) := congrArg Prod.snd hEq
          have hmod_sub : ∀ z, c * b ^ r ≤ z → (z - c * b ^ r) % b ^ (r - 1) = z % b ^ (r - 1) := by
            intro z hz
            have hz_eq : z = (z - c * b ^ r) + (c * b) * b ^ (r - 1) := by
              rw [mul_assoc, ← hpow]; omega
            conv_rhs => rw [hz_eq, Nat.add_mul_mod_self_right]
          have hx_sub : x - c * b ^ r = b ^ (r - 1) * ((x - c * b ^ r) / b ^ (r - 1)) + x % b ^ (r - 1) := by
            rw [← hmod_sub x hx.1.2]; exact (Nat.div_add_mod _ _).symm
          have hy_sub : y - c * b ^ r = b ^ (r - 1) * ((y - c * b ^ r) / b ^ (r - 1)) + y % b ^ (r - 1) := by
            rw [← hmod_sub y hy.1.2]; exact (Nat.div_add_mod _ _).symm
          have hsub_eq : x - c * b ^ r = y - c * b ^ r := by rw [hx_sub, hy_sub, h1, h2]
          omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Icc,
            card_lowNonzero_eq b (r - 1) (by omega)] at hc
        have hd1c : d1 - 1 + 1 - 1 = d1 - 1 := by omega
        rwa [hd1c] at hc
      omega
  omega

private lemma sum_bm1_pow_le (b r : ℕ) (hb_1000 : 1000 ≤ b) (hr2 : 2 ≤ r) :
    (∑ j ∈ Finset.range r, ((b - 1 : ℕ) : ℝ) ^ (j + 1)) ≤
    ((b - 1 : ℕ) : ℝ) ^ r + ((b - 1 : ℕ) : ℝ) ^ (r - 1) + 2 * (b : ℝ) ^ (r - 2) := by
  have hsp1 : Finset.range r = insert (r - 1) (Finset.range (r - 1)) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.range_add_one]
  have hsp2 : Finset.range (r - 1) = insert (r - 2) (Finset.range (r - 2)) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, Finset.range_add_one]
  rw [hsp1, Finset.sum_insert (Finset.notMem_range_self),
      hsp2, Finset.sum_insert (Finset.notMem_range_self)]
  rw [show r - 1 + 1 = r by omega, show r - 2 + 1 = r - 1 by omega]
  have htail : (∑ j ∈ Finset.range (r - 2), ((b - 1 : ℕ) : ℝ) ^ (j + 1)) ≤ 2 * (b : ℝ) ^ (r - 2) := by
    have hgeom : ∀ n : ℕ, (((b - 1 : ℕ) : ℝ) - 1) * (∑ j ∈ Finset.range n, ((b - 1 : ℕ) : ℝ) ^ (j + 1)) =
        ((b - 1 : ℕ) : ℝ) ^ (n + 1) - ((b - 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]; ring
    have h1 := hgeom (r - 2)
    have hbm1_le : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; linarith
    have hbm1_ge : (900 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      have : (1000 : ℝ) ≤ b := by exact_mod_cast hb_1000
      linarith
    have hratio : ((b - 1 : ℕ) : ℝ) ≤ 2 * (((b - 1 : ℕ) : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      have : (1000 : ℝ) ≤ b := by exact_mod_cast hb_1000
      linarith
    have hpow_le : ((b - 1 : ℕ) : ℝ) ^ (r - 2 + 1) ≤ ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (r - 2) := by
      rw [pow_succ']
      gcongr
    have hmul : (((b - 1 : ℕ) : ℝ) - 1) * (∑ j ∈ Finset.range (r - 2), ((b - 1 : ℕ) : ℝ) ^ (j + 1)) ≤
        (((b - 1 : ℕ) : ℝ) - 1) * (2 * (b : ℝ) ^ (r - 2)) := by
      rw [h1]
      have hstep : ((b - 1 : ℕ) : ℝ) * (b : ℝ) ^ (r - 2) ≤
          2 * (((b - 1 : ℕ) : ℝ) - 1) * (b : ℝ) ^ (r - 2) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  linarith

private lemma main_H3_below {δ θ : ℝ} (hδ0 : 0 < δ)
    {b m d : ℕ} (hb_1000 : 1000 ≤ b)
    (hlogb_big : 40 / δ < Real.log (b : ℝ)) (hlogb_40 : (320 : ℝ) < Real.log (b : ℝ))
    (hth_lo : 1 / 2 + δ ≤ θ) (hd_eq : d = m + 1)
    (hb_eq_sq : (b : ℝ) = ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))
    (hd_ge_100 : 100 ≤ d)
    {k : ℕ} (hk2 : 2 < k) (hkL : k ≤ b ^ d - 1) :
    (zeroDigitCount b k : ℝ) < (k : ℝ) / (Real.log (k : ℝ) + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have hm_99 : (99 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 99 ≤ m by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  by_cases hkb : k < b
  · have hz : (zeroDigitCount b k : ℝ) ≤ 1 := by
      have h := zeroDigitCount_le_union (b := b) (r := 0) (k := k) (by omega) (by simpa using hkb)
      simpa using h
    have hlog_lt : Real.log (k : ℝ) + 1 < (k : ℝ) := by
      have h1 : Real.log ((k : ℝ) / 2) ≤ (k : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_pos.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 < 1 := by
        have := Real.exp_one_gt_d9
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (by norm_num) (by linarith)
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    have h1_lt : (1 : ℝ) < (k : ℝ) / (Real.log (k : ℝ) + 1) := (one_lt_div (by linarith)).mpr hlog_lt
    linarith
  · let r : ℕ := Nat.log b k
    have hr1 : 1 ≤ r := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using (show b ≤ k by omega))
    have hr_le : r ≤ d - 1 := by
      have hlt : k < b ^ d := by
        have : 0 < b ^ d := pow_pos (by omega) d
        omega
      have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      omega
    have hk_lt : k < b ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) k
    have hz := zeroDigitCount_le_union (b := b) (r := r) (k := k) (by omega) hk_lt
    have hlog_le : Real.log (k : ℝ) ≤ ((r : ℝ) + 1) * Real.log (b : ℝ) := by
      have h1 : (k : ℝ) ≤ (b : ℝ) ^ (r + 1) := by exact_mod_cast hk_lt.le
      have h2 := Real.log_le_log hk_pos h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hdiv_mono : (k : ℝ) / (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) ≤ (k : ℝ) / (Real.log (k : ℝ) + 1) :=
      div_le_div_of_nonneg_left hk_pos.le (by linarith) (by linarith)
    suffices h : 1 + (r : ℝ) * ((k : ℝ) / (b : ℝ)) < (k : ℝ) / (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) by linarith
    rw [lt_div_iff₀ (by positivity)]
    by_cases hrm : r = d - 1
    · have hrm_eq : r = m := by omega
      have hrm_r : (r : ℝ) = (m : ℝ) := by exact_mod_cast hrm_eq
      rw [hrm_r]
      have hk_ge_bm : (b : ℝ) ^ 2 ≤ (k : ℝ) := by
        have h1 : b ^ m ≤ k := by rw [← hrm_eq]; exact Nat.pow_log_le_self b (by omega)
        have h2 : b ^ 2 ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h2 h1
      have h1_small : ((m : ℝ) + 1) * Real.log (b : ℝ) + 1 ≤ (k : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ hb_pos]
        have hmq : (m : ℝ) + 2 ≤ ((m : ℝ) + θ) ^ 2 := by nlinarith only [hm_99, hth_lo, hδ0]
        have h1 : ((m : ℝ) + 1) * Real.log (b : ℝ) + 1 ≤ (b : ℝ) := by
          have : ((m : ℝ) + 1) * Real.log (b : ℝ) + 1 ≤ ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) := by
            nlinarith only [hmq, hlogb_40]
          linarith only [this, hb_eq_sq]
        have hb1000 : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_1000
        nlinarith only [h1, hk_ge_bm, hb1000]
      have hmargin : ((m : ℝ) * (((m : ℝ) + 1) * Real.log (b : ℝ) + 1) + 1) < (b : ℝ) := by
        have hquad : (m : ℝ) * ((m : ℝ) + 1) + 2 * δ * (m : ℝ) ≤ ((m : ℝ) + θ) ^ 2 := by
          nlinarith only [hm_99, hth_lo, hδ0]
        have hmul_log : ((m : ℝ) * ((m : ℝ) + 1) + 2 * δ * (m : ℝ)) * Real.log (b : ℝ) ≤
            ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) :=
          mul_le_mul_of_nonneg_right hquad hlogb_pos.le
        have hdl : 40 < δ * Real.log (b : ℝ) := by rw [div_lt_iff₀ hδ0] at hlogb_big; linarith
        have hgap : (m : ℝ) + 1 < 2 * δ * (m : ℝ) * Real.log (b : ℝ) := by
          nlinarith only [hdl, hm_99]
        linarith only [hmul_log, hgap, hb_eq_sq]
      have hmul : (m : ℝ) * ((k : ℝ) / (b : ℝ)) * (((m : ℝ) + 1) * Real.log (b : ℝ) + 1) +
          (k : ℝ) / (b : ℝ) < (k : ℝ) := by
        have hrew : (m : ℝ) * ((k : ℝ) / (b : ℝ)) * (((m : ℝ) + 1) * Real.log (b : ℝ) + 1) + (k : ℝ) / (b : ℝ) =
            ((m : ℝ) * (((m : ℝ) + 1) * Real.log (b : ℝ) + 1) + 1) / (b : ℝ) * (k : ℝ) := by ring
        rw [hrew]
        have hlt1 : ((m : ℝ) * (((m : ℝ) + 1) * Real.log (b : ℝ) + 1) + 1) / (b : ℝ) < 1 :=
          (div_lt_one hb_pos).mpr hmargin
        nlinarith only [hlt1, hk_pos]
      linarith only [h1_small, hmul]
    · have hr_lt_m : r + 1 ≤ m := by omega
      have hk_ge_b : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show b ≤ k by omega)
      have h1_le : ((r : ℝ) + 1) * Real.log (b : ℝ) + 1 ≤
          (k : ℝ) / (b : ℝ) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr hk_ge_b
        exact le_mul_of_one_le_left (by positivity) h1
      have hmargin : ((r : ℝ) + 1) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) < (b : ℝ) := by
        have hrm_r : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_lt_m
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hquad : ((r : ℝ) + 1) ^ 2 + (m : ℝ) ≤ ((m : ℝ) + θ) ^ 2 := by
          nlinarith only [hrm_r, hr_nn, hm_99, hth_lo, hδ0]
        have hmul_log : (((r : ℝ) + 1) ^ 2 + (m : ℝ)) * Real.log (b : ℝ) ≤
            ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) :=
          mul_le_mul_of_nonneg_right hquad hlogb_pos.le
        have hgap : (r : ℝ) + 1 < (m : ℝ) * Real.log (b : ℝ) := by
          nlinarith only [hrm_r, hm_99, hlogb_40]
        linarith only [hmul_log, hgap, hb_eq_sq]
      have hlt1 : (((r : ℝ) + 1) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1)) / (b : ℝ) < 1 :=
        (div_lt_one hb_pos).mpr hmargin
      have hrew : (k : ℝ) / (b : ℝ) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) +
          (r : ℝ) * ((k : ℝ) / (b : ℝ)) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1) =
          (((r : ℝ) + 1) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1)) / (b : ℝ) * (k : ℝ) := by ring
      have hlt_k : (((r : ℝ) + 1) * (((r : ℝ) + 1) * Real.log (b : ℝ) + 1)) / (b : ℝ) * (k : ℝ) < (k : ℝ) := by
        nlinarith only [hlt1, hk_pos]
      linarith only [h1_le, hrew, hlt_k]

private lemma main_H3_above_eq_coef {δ θ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {b m d : ℕ} (hb_pos : (0 : ℝ) < (b : ℝ))
    (hlogb_big : 40 / δ < Real.log (b : ℝ)) (hlogb_pos : 0 < Real.log (b : ℝ))
    (hth_lo : 1 / 2 + δ ≤ θ) (hth_hi : θ < 3 / 4 - δ)
    (hm_99 : (99 : ℝ) ≤ (m : ℝ)) (hd_real : (d : ℝ) = (m : ℝ) + 1)
    (hb_eq_sq : (b : ℝ) = ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))
    (hd_ge_100 : 100 ≤ d) (hm_ge_40d : 40 / δ < (m : ℝ)) :
    1 / ((d : ℝ) * Real.log (b : ℝ)) + 4 / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 <
      ((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hne : (d : ℝ) * Real.log (b : ℝ) ≠ 0 := (mul_pos hd_pos hlogb_pos).ne'
  have hadd : 1 / ((d : ℝ) * Real.log (b : ℝ)) + 4 / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 =
      ((d : ℝ) * Real.log (b : ℝ) + 4) / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 := by
    rw [add_div, show ((d : ℝ) * Real.log (b : ℝ)) / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 =
        1 / ((d : ℝ) * Real.log (b : ℝ)) by rw [sq, div_mul_eq_div_div, div_self hne]]
  rw [hadd]
  rw [div_lt_div_iff₀ (by positivity) hb_pos]
  rw [congrArg (fun x => ((d : ℝ) * Real.log (b : ℝ) + 4) * x) hb_eq_sq]
  have hdl : 40 < δ * Real.log (b : ℝ) := by rw [div_lt_iff₀ hδ0] at hlogb_big; linarith
  have hdm : 40 < δ * (m : ℝ) := by rw [div_lt_iff₀ hδ0] at hm_ge_40d; linarith
  have hdiff_sq : ((m : ℝ) + θ) ^ 2 + δ * (m : ℝ) ≤ ((d : ℝ) - 1 / 2 - δ / 2) * (d : ℝ) := by
    rw [hd_real]; nlinarith only [hth_hi, hth_lo, hm_99, hδ0, hδ8, hdm]
  have h1 : (((m : ℝ) + θ) ^ 2 + δ * (m : ℝ)) * ((d : ℝ) * (Real.log (b : ℝ)) ^ 2) ≤
      (((d : ℝ) - 1 / 2 - δ / 2) * (d : ℝ)) * ((d : ℝ) * (Real.log (b : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_right hdiff_sq (by positivity)
  have h4_small : 4 * ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) < δ * (m : ℝ) * ((d : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
    have hmt2 : ((m : ℝ) + θ) ^ 2 ≤ 2 * (m : ℝ) * (d : ℝ) := by
      rw [hd_real]; nlinarith only [hth_hi, hth_lo, hm_99, hδ0, hδ8]
    have hpre : 4 * ((m : ℝ) + θ) ^ 2 < δ * (m : ℝ) * (d : ℝ) * Real.log (b : ℝ) := by
      nlinarith only [hmt2, hdl, hm_99, hd_real, hδ0]
    have hmul := mul_lt_mul_of_pos_right hpre hlogb_pos
    linarith only [hmul]
  have hlhs_eq : ((d : ℝ) * Real.log (b : ℝ) + 4) * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ)) =
      ((m : ℝ) + θ) ^ 2 * ((d : ℝ) * (Real.log (b : ℝ)) ^ 2) + 4 * ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) := by ring
  have hrhs_eq : ((d : ℝ) - 1 / 2 - δ / 2) * ((d : ℝ) * Real.log (b : ℝ)) ^ 2 =
      (((d : ℝ) - 1 / 2 - δ / 2) * (d : ℝ)) * ((d : ℝ) * (Real.log (b : ℝ)) ^ 2) := by ring
  linarith only [h1, h4_small, hlhs_eq, hrhs_eq]

private lemma main_H3_above_eq {δ θ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {b m d : ℕ} (hb_1000 : 1000 ≤ b)
    (hlogb_big : 40 / δ < Real.log (b : ℝ)) (hlogb_40 : (320 : ℝ) < Real.log (b : ℝ))
    (hth_lo : 1 / 2 + δ ≤ θ) (hth_hi : θ < 3 / 4 - δ)
    (hd_eq : d = m + 1) (hb_eq_sq : (b : ℝ) = ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))
    (hd_ge_100 : 100 ≤ d) (hm_ge_40d : 40 / δ < (m : ℝ))
    {k : ℕ} (hkU : b ^ d + b ^ (d - 1) - 1 ≤ k) (hk_hi : k < b ^ (d + 1)) :
    (k : ℝ) / Real.log (k : ℝ) + 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 < (zeroDigitCount b k : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have hm_99 : (99 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 99 ≤ m by omega)
  have hd_real : (d : ℝ) = (m : ℝ) + 1 := by rw [hd_eq]; push_cast; ring
  have hbd1_pos : 0 < b ^ (d - 1) := pow_pos (by omega) (d - 1)
  have hk_lo : b ^ d ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < b) d) hk_lo)
  have hsharp := zeroless_card_sharp (b := b) (r := d) (k := k) (by omega) (by omega) hk_lo hk_hi
  dsimp only at hsharp
  set c : ℕ := k / b ^ d
  set rem : ℕ := k % b ^ d
  set d1 : ℕ := rem / b ^ (d - 1)
  set r' : ℕ := rem % b ^ (d - 1)
  have hc_pos : 1 ≤ c := Nat.div_pos hk_lo (pow_pos (by omega) d)
  have hk_eq : k = c * b ^ d + rem := by
    dsimp only [c, rem]; rw [mul_comm]; exact (Nat.div_add_mod k (b ^ d)).symm
  have hrem_eq : rem = d1 * b ^ (d - 1) + r' := by
    dsimp only [d1, r']; rw [mul_comm]; exact (Nat.div_add_mod rem (b ^ (d - 1))).symm
  have hr'_lt : r' < b ^ (d - 1) := Nat.mod_lt rem hbd1_pos
  have hpow_r : b ^ d = b * b ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
  have hMr_le := sum_bm1_pow_le b d hb_1000 (by omega)
  have hinv_b0 : 0 ≤ 1 / (b : ℝ) := by positivity
  have hinv_b1 : 1 / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast (show 1 ≤ b by omega))
  have hbm1_pow : ∀ n : ℕ, ((b - 1 : ℕ) : ℝ) ^ n = (1 - 1 / (b : ℝ)) ^ n * (b : ℝ) ^ n := by
    intro n
    have h1 : ((b - 1 : ℕ) : ℝ) / (b : ℝ) = 1 - 1 / (b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; field_simp [hb_pos.ne']
    rw [← h1, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hz_eq : (zeroDigitCount b k : ℝ) = (k : ℝ) + 1 - ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) := by
    have hle : zeroDigitCount b k ≤ k + 1 := by
      unfold zeroDigitCount
      calc ((Finset.range (k + 1)).filter _).card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
        _ = k + 1 := Finset.card_range _
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; ring
  have hlk_ge : (d : ℝ) * Real.log (b : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : (b : ℝ) ^ d ≤ (k : ℝ) := by exact_mod_cast hk_lo
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hlk_pos : 0 < Real.log (k : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) * Real.log (b : ℝ) := by positivity
    linarith
  have hhi_le : (k : ℝ) / Real.log (k : ℝ) + 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
      (1 / ((d : ℝ) * Real.log (b : ℝ)) + 4 / ((d : ℝ) * Real.log (b : ℝ)) ^ 2) * (k : ℝ) := by
    have h1 : (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) / ((d : ℝ) * Real.log (b : ℝ)) :=
      div_le_div_of_nonneg_left hk_pos.le (by positivity) hlk_ge
    have h2 : 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ 4 * (k : ℝ) / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hlk_ge 2)
    have hrew : (1 / ((d : ℝ) * Real.log (b : ℝ)) + 4 / ((d : ℝ) * Real.log (b : ℝ)) ^ 2) * (k : ℝ) =
        (k : ℝ) / ((d : ℝ) * Real.log (b : ℝ)) + 4 * (k : ℝ) / ((d : ℝ) * Real.log (b : ℝ)) ^ 2 := by ring
    linarith
  have hd_sq_err : (d : ℝ) ^ 2 / (2 * (b : ℝ)) ≤ δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have hdl : 40 < δ * Real.log (b : ℝ) := by rw [div_lt_iff₀ hδ0] at hlogb_big; linarith
    have hd_sq : (d : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + θ) ^ 2 := by nlinarith only [hd_real, hm_99, hth_lo, hδ0]
    have h1 : (d : ℝ) ^ 2 ≤ (δ * Real.log (b : ℝ) / 4) * ((m : ℝ) + θ) ^ 2 := by
      have h4 : (4 : ℝ) ≤ δ * Real.log (b : ℝ) / 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ((m : ℝ) + θ))
      linarith
    have h2 : (δ * Real.log (b : ℝ) / 4) * ((m : ℝ) + θ) ^ 2 =
        δ / 8 * (2 * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))) := by ring
    rw [h2, ← hb_eq_sq] at h1; exact h1
  have hd_lin_err : 4 * (d : ℝ) / (b : ℝ) ≤ δ / 8 := by
    rw [div_le_iff₀ hb_pos]
    have hdl : 40 < δ * Real.log (b : ℝ) := by rw [div_lt_iff₀ hδ0] at hlogb_big; linarith
    have hd_le : 4 * (d : ℝ) ≤ ((m : ℝ) + θ) ^ 2 := by nlinarith only [hd_real, hm_99, hth_lo, hδ0]
    have h1 : 4 * (d : ℝ) ≤ (δ * Real.log (b : ℝ) / 8) * ((m : ℝ) + θ) ^ 2 := by
      have h5 : (1 : ℝ) ≤ δ * Real.log (b : ℝ) / 8 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ((m : ℝ) + θ))
      linarith
    have h2 : (δ * Real.log (b : ℝ) / 8) * ((m : ℝ) + θ) ^ 2 =
        δ / 8 * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ)) := by ring
    rw [h2, ← hb_eq_sq] at h1; exact h1
  have hZ_lb : (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * (k : ℝ) ≤ (zeroDigitCount b k : ℝ) := by
    have hq_d := one_sub_pow_le_quad hinv_b0 hinv_b1 d
    have hq_dm1 := one_sub_pow_le_quad hinv_b0 hinv_b1 (d - 1)
    have hpow_d_lb : ((d : ℝ) - δ / 8) / (b : ℝ) ≤ 1 - (1 - 1 / (b : ℝ)) ^ d := by
      have h1 : (d : ℝ) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 = ((d : ℝ) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) := by ring
      have h2 : ((d : ℝ) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) ≤ (δ / 8) / (b : ℝ) :=
        div_le_div_of_nonneg_right hd_sq_err hb_pos.le
      have h3 : (d : ℝ) * (1 / (b : ℝ)) - (δ / 8) / (b : ℝ) = ((d : ℝ) - δ / 8) / (b : ℝ) := by ring
      linarith only [hq_d, h1, h2, h3]
    have hpow_dm1_lb : ((d : ℝ) - 1 - δ / 8) / (b : ℝ) ≤ 1 - (1 - 1 / (b : ℝ)) ^ (d - 1) := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast] at hq_dm1
      have hsq : ((d : ℝ) - 1) ^ 2 / (2 * (b : ℝ)) ≤ (d : ℝ) ^ 2 / (2 * (b : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
        nlinarith only [hd100]
      have h1 : ((d : ℝ) - 1) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 = (((d : ℝ) - 1) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) := by ring
      have h2 : (((d : ℝ) - 1) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) ≤ (δ / 8) / (b : ℝ) :=
        div_le_div_of_nonneg_right (hsq.trans hd_sq_err) hb_pos.le
      have h3 : ((d : ℝ) - 1) * (1 / (b : ℝ)) - (δ / 8) / (b : ℝ) = ((d : ℝ) - 1 - δ / 8) / (b : ℝ) := by ring
      linarith only [hq_dm1, h1, h2, h3]
    have hsharp_r : ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) ≤
        (c : ℝ) * ((b - 1 : ℕ) : ℝ) ^ d + ((b - 1 : ℕ) : ℝ) ^ (d - 1) + 2 * (b : ℝ) ^ (d - 2) +
        (if d1 = 0 then (0 : ℝ) else ((d1 - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ^ (d - 1) + ((r' : ℝ) + 1)) := by
      have h1 : ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) ≤
          (∑ j ∈ Finset.range d, ((b - 1 : ℕ) : ℝ) ^ (j + 1)) +
          ((c - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ^ d +
          ((if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (d - 1) + (r' + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsharp
      rw [Nat.cast_sub hc_pos, Nat.cast_one] at h1
      have hif : ((if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (d - 1) + (r' + 1) : ℕ) : ℝ) =
          if d1 = 0 then (0 : ℝ) else ((d1 - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ^ (d - 1) + ((r' : ℝ) + 1) := by
        split_ifs <;> push_cast <;> ring
      rw [hif] at h1
      linarith
    have hk_real : (k : ℝ) = (c : ℝ) * (b : ℝ) ^ d + (d1 : ℝ) * (b : ℝ) ^ (d - 1) + (r' : ℝ) := by
      have : k = c * b ^ d + d1 * b ^ (d - 1) + r' := by omega
      exact_mod_cast this
    have hbd2_eq : (b : ℝ) ^ (d - 2) = (b : ℝ) ^ d / (b : ℝ) ^ 2 := by
      have : (b : ℝ) ^ d = (b : ℝ) ^ 2 * (b : ℝ) ^ (d - 2) := by
        rw [← pow_add, show 2 + (d - 2) = d by omega]
      rw [this]; field_simp [hb_pos.ne']
    have hbd1_eq : (b : ℝ) ^ (d - 1) = (b : ℝ) ^ d / (b : ℝ) := by
      have : (b : ℝ) ^ d = (b : ℝ) * (b : ℝ) ^ (d - 1) := by exact_mod_cast hpow_r
      rw [this]; field_simp [hb_pos.ne']
    have hbd_le_k : (b : ℝ) ^ d ≤ (k : ℝ) := by exact_mod_cast hk_lo
    by_cases hc1 : c = 1
    · have hc1_r : (c : ℝ) = 1 := by exact_mod_cast hc1
      rw [hc1_r, one_mul] at hsharp_r hk_real
      by_cases hd1_0 : d1 = 0
      · have hrem_lt : rem < b ^ (d - 1) := by
          rcases Nat.div_eq_zero_iff.mp hd1_0 with h | h
          · exact absurd h hbd1_pos.ne'
          · exact h
        rw [if_pos hd1_0] at hsharp_r
        have hbd1_r : (k : ℝ) = (b : ℝ) ^ d + (b : ℝ) ^ (d - 1) - 1 := by
          have hk_eq1 : k = b ^ d + rem := by rw [hc1, one_mul] at hk_eq; exact hk_eq
          have hkU_eq : k = b ^ d + b ^ (d - 1) - 1 := by omega
          rw [hkU_eq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
        have hbm1_le_bd1 : ((b - 1 : ℕ) : ℝ) ^ (d - 1) ≤ (b : ℝ) ^ (d - 1) := by
          rw [hbm1_pow]
          have : (1 - 1 / (b : ℝ)) ^ (d - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          exact mul_le_of_le_one_left (pow_nonneg hb_pos.le (d - 1)) this
        rw [hbm1_pow d] at hsharp_r
        have h1 : (zeroDigitCount b k : ℝ) ≥
            (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d - 2 * (b : ℝ) ^ (d - 2) := by
          linarith only [hz_eq, hsharp_r, hbd1_r, hbm1_le_bd1]
        have h2 : (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d ≥
            ((d : ℝ) - δ / 8) / (b : ℝ) * (b : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hpow_d_lb (pow_nonneg hb_pos.le d)
        have h3 : (k : ℝ) ≤ (1 + 1 / (b : ℝ)) * (b : ℝ) ^ d := by
          have : (b : ℝ) ^ d + (b : ℝ) ^ d / (b : ℝ) = (1 + 1 / (b : ℝ)) * (b : ℝ) ^ d := by ring
          linarith only [hbd1_r, hbd1_eq, this]
        have h4 : (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * ((1 + 1 / (b : ℝ)) * (b : ℝ) ^ d) ≤
            ((d : ℝ) - δ / 8) / (b : ℝ) * (b : ℝ) ^ d - 2 * (b : ℝ) ^ (d - 2) := by
          rw [hbd2_eq]
          have hrew : ((d : ℝ) - δ / 8) / (b : ℝ) * (b : ℝ) ^ d - 2 * ((b : ℝ) ^ d / (b : ℝ) ^ 2) -
              (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * ((1 + 1 / (b : ℝ)) * (b : ℝ) ^ d) =
              ((1 / 2 + 3 * δ / 8 - ((d : ℝ) + 3 / 2 - δ / 2) / (b : ℝ)) / (b : ℝ)) * (b : ℝ) ^ d := by ring
          have hpos_num : 0 ≤ 1 / 2 + 3 * δ / 8 - ((d : ℝ) + 3 / 2 - δ / 2) / (b : ℝ) := by
            have : ((d : ℝ) + 3 / 2 - δ / 2) / (b : ℝ) ≤ 4 * (d : ℝ) / (b : ℝ) := by
              apply div_le_div_of_nonneg_right _ hb_pos.le
              have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
              linarith only [hd100, hδ0]
            linarith only [this, hd_lin_err, hδ0]
          have hnn : 0 ≤ ((1 / 2 + 3 * δ / 8 - ((d : ℝ) + 3 / 2 - δ / 2) / (b : ℝ)) / (b : ℝ)) * (b : ℝ) ^ d :=
            mul_nonneg (div_nonneg hpos_num hb_pos.le) (pow_nonneg hb_pos.le d)
          linarith only [hrew, hnn]
        have h5 : (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * (k : ℝ) ≤
            (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * ((1 + 1 / (b : ℝ)) * (b : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left h3 (by
            have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
            exact div_nonneg (by linarith only [hd100, hδ8]) hb_pos.le)
        linarith only [h1, h2, h4, h5]
      · rw [if_neg hd1_0] at hsharp_r
        have hd1_ge1 : 1 ≤ d1 := Nat.pos_of_ne_zero hd1_0
        have hd1_lt_b : d1 < b := by
          have hrem_lt : rem < b ^ d := Nat.mod_lt k (pow_pos (by omega) d)
          rw [hpow_r] at hrem_lt
          exact (Nat.div_lt_iff_lt_mul hbd1_pos).mpr hrem_lt
        rw [Nat.cast_sub hd1_ge1, Nat.cast_one, hbm1_pow d, hbm1_pow (d - 1)] at hsharp_r
        let X : ℝ := (b : ℝ) ^ d
        let Y : ℝ := ((d1 : ℝ) - 1) * (b : ℝ) ^ (d - 1)
        have hY_nn : 0 ≤ Y := by
          dsimp [Y]; have h1 : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_ge1
          exact mul_nonneg (by linarith only [h1]) (pow_nonneg hb_pos.le _)
        have hY_lt_X : Y ≤ X := by
          dsimp [X, Y]
          have h1 : (d1 : ℝ) - 1 ≤ (b : ℝ) := by
            have h2 : (d1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hd1_lt_b.le
            linarith only [h2]
          calc ((d1 : ℝ) - 1) * (b : ℝ) ^ (d - 1) ≤ (b : ℝ) * (b : ℝ) ^ (d - 1) :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hb_pos.le _)
            _ = (b : ℝ) ^ d := by exact_mod_cast hpow_r.symm
        have hZ1 : (zeroDigitCount b k : ℝ) ≥
            (1 - (1 - 1 / (b : ℝ)) ^ d) * X + (1 - (1 - 1 / (b : ℝ)) ^ (d - 1)) * Y - 2 * (b : ℝ) ^ (d - 2) := by
          have hbm1_le : (1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1) ≤ (b : ℝ) ^ (d - 1) := by
            have : (1 - 1 / (b : ℝ)) ^ (d - 1) ≤ 1 := pow_le_one₀ (by linarith only [hinv_b1]) (by linarith only [hinv_b0])
            exact mul_le_of_le_one_left (pow_nonneg hb_pos.le (d - 1)) this
          have hk_rew : (k : ℝ) = X + (b : ℝ) ^ (d - 1) + Y + (r' : ℝ) := by
            rw [hk_real]; dsimp [X, Y]; ring
          have hsp : (1 - (1 - 1 / (b : ℝ)) ^ d) * X + (1 - (1 - 1 / (b : ℝ)) ^ (d - 1)) * Y =
              X + Y - (1 - 1 / (b : ℝ)) ^ d * (b : ℝ) ^ d - ((d1 : ℝ) - 1) * ((1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1)) := by
            dsimp [X, Y]; ring
          linarith only [hz_eq, hsharp_r, hbm1_le, hk_rew, hsp]
        have hZ2 : (zeroDigitCount b k : ℝ) ≥
            (((d : ℝ) - δ / 8) / (b : ℝ)) * X + (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * Y - 2 * (b : ℝ) ^ (d - 2) := by
          have h1 := mul_le_mul_of_nonneg_right hpow_d_lb (pow_nonneg hb_pos.le d)
          have h2 := mul_le_mul_of_nonneg_right hpow_dm1_lb hY_nn
          linarith only [hZ1, h1, h2]
        have havg : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (X + Y) ≤
            (((d : ℝ) - δ / 8) / (b : ℝ)) * X + (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * Y := by
          have hdiff : (((d : ℝ) - δ / 8) / (b : ℝ)) * X + (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * Y -
              (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (X + Y) = (1 / (2 * (b : ℝ))) * (X - Y) := by ring
          have hnn : 0 ≤ (1 / (2 * (b : ℝ))) * (X - Y) :=
            mul_nonneg (by positivity) (by linarith only [hY_lt_X])
          linarith only [hdiff, hnn]
        have hk_sub_XY : (k : ℝ) - (X + Y) ≤ 2 * (b : ℝ) ^ (d - 1) := by
          have hr'_le : (r' : ℝ) ≤ (b : ℝ) ^ (d - 1) := by exact_mod_cast hr'_lt.le
          have hk_rew : (k : ℝ) - (X + Y) = (b : ℝ) ^ (d - 1) + (r' : ℝ) := by rw [hk_real]; dsimp [X, Y]; ring
          linarith only [hk_rew, hr'_le]
        have herr_total : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (2 * (b : ℝ) ^ (d - 1)) + 2 * (b : ℝ) ^ (d - 2) ≤
            ((3 * δ / 8) / (b : ℝ)) * (k : ℝ) := by
          rw [hbd1_eq, hbd2_eq]
          have hrew : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (2 * ((b : ℝ) ^ d / (b : ℝ))) +
              2 * ((b : ℝ) ^ d / (b : ℝ) ^ 2) =
              ((2 * (d : ℝ) + 1 - δ / 4) / (b : ℝ) ^ 2) * (b : ℝ) ^ d := by ring
          rw [hrew]
          have hcoef : (2 * (d : ℝ) + 1 - δ / 4) / (b : ℝ) ^ 2 ≤ (3 * δ / 8) / (b : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hb_pos]
            have h1 : 4 * (d : ℝ) ≤ (δ / 8) * (b : ℝ) := by rwa [div_le_iff₀ hb_pos] at hd_lin_err
            have h100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
            nlinarith only [h1, h100, hδ0, hb_pos]
          have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hb_pos.le d)
          have hmul2 := mul_le_mul_of_nonneg_left hbd_le_k (div_nonneg (by linarith only [hδ0] : (0 : ℝ) ≤ 3 * δ / 8) hb_pos.le)
          linarith only [hmul, hmul2]
        have hstep : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (k : ℝ) -
            (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (2 * (b : ℝ) ^ (d - 1)) ≤
            (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (X + Y) := by
          have hpos_c : 0 ≤ ((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ) := by
            have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
            exact div_nonneg (by linarith only [hd100, hδ8]) hb_pos.le
          nlinarith only [hpos_c, hk_sub_XY]
        have hcomb : (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * (k : ℝ) =
            (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (k : ℝ) - ((3 * δ / 8) / (b : ℝ)) * (k : ℝ) := by ring
        linarith only [hZ2, havg, herr_total, hstep, hcomb]
    · have hc2 : 2 ≤ c := by omega
      have hc2_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
      rw [hbm1_pow d, hbm1_pow (d - 1)] at hsharp_r
      have hrem_part : (rem : ℝ) - (if d1 = 0 then (0 : ℝ) else
          ((d1 - 1 : ℕ) : ℝ) * ((1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1)) + ((r' : ℝ) + 1)) ≥
          (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (rem : ℝ) - 2 * (d : ℝ) * (b : ℝ) ^ (d - 2) - 1 := by
        have hrem_r : (rem : ℝ) = (d1 : ℝ) * (b : ℝ) ^ (d - 1) + (r' : ℝ) := by exact_mod_cast hrem_eq
        have hrem_lt_bd : (rem : ℝ) ≤ (b : ℝ) ^ d := by
          exact_mod_cast (Nat.mod_lt k (pow_pos (by omega) d)).le
        split_ifs with hd1_0
        · have h1 : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (rem : ℝ) ≤ (rem : ℝ) := by
            have hlt1 : ((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ) ≤ 1 := by
              rw [div_le_one hb_pos]
              have h1 : 4 * (d : ℝ) ≤ (δ / 8) * (b : ℝ) := by rwa [div_le_iff₀ hb_pos] at hd_lin_err
              nlinarith only [h1, hδ0, hδ8, hb_pos]
            exact mul_le_of_le_one_left (Nat.cast_nonneg rem) hlt1
          have hnn : 0 ≤ 2 * (d : ℝ) * (b : ℝ) ^ (d - 2) + 1 := by positivity
          linarith
        · have hd1_ge1 : 1 ≤ d1 := Nat.pos_of_ne_zero hd1_0
          rw [Nat.cast_sub hd1_ge1, Nat.cast_one]
          let Y : ℝ := ((d1 : ℝ) - 1) * (b : ℝ) ^ (d - 1)
          have hY_nn : 0 ≤ Y := by
            dsimp [Y]; have h1 : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_ge1
            exact mul_nonneg (by linarith only [h1]) (pow_nonneg hb_pos.le _)
          have hdiff_eq : (rem : ℝ) - (((d1 : ℝ) - 1) * ((1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1)) + ((r' : ℝ) + 1)) =
              (b : ℝ) ^ (d - 1) + (1 - (1 - 1 / (b : ℝ)) ^ (d - 1)) * Y - 1 := by
            rw [hrem_r]; dsimp [Y]; ring
          rw [hdiff_eq]
          have h1 := mul_le_mul_of_nonneg_right hpow_dm1_lb hY_nn
          have hbd1_ge_rem : (rem : ℝ) / (b : ℝ) ≤ (b : ℝ) ^ (d - 1) := by
            rw [hbd1_eq]; exact div_le_div_of_nonneg_right hrem_lt_bd hb_pos.le
          have hrem_sub_Y : (rem : ℝ) - Y ≤ 2 * (b : ℝ) ^ (d - 1) := by
            have hr'_le : (r' : ℝ) ≤ (b : ℝ) ^ (d - 1) := by exact_mod_cast hr'_lt.le
            have hsub : (rem : ℝ) - Y = (b : ℝ) ^ (d - 1) + (r' : ℝ) := by rw [hrem_r]; dsimp [Y]; ring
            linarith only [hsub, hr'_le]
          have h2 : (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (rem : ℝ) -
              (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (2 * (b : ℝ) ^ (d - 1)) ≤
              (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * Y := by
            have hpos : 0 ≤ ((d : ℝ) - 1 - δ / 8) / (b : ℝ) := by
              have hd100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
              exact div_nonneg (by linarith only [hd100, hδ8]) hb_pos.le
            nlinarith only [hpos, hrem_sub_Y]
          have h3 : (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (2 * (b : ℝ) ^ (d - 1)) ≤ 2 * (d : ℝ) * (b : ℝ) ^ (d - 2) := by
            rw [hbd1_eq, hbd2_eq]
            have hrew1 : (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (2 * ((b : ℝ) ^ d / (b : ℝ))) =
                (2 * ((d : ℝ) - 1 - δ / 8)) * ((b : ℝ) ^ d / (b : ℝ) ^ 2) := by ring
            rw [hrew1]
            have hle : 2 * ((d : ℝ) - 1 - δ / 8) ≤ 2 * (d : ℝ) := by linarith only [hδ0]
            exact mul_le_mul_of_nonneg_right hle (by positivity)
          have h4 : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (rem : ℝ) ≤
              (rem : ℝ) / (b : ℝ) + (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (rem : ℝ) := by
            have hrew : (rem : ℝ) / (b : ℝ) + (((d : ℝ) - 1 - δ / 8) / (b : ℝ)) * (rem : ℝ) -
                (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (rem : ℝ) = (rem : ℝ) / (2 * (b : ℝ)) := by ring
            have hnn : 0 ≤ (rem : ℝ) / (2 * (b : ℝ)) := by positivity
            linarith only [hrew, hnn]
          linarith only [h1, hbd1_ge_rem, h2, h3, h4]
      have hc_part : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d -
          (1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1) ≥
          (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ d) := by
        have h1 := mul_le_mul_of_nonneg_right hpow_d_lb (by positivity : 0 ≤ (c : ℝ) * (b : ℝ) ^ d)
        have h2 : (1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1) ≤ (b : ℝ) ^ (d - 1) := by
          have : (1 - 1 / (b : ℝ)) ^ (d - 1) ≤ 1 := pow_le_one₀ (by linarith only [hinv_b1]) (by linarith only [hinv_b0])
          exact mul_le_of_le_one_left (pow_nonneg hb_pos.le (d - 1)) this
        have h3 : (b : ℝ) ^ (d - 1) ≤ (1 / (2 * (b : ℝ))) * ((c : ℝ) * (b : ℝ) ^ d) := by
          rw [hbd1_eq]
          have : (b : ℝ) ^ d / (b : ℝ) = (1 / (2 * (b : ℝ))) * (2 * (b : ℝ) ^ d) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2_r (pow_nonneg hb_pos.le d)) (by positivity)
        have hrew : (((d : ℝ) - δ / 8) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ d) -
            (1 / (2 * (b : ℝ))) * ((c : ℝ) * (b : ℝ) ^ d) =
            (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ d) := by ring
        have h1' : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d =
            (1 - (1 - 1 / (b : ℝ)) ^ d) * ((c : ℝ) * (b : ℝ) ^ d) := by ring
        linarith only [h1, h1', h2, h3, hrew]
      have hk_split : (k : ℝ) = (c : ℝ) * (b : ℝ) ^ d + (rem : ℝ) := by exact_mod_cast hk_eq
      have herr_c2 : 2 * (b : ℝ) ^ (d - 2) + 2 * (d : ℝ) * (b : ℝ) ^ (d - 2) ≤ ((3 * δ / 8) / (b : ℝ)) * (k : ℝ) := by
        rw [hbd2_eq]
        have hrew : 2 * ((b : ℝ) ^ d / (b : ℝ) ^ 2) + 2 * (d : ℝ) * ((b : ℝ) ^ d / (b : ℝ) ^ 2) =
            ((2 * (d : ℝ) + 2) / (b : ℝ) ^ 2) * (b : ℝ) ^ d := by ring
        rw [hrew]
        have hcoef : (2 * (d : ℝ) + 2) / (b : ℝ) ^ 2 ≤ (3 * δ / 8) / (b : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hb_pos]
          have h1 : 4 * (d : ℝ) ≤ (δ / 8) * (b : ℝ) := by rwa [div_le_iff₀ hb_pos] at hd_lin_err
          have h100 : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_100
          nlinarith only [h1, h100, hδ0, hb_pos]
        have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hb_pos.le d)
        have hmul2 := mul_le_mul_of_nonneg_left hbd_le_k (div_nonneg (by linarith only [hδ0] : (0 : ℝ) ≤ 3 * δ / 8) hb_pos.le)
        linarith only [hmul, hmul2]
      have hZ_comb : (zeroDigitCount b k : ℝ) ≥
          (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d - (1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1) -
          2 * (b : ℝ) ^ (d - 2) +
          ((rem : ℝ) - (if d1 = 0 then (0 : ℝ) else
            ((d1 - 1 : ℕ) : ℝ) * ((1 - 1 / (b : ℝ)) ^ (d - 1) * (b : ℝ) ^ (d - 1)) + ((r' : ℝ) + 1))) + 1 := by
        have hsp : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ d) * (b : ℝ) ^ d =
            (c : ℝ) * (b : ℝ) ^ d - (c : ℝ) * ((1 - 1 / (b : ℝ)) ^ d * (b : ℝ) ^ d) := by ring
        linarith only [hz_eq, hk_split, hsharp_r, hsp]
      have hrew_sum : (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ d) +
          (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (rem : ℝ) =
          (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (k : ℝ) := by rw [hk_split]; ring
      have hcomb : (((d : ℝ) - 1 / 2 - δ / 2) / (b : ℝ)) * (k : ℝ) =
          (((d : ℝ) - 1 / 2 - δ / 8) / (b : ℝ)) * (k : ℝ) - ((3 * δ / 8) / (b : ℝ)) * (k : ℝ) := by ring
      linarith only [hZ_comb, hc_part, hrem_part, herr_c2, hrew_sum, hcomb]
  have hcoef_lt := main_H3_above_eq_coef hδ0 hδ8 hb_pos hlogb_big hlogb_pos hth_lo hth_hi hm_99 hd_real hb_eq_sq hd_ge_100 hm_ge_40d
  have hmul := mul_lt_mul_of_pos_right hcoef_lt hk_pos
  linarith only [hhi_le, hZ_lb, hmul]

private lemma main_H3_above_gt {θ : ℝ}
    {b m d r k : ℕ} (hb_1000 : 1000 ≤ b)
    (hlogb_40 : (320 : ℝ) < Real.log (b : ℝ))
    (hth_lo : 1 / 2 ≤ θ) (hth_hi : θ < 3 / 4)
    (hd_eq : d = m + 1) (hb_eq_sq : (b : ℝ) = ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))
    (hd_ge_100 : 100 ≤ d) (hrd1 : d + 1 ≤ r)
    (hk_lo : b ^ r ≤ k) (hk_hi : k < b ^ (r + 1)) :
    (k : ℝ) / Real.log (k : ℝ) + 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 < (zeroDigitCount b k : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have hm_99 : (99 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 99 ≤ m by omega)
  have hd_real : (d : ℝ) = (m : ℝ) + 1 := by rw [hd_eq]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < b) r) hk_lo)
  have hsharp := zeroless_card_sharp (b := b) (r := r) (k := k) (by omega) (by omega) hk_lo hk_hi
  dsimp only at hsharp
  set c : ℕ := k / b ^ r
  set rem : ℕ := k % b ^ r
  set d1 : ℕ := rem / b ^ (r - 1)
  set r' : ℕ := rem % b ^ (r - 1)
  have hc_pos : 1 ≤ c := Nat.div_pos hk_lo (pow_pos (by omega) r)
  have hk_eq : k = c * b ^ r + rem := by
    dsimp only [c, rem]; rw [mul_comm]; exact (Nat.div_add_mod k (b ^ r)).symm
  have hrem_eq : rem = d1 * b ^ (r - 1) + r' := by
    dsimp only [d1, r']; rw [mul_comm]; exact (Nat.div_add_mod rem (b ^ (r - 1))).symm
  have hr'_lt : r' < b ^ (r - 1) := Nat.mod_lt rem (pow_pos (by omega) (r - 1))
  have hpow_r : b ^ r = b * b ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  have hMr_le := sum_bm1_pow_le b r hb_1000 (by omega)
  have hinv_b0 : 0 ≤ 1 / (b : ℝ) := by positivity
  have hinv_b1 : 1 / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast (show 1 ≤ b by omega))
  have hbm1_pow : ∀ n : ℕ, ((b - 1 : ℕ) : ℝ) ^ n = (1 - 1 / (b : ℝ)) ^ n * (b : ℝ) ^ n := by
    intro n
    have h1 : ((b - 1 : ℕ) : ℝ) / (b : ℝ) = 1 - 1 / (b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; field_simp [hb_pos.ne']
    rw [← h1, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hz_eq : (zeroDigitCount b k : ℝ) = (k : ℝ) + 1 - ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) := by
    have hle : zeroDigitCount b k ≤ k + 1 := by
      unfold zeroDigitCount
      calc ((Finset.range (k + 1)).filter _).card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
        _ = k + 1 := Finset.card_range _
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; ring
  have hlk_ge : (r : ℝ) * Real.log (b : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : (b : ℝ) ^ r ≤ (k : ℝ) := by exact_mod_cast hk_lo
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlk_pos : 0 < Real.log (k : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) * Real.log (b : ℝ) := by positivity
    linarith
  have hhi_le : (k : ℝ) / Real.log (k : ℝ) + 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
      (1 / ((r : ℝ) * Real.log (b : ℝ)) + 4 / ((r : ℝ) * Real.log (b : ℝ)) ^ 2) * (k : ℝ) := by
    have h1 : (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) / ((r : ℝ) * Real.log (b : ℝ)) :=
      div_le_div_of_nonneg_left hk_pos.le (by positivity) hlk_ge
    have h2 : 4 * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ 4 * (k : ℝ) / ((r : ℝ) * Real.log (b : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (mul_nonneg hr_pos.le hlogb_pos.le) hlk_ge 2)
    have hrew : (1 / ((r : ℝ) * Real.log (b : ℝ)) + 4 / ((r : ℝ) * Real.log (b : ℝ)) ^ 2) * (k : ℝ) =
        (k : ℝ) / ((r : ℝ) * Real.log (b : ℝ)) + 4 * (k : ℝ) / ((r : ℝ) * Real.log (b : ℝ)) ^ 2 := by ring
    linarith
  let t : ℕ := min r (2 * d)
  have ht_le_r : t ≤ r := min_le_left _ _
  have ht_le_2d : t ≤ 2 * d := min_le_right _ _
  have ht_ge : d + 1 ≤ t := le_min hrd1 (by omega)
  have hpow_le_r : (1 - 1 / (b : ℝ)) ^ r ≤ (1 - 1 / (b : ℝ)) ^ t :=
    pow_le_pow_of_le_one (by linarith) (by linarith) ht_le_r
  have hpow_le_rm1 : (1 - 1 / (b : ℝ)) ^ (r - 1) ≤ (1 - 1 / (b : ℝ)) ^ (t - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hq_t := one_sub_pow_le_quad hinv_b0 hinv_b1 t
  have hq_tm1 := one_sub_pow_le_quad hinv_b0 hinv_b1 (t - 1)
  have htm : (t : ℝ) ≤ 4 * (m : ℝ) := by
    have : (t : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast ht_le_2d
    linarith
  have ht_sq_bound : (t : ℝ) ^ 2 / (2 * (b : ℝ)) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    have htsq : (t : ℝ) ^ 2 ≤ 16 * ((m : ℝ) + θ) ^ 2 := by nlinarith only [htm, hm_99, hth_lo]
    have h1 : (t : ℝ) ^ 2 ≤ (Real.log (b : ℝ) / 5) * ((m : ℝ) + θ) ^ 2 := by
      have h16 : (16 : ℝ) ≤ Real.log (b : ℝ) / 5 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h16 (sq_nonneg ((m : ℝ) + θ))
      linarith
    have h2 : (Real.log (b : ℝ) / 5) * ((m : ℝ) + θ) ^ 2 =
        1 / 10 * (2 * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ))) := by ring
    rw [h2, ← hb_eq_sq] at h1; exact h1
  have hZ_lb : (((t : ℝ) - 6 / 5) / (b : ℝ)) * (k : ℝ) ≤ (zeroDigitCount b k : ℝ) := by
    have hsharp_r : ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) ≤
        (c : ℝ) * ((1 - 1 / (b : ℝ)) ^ r * (b : ℝ) ^ r) +
        (1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1) + 2 * (b : ℝ) ^ (r - 2) +
        (if d1 = 0 then (0 : ℝ) else
          ((d1 - 1 : ℕ) : ℝ) * ((1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1)) + ((r' : ℝ) + 1)) := by
      have h1 : ((k + 1 - zeroDigitCount b k : ℕ) : ℝ) ≤
          (∑ j ∈ Finset.range r, ((b - 1 : ℕ) : ℝ) ^ (j + 1)) +
          ((c - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ^ r +
          ((if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (r - 1) + (r' + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsharp
      rw [Nat.cast_sub hc_pos, Nat.cast_one] at h1
      have hif : ((if d1 = 0 then 0 else (d1 - 1) * (b - 1) ^ (r - 1) + (r' + 1) : ℕ) : ℝ) =
          if d1 = 0 then (0 : ℝ) else ((d1 - 1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) ^ (r - 1) + ((r' : ℝ) + 1) := by
        split_ifs <;> push_cast <;> ring
      rw [hif] at h1
      rw [hbm1_pow r, hbm1_pow (r - 1)] at h1 hMr_le
      linarith
    have hbr1_eq : (b : ℝ) ^ (r - 1) = (b : ℝ) ^ r / (b : ℝ) := by
      have : (b : ℝ) ^ r = (b : ℝ) * (b : ℝ) ^ (r - 1) := by exact_mod_cast hpow_r
      rw [this]; field_simp [hb_pos.ne']
    have hbr2_eq : (b : ℝ) ^ (r - 2) = (b : ℝ) ^ r / (b : ℝ) ^ 2 := by
      have : (b : ℝ) ^ r = (b : ℝ) ^ 2 * (b : ℝ) ^ (r - 2) := by
        rw [← pow_add, show 2 + (r - 2) = r by omega]
      rw [this]; field_simp [hb_pos.ne']
    have hpow_t_lb : ((t : ℝ) - 1 / 10) / (b : ℝ) ≤ 1 - (1 - 1 / (b : ℝ)) ^ r := by
      have h1 : (t : ℝ) * (1 / (b : ℝ)) - (t : ℝ) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 ≤ 1 - (1 - 1 / (b : ℝ)) ^ t := by
        linarith only [hq_t]
      have h2 : (t : ℝ) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 = ((t : ℝ) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) := by ring
      have h3 : ((t : ℝ) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) ≤ (1 / 10 : ℝ) / (b : ℝ) :=
        div_le_div_of_nonneg_right ht_sq_bound hb_pos.le
      have h4 : (t : ℝ) * (1 / (b : ℝ)) - (1 / 10 : ℝ) / (b : ℝ) = ((t : ℝ) - 1 / 10) / (b : ℝ) := by ring
      linarith only [hpow_le_r, h1, h2, h3, h4]
    have hpow_tm1_lb : ((t : ℝ) - 11 / 10) / (b : ℝ) ≤ 1 - (1 - 1 / (b : ℝ)) ^ (r - 1) := by
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      rw [hcast] at hq_tm1
      have hsq : ((t : ℝ) - 1) ^ 2 / (2 * (b : ℝ)) ≤ 1 / 10 := by
        have ht100 : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 100 ≤ t by omega)
        have : ((t : ℝ) - 1) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith only [ht100]
        exact (div_le_div_of_nonneg_right this (by positivity)).trans ht_sq_bound
      have h1 : ((t : ℝ) - 1) * (1 / (b : ℝ)) - ((t : ℝ) - 1) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 ≤
          1 - (1 - 1 / (b : ℝ)) ^ (t - 1) := by linarith only [hq_tm1]
      have h2 : ((t : ℝ) - 1) ^ 2 * (1 / (b : ℝ)) ^ 2 / 2 = (((t : ℝ) - 1) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) := by ring
      have h3 : (((t : ℝ) - 1) ^ 2 / (2 * (b : ℝ))) / (b : ℝ) ≤ (1 / 10 : ℝ) / (b : ℝ) :=
        div_le_div_of_nonneg_right hsq hb_pos.le
      have h4 : ((t : ℝ) - 1) * (1 / (b : ℝ)) - (1 / 10 : ℝ) / (b : ℝ) = ((t : ℝ) - 11 / 10) / (b : ℝ) := by ring
      linarith only [hpow_le_rm1, h1, h2, h3, h4]
    have hk_split : (k : ℝ) = (c : ℝ) * (b : ℝ) ^ r + (rem : ℝ) := by exact_mod_cast hk_eq
    have hrem_r : (rem : ℝ) = (d1 : ℝ) * (b : ℝ) ^ (r - 1) + (r' : ℝ) := by exact_mod_cast hrem_eq
    have hrem_part : (rem : ℝ) - (if d1 = 0 then (0 : ℝ) else
        ((d1 - 1 : ℕ) : ℝ) * ((1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1)) + ((r' : ℝ) + 1)) ≥
        (((t : ℝ) - 6 / 5) / (b : ℝ)) * (rem : ℝ) - 2 * (t : ℝ) * (b : ℝ) ^ (r - 2) - 1 := by
      have hrem_lt_br : (rem : ℝ) ≤ (b : ℝ) ^ r := by exact_mod_cast (Nat.mod_lt k (pow_pos (by omega) r)).le
      split_ifs with hd1_0
      · have h1 : (((t : ℝ) - 6 / 5) / (b : ℝ)) * (rem : ℝ) ≤ (rem : ℝ) := by
          have hlt1 : ((t : ℝ) - 6 / 5) / (b : ℝ) ≤ 1 := by
            rw [div_le_one hb_pos]
            have hle1 : (t : ℝ) - 6 / 5 ≤ ((m : ℝ) + θ) ^ 2 := by nlinarith only [htm, hm_99, hth_lo]
            have hle : (t : ℝ) - 6 / 5 ≤ ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) := by
              nlinarith only [hle1, hlogb_40, sq_nonneg ((m : ℝ) + θ)]
            linarith only [hle, hb_eq_sq]
          exact mul_le_of_le_one_left (Nat.cast_nonneg rem) hlt1
        have hnn : 0 ≤ 2 * (t : ℝ) * (b : ℝ) ^ (r - 2) + 1 := by positivity
        linarith only [h1, hnn]
      · have hd1_ge1 : 1 ≤ d1 := Nat.pos_of_ne_zero hd1_0
        rw [Nat.cast_sub hd1_ge1, Nat.cast_one]
        let Y : ℝ := ((d1 : ℝ) - 1) * (b : ℝ) ^ (r - 1)
        have hY_nn : 0 ≤ Y := by
          dsimp [Y]; have h1 : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_ge1
          exact mul_nonneg (by linarith only [h1]) (pow_nonneg hb_pos.le _)
        have hdiff_eq : (rem : ℝ) - (((d1 : ℝ) - 1) * ((1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1)) + ((r' : ℝ) + 1)) =
            (b : ℝ) ^ (r - 1) + (1 - (1 - 1 / (b : ℝ)) ^ (r - 1)) * Y - 1 := by
          rw [hrem_r]; dsimp [Y]; ring
        rw [hdiff_eq]
        have h1 := mul_le_mul_of_nonneg_right hpow_tm1_lb hY_nn
        have hbr1_ge_rem : (rem : ℝ) / (b : ℝ) ≤ (b : ℝ) ^ (r - 1) := by
          rw [hbr1_eq]; exact div_le_div_of_nonneg_right hrem_lt_br hb_pos.le
        have hrem_sub_Y : (rem : ℝ) - Y ≤ 2 * (b : ℝ) ^ (r - 1) := by
          have hr'_le : (r' : ℝ) ≤ (b : ℝ) ^ (r - 1) := by exact_mod_cast hr'_lt.le
          have hsub : (rem : ℝ) - Y = (b : ℝ) ^ (r - 1) + (r' : ℝ) := by rw [hrem_r]; dsimp [Y]; ring
          linarith only [hsub, hr'_le]
        have h2 : (((t : ℝ) - 11 / 10) / (b : ℝ)) * (rem : ℝ) -
            (((t : ℝ) - 11 / 10) / (b : ℝ)) * (2 * (b : ℝ) ^ (r - 1)) ≤
            (((t : ℝ) - 11 / 10) / (b : ℝ)) * Y := by
          have hpos : 0 ≤ ((t : ℝ) - 11 / 10) / (b : ℝ) := by
            have ht100 : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 100 ≤ t by omega)
            exact div_nonneg (by linarith only [ht100]) hb_pos.le
          nlinarith only [hpos, hrem_sub_Y]
        have h3 : (((t : ℝ) - 11 / 10) / (b : ℝ)) * (2 * (b : ℝ) ^ (r - 1)) ≤ 2 * (t : ℝ) * (b : ℝ) ^ (r - 2) := by
          rw [hbr1_eq, hbr2_eq]
          have hrew1 : (((t : ℝ) - 11 / 10) / (b : ℝ)) * (2 * ((b : ℝ) ^ r / (b : ℝ))) =
              (2 * ((t : ℝ) - 11 / 10)) * ((b : ℝ) ^ r / (b : ℝ) ^ 2) := by ring
          rw [hrew1]
          exact mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
        have h4 : (((t : ℝ) - 6 / 5) / (b : ℝ)) * (rem : ℝ) ≤
            (rem : ℝ) / (b : ℝ) + (((t : ℝ) - 11 / 10) / (b : ℝ)) * (rem : ℝ) := by
          have hrew : (rem : ℝ) / (b : ℝ) + (((t : ℝ) - 11 / 10) / (b : ℝ)) * (rem : ℝ) -
              (((t : ℝ) - 6 / 5) / (b : ℝ)) * (rem : ℝ) = (11 / 10 : ℝ) * (rem : ℝ) / (b : ℝ) := by ring
          have hnn : 0 ≤ (11 / 10 : ℝ) * (rem : ℝ) / (b : ℝ) := by positivity
          linarith only [hrew, hnn]
        linarith only [h1, hbr1_ge_rem, h2, h3, h4]
    have hc_part : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ r) * (b : ℝ) ^ r -
        (1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1) - 2 * (b : ℝ) ^ (r - 2) - 2 * (t : ℝ) * (b : ℝ) ^ (r - 2) ≥
        (((t : ℝ) - 6 / 5) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) := by
      have hc1_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
      have h1 := mul_le_mul_of_nonneg_right hpow_t_lb (by positivity : 0 ≤ (c : ℝ) * (b : ℝ) ^ r)
      have h2 : (1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1) ≤ (1 / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) := by
        have hle1 : (1 - 1 / (b : ℝ)) ^ (r - 1) ≤ 1 := pow_le_one₀ (by linarith only [hinv_b1]) (by linarith only [hinv_b0])
        calc (1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1)
            ≤ 1 * (b : ℝ) ^ (r - 1) := mul_le_mul_of_nonneg_right hle1 (pow_nonneg hb_pos.le (r - 1))
          _ = (1 / (b : ℝ)) * (1 * (b : ℝ) ^ r) := by rw [hbr1_eq]; ring
          _ ≤ (1 / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1_r (pow_nonneg hb_pos.le r)) (by positivity)
      have h3 : 2 * (b : ℝ) ^ (r - 2) + 2 * (t : ℝ) * (b : ℝ) ^ (r - 2) ≤
          ((1 / 10 : ℝ) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) := by
        rw [hbr2_eq]
        have hcoef : (2 + 2 * (t : ℝ)) / (b : ℝ) ^ 2 ≤ (1 / 10 : ℝ) / (b : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hb_pos]
          have h2t1 : 2 + 2 * (t : ℝ) ≤ ((m : ℝ) + θ) ^ 2 := by nlinarith only [htm, hm_99, hth_lo]
          have h2t : 2 + 2 * (t : ℝ) ≤ 1 / 10 * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ)) := by
            nlinarith only [h2t1, hlogb_40, sq_nonneg ((m : ℝ) + θ)]
          have h2tb : 2 + 2 * (t : ℝ) ≤ 1 / 10 * (b : ℝ) := by linarith only [h2t, hb_eq_sq]
          nlinarith only [h2tb, hb_pos]
        have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hb_pos.le r)
        have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1_r (pow_nonneg hb_pos.le r))
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) hb_pos.le)
        have hrew : 2 * ((b : ℝ) ^ r / (b : ℝ) ^ 2) + 2 * (t : ℝ) * ((b : ℝ) ^ r / (b : ℝ) ^ 2) =
            (2 + 2 * (t : ℝ)) / (b : ℝ) ^ 2 * (b : ℝ) ^ r := by ring
        linarith only [hmul, hmul2, hrew]
      have hrew : (((t : ℝ) - 1 / 10) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) -
          (1 / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) - ((1 / 10 : ℝ) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) =
          (((t : ℝ) - 6 / 5) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) := by ring
      have h1' : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ r) * (b : ℝ) ^ r =
          (1 - (1 - 1 / (b : ℝ)) ^ r) * ((c : ℝ) * (b : ℝ) ^ r) := by ring
      linarith only [h1, h1', h2, h3, hrew]
    have hZ_comb : (zeroDigitCount b k : ℝ) ≥
        ((c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ r) * (b : ℝ) ^ r - (1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1) -
          2 * (b : ℝ) ^ (r - 2)) +
        ((rem : ℝ) - (if d1 = 0 then (0 : ℝ) else
          ((d1 - 1 : ℕ) : ℝ) * ((1 - 1 / (b : ℝ)) ^ (r - 1) * (b : ℝ) ^ (r - 1)) + ((r' : ℝ) + 1))) + 1 := by
      have hsp : (c : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ r) * (b : ℝ) ^ r =
          (c : ℝ) * (b : ℝ) ^ r - (c : ℝ) * ((1 - 1 / (b : ℝ)) ^ r * (b : ℝ) ^ r) := by ring
      linarith only [hz_eq, hk_split, hsharp_r, hsp]
    have hrew_sum : (((t : ℝ) - 6 / 5) / (b : ℝ)) * ((c : ℝ) * (b : ℝ) ^ r) +
        (((t : ℝ) - 6 / 5) / (b : ℝ)) * (rem : ℝ) =
        (((t : ℝ) - 6 / 5) / (b : ℝ)) * (k : ℝ) := by rw [hk_split]; ring
    linarith only [hZ_comb, hc_part, hrem_part, hrew_sum]
  have htr_r : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le_r
  have hhi_t : 1 / ((r : ℝ) * Real.log (b : ℝ)) + 4 / ((r : ℝ) * Real.log (b : ℝ)) ^ 2 ≤
      1 / ((t : ℝ) * Real.log (b : ℝ)) + 4 / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have htr_log : (t : ℝ) * Real.log (b : ℝ) ≤ (r : ℝ) * Real.log (b : ℝ) :=
      mul_le_mul_of_nonneg_right htr_r hlogb_pos.le
    have h1 : 1 / ((r : ℝ) * Real.log (b : ℝ)) ≤ 1 / ((t : ℝ) * Real.log (b : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) htr_log
    have h2 : 4 / ((r : ℝ) * Real.log (b : ℝ)) ^ 2 ≤ 4 / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) htr_log 2)
    linarith
  have hcoef_lt : 1 / ((t : ℝ) * Real.log (b : ℝ)) + 4 / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 <
      ((t : ℝ) - 6 / 5) / (b : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hne : (t : ℝ) * Real.log (b : ℝ) ≠ 0 := (mul_pos ht_pos hlogb_pos).ne'
    have hadd : 1 / ((t : ℝ) * Real.log (b : ℝ)) + 4 / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 =
        ((t : ℝ) * Real.log (b : ℝ) + 4) / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 := by
      rw [add_div, show ((t : ℝ) * Real.log (b : ℝ)) / ((t : ℝ) * Real.log (b : ℝ)) ^ 2 =
          1 / ((t : ℝ) * Real.log (b : ℝ)) by rw [sq, div_mul_eq_div_div, div_self hne]]
    rw [hadd]
    rw [div_lt_div_iff₀ (by positivity) hb_pos]
    rw [congrArg (fun x => ((t : ℝ) * Real.log (b : ℝ) + 4) * x) hb_eq_sq]
    have htd1 : (d : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht_ge
    have hdiff_sq : ((m : ℝ) + θ) ^ 2 + (m : ℝ) ≤ ((t : ℝ) - 6 / 5) * (t : ℝ) := by
      rw [hd_real] at htd1; nlinarith only [htd1, hth_hi, hth_lo, hm_99]
    have h1 : (((m : ℝ) + θ) ^ 2 + (m : ℝ)) * ((t : ℝ) * (Real.log (b : ℝ)) ^ 2) ≤
        (((t : ℝ) - 6 / 5) * (t : ℝ)) * ((t : ℝ) * (Real.log (b : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hdiff_sq (by positivity)
    have h4_small : 4 * ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) < (m : ℝ) * ((t : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
      have hmt2 : ((m : ℝ) + θ) ^ 2 ≤ (t : ℝ) * (m : ℝ) := by
        rw [hd_real] at htd1; nlinarith only [htd1, hth_hi, hth_lo, hm_99]
      have hpre : 4 * ((m : ℝ) + θ) ^ 2 < (m : ℝ) * (t : ℝ) * Real.log (b : ℝ) := by
        nlinarith only [hmt2, hlogb_40, hm_99, htd1, hd_real]
      have hmul := mul_lt_mul_of_pos_right hpre hlogb_pos
      linarith
    have hlhs_eq : ((t : ℝ) * Real.log (b : ℝ) + 4) * (((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ)) =
        ((m : ℝ) + θ) ^ 2 * ((t : ℝ) * (Real.log (b : ℝ)) ^ 2) + 4 * ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) := by ring
    have hrhs_eq : ((t : ℝ) - 6 / 5) * ((t : ℝ) * Real.log (b : ℝ)) ^ 2 =
        (((t : ℝ) - 6 / 5) * (t : ℝ)) * ((t : ℝ) * (Real.log (b : ℝ)) ^ 2) := by ring
    linarith only [h1, h4_small, hlhs_eq, hrhs_eq]
  have hmul := mul_lt_mul_of_pos_right (lt_of_le_of_lt hhi_t hcoef_lt) hk_pos
  linarith

theorem main_H3 : OMA.R_oeis_a306526_R2_H2_R1.H3 := by
  unfold OMA.R_oeis_a306526_R2_H2_R1.H3
  dsimp only
  intro δ hδ0 hδ8
  rw [Filter.eventually_atTop]
  obtain ⟨B1, hB1⟩ := exists_nat_gt (Real.exp (40 / δ))
  refine ⟨max B1 1000, fun b hb hwin => ?_⟩
  have hb_B1 : B1 ≤ b := le_trans (le_max_left _ _) hb
  have hb_1000 : 1000 ≤ b := le_trans (le_max_right _ _) hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_big : 40 / δ < Real.log (b : ℝ) := by
    have hgt : Real.exp (40 / δ) < (b : ℝ) := lt_of_lt_of_le hB1 (by exact_mod_cast hb_B1)
    rw [← Real.log_exp (40 / δ)]
    exact Real.log_lt_log (Real.exp_pos _) hgt
  have hlogb_40 : (320 : ℝ) < Real.log (b : ℝ) := by
    have : (320 : ℝ) < 40 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have hexp_cub : ∀ t : ℝ, 0 ≤ t → t ^ 3 / 6 ≤ Real.exp t := by
    intro t ht
    have h := Real.sum_le_exp_of_nonneg ht 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have : 0 ≤ 1 + t + t ^ 2 / 2 := by positivity
    linarith
  let m : ℕ := ⌊phi (b : ℝ)⌋₊
  let θ : ℝ := Int.fract (phi (b : ℝ))
  have hth_lo : 1 / 2 + δ ≤ θ := hwin.1
  have hth_hi : θ < 3 / 4 - δ := hwin.2
  have hphi_nonneg : 0 ≤ phi (b : ℝ) := Real.sqrt_nonneg _
  have hm_eq : phi (b : ℝ) = (m : ℝ) + θ := by
    dsimp only [m, θ]
    have hfl : (⌊phi (b : ℝ)⌋ : ℝ) = (⌊phi (b : ℝ)⌋₊ : ℝ) := by
      have h1 : ⌊phi (b : ℝ)⌋ = (⌊phi (b : ℝ)⌋₊ : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by exact_mod_cast Nat.floor_le hphi_nonneg,
               by exact_mod_cast Nat.lt_floor_add_one (phi (b : ℝ))⟩
      exact_mod_cast h1
    unfold Int.fract
    rw [hfl]; ring
  let d : ℕ := ⌈phi (b : ℝ)⌉₊
  have hd_eq : d = m + 1 := by
    dsimp only [d]
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    rw [hm_eq]
    constructor <;> linarith
  have hb_eq_sq : (b : ℝ) = ((m : ℝ) + θ) ^ 2 * Real.log (b : ℝ) := by
    have hsq : phi (b : ℝ) ^ 2 = (b : ℝ) / Real.log (b : ℝ) :=
      Real.sq_sqrt (div_nonneg hb_pos.le hlogb_pos.le)
    rw [hm_eq] at hsq
    field_simp [hlogb_pos.ne'] at hsq ⊢
    linarith
  have hm_big : 4 * Real.log (b : ℝ) + 20 ≤ (m : ℝ) := by
    have hsq_b : (Real.log (b : ℝ) / 2) ^ 3 / 6 ≤ Real.sqrt (b : ℝ) := by
      have h1 := hexp_cub (Real.log (b : ℝ) / 2) (by linarith)
      have h2 : Real.exp (Real.log (b : ℝ) / 2) = Real.sqrt (b : ℝ) := by
        symm
        rw [Real.sqrt_eq_iff_eq_sq hb_pos.le (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log hb_pos]
      rwa [h2] at h1
    have hsq_b2 : (Real.log (b : ℝ)) ^ 3 / 48 ≤ Real.sqrt (b : ℝ) := by linarith
    have hb_ge_pow : ((Real.log (b : ℝ)) ^ 3 / 48) ^ 2 ≤ (b : ℝ) := by
      have h := mul_self_le_mul_self (by positivity) hsq_b2
      rw [Real.mul_self_sqrt hb_pos.le] at h
      simpa [sq] using h
    have hphi_ge : 5 * Real.log (b : ℝ) ≤ phi (b : ℝ) := by
      unfold phi
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * Real.log (b : ℝ))]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hlogb_pos]
      have hsq : (100000 : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith
      have hcub : (64000 : ℝ) ≤ (Real.log (b : ℝ)) ^ 3 := by nlinarith
      have hpow6 : 25 * (Real.log (b : ℝ)) ^ 3 ≤ ((Real.log (b : ℝ)) ^ 3 / 48) ^ 2 := by
        have : (Real.log (b : ℝ)) ^ 3 * 57600 ≤ (Real.log (b : ℝ)) ^ 3 * (Real.log (b : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      linarith
    linarith
  have hd_ge_100 : 100 ≤ d := by
    have : (100 : ℝ) ≤ (m : ℝ) := by linarith
    have : 100 ≤ m := by exact_mod_cast this
    omega
  have hm_ge_40d : 40 / δ < (m : ℝ) := by linarith
  let L : ℕ := b ^ d - 1
  let U : ℕ := b ^ d + b ^ (d - 1) - 1
  have hbd_big : 1000 < b ^ d := by
    have h1 : b ^ 1 < b ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one] at h1; omega
  have hbd1_pos : 0 < b ^ (d - 1) := pow_pos (by omega) (d - 1)
  refine ⟨L, U, by dsimp [L]; omega, by dsimp [L, U]; omega, ?_, ?_, ?_⟩
  · intro k hk2 hkL
    exact main_H3_below hδ0 hb_1000 hlogb_big hlogb_40 hth_lo hd_eq hb_eq_sq hd_ge_100 hk2 hkL
  · intro k hkU
    have hk_bd : b ^ d ≤ k := by dsimp [U] at hkU; omega
    let r : ℕ := Nat.log b k
    have hrd : d ≤ r := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hk_bd
    have hk_lo : b ^ r ≤ k := Nat.pow_log_le_self b (by omega)
    have hk_hi : k < b ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) k
    by_cases hreq : r = d
    · rw [hreq] at hk_hi
      exact main_H3_above_eq hδ0 hδ8 hb_1000 hlogb_big hlogb_40 hth_lo hth_hi hd_eq hb_eq_sq hd_ge_100 hm_ge_40d hkU hk_hi
    · exact main_H3_above_gt hb_1000 hlogb_40 (by linarith) (by linarith) hd_eq hb_eq_sq hd_ge_100 (by omega) hk_lo hk_hi
  · intro k hkL hkU
    exact exact_M_on_block (b := b) (d := d) (k := k) (by omega) (by omega) hkL hkU

end A306526H3

theorem OMA.solution : OMA.R_oeis_a306526_R2_H2_R1.H3 := A306526H3.main_H3
