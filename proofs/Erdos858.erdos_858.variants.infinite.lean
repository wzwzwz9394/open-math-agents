import FormalConjectures.ErdosProblems.«858»
import Mathlib

namespace OMA.E858
open Filter Real Finset Asymptotics
open scoped Classical Topology

private lemma sum_log_div_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : Real.log (N.factorial : ℝ) = ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ (fun p hp => by
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.2 ⟨hp.1.dvd_factorial.1 hp.2.1, hp.1⟩) _ (fun _ _ => by simp)
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [hfac]; refine sum_le_sum fun p hp => ?_
    have hpp := (Nat.mem_primesLE.1 hp).2
    rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    have hdiv : (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
      have hp' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add (a := N) hpp.pos
      rw [div_sub_one hp'.ne', div_le_iff₀ hp']; linarith
    refine hdiv.trans (Nat.cast_le.2 ?_)
    rcases lt_or_ge N p with h | h
    · simp [Nat.div_eq_of_lt h]
    · rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p N))]
      have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := mem_Ico.2 ⟨le_rfl, by have := Nat.log_pos hpp.one_lt h; omega⟩
      simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hle : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast Nat.factorial_le_pow N)
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [hsplit] at key
  exact le_of_mul_le_mul_left (by nlinarith : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4)) hNr

private noncomputable def mG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

private lemma mG_le (N : ℕ) (hN : 2 ≤ N) :
    mG N - mG 2 ≤ Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    set a := Real.log n; set b := Real.log ((n + 1 : ℕ) : ℝ)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 < a := Real.log_pos (by linarith)
    have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
    have hb : 0 < b := by linarith
    have hstep : (∑ p ∈ Nat.primesLE (n + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p =
        ((∑ p ∈ Nat.primesLE (n + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE n, Real.log p / p) / b := by
      have hs (f : ℕ → ℝ) : ∑ p ∈ Nat.primesLE (n + 1), f p = (∑ p ∈ Nat.primesLE n, f p) + if (n + 1).Prime then f (n + 1) else 0 := by
        rw [Nat.primesLE_succ]; split_ifs with h
        · rw [sum_insert (fun hm => by have := (Nat.mem_primesLE.1 hm).1; omega), add_comm]
        · simp
      rw [hs, hs]; split_ifs with h
      · have hl : 0 < b := Real.log_pos (by exact_mod_cast h.one_lt); field_simp; ring
      · simp
    have hdiff : mG (n + 1) - mG n =
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
      have e : mG (n + 1) - mG n = ((∑ p ∈ Nat.primesLE (n + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) -
          (Real.log b - Real.log a) - ((∑ p ∈ Nat.primesLE (n + 1), Real.log p / p) - b) / b +
          ((∑ p ∈ Nat.primesLE n, Real.log p / p) - a) / a := by simp only [mG]; ring
      rw [e, hstep]; field_simp; ring
    have hlog : (b - a) / b - (Real.log b - Real.log a) ≤ 0 := by
      have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
      rw [inv_div, Real.log_div hb.ne' ha.ne'] at hlo
      have : (b - a) / b = 1 - a / b := by field_simp
      linarith
    have hpos : 0 ≤ 1 / a - 1 / b := sub_nonneg.2 (one_div_le_one_div_of_le ha hab)
    have hS : (∑ p ∈ Nat.primesLE n, Real.log p / p) - a ≤ Real.log 4 := by linarith [sum_log_div_le n]
    have hinc : mG (n + 1) - mG n ≤ Real.log 4 * (1 / a - 1 / b) := by
      rw [hdiff]; nlinarith [mul_le_mul_of_nonneg_right hS hpos]
    calc mG (n + 1) - mG 2 = (mG (n + 1) - mG n) + (mG n - mG 2) := by ring
      _ ≤ _ := add_le_add hinc ih
      _ = _ := by push_cast; ring

private lemma mertens3_lower : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    c / Real.log N ≤ ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) := by
  refine ⟨Real.exp (-(mG 2 + Real.log 4 / Real.log 2 + 1)), Real.exp_pos _, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPpos : 0 < ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) := prod_pos fun p hp => by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le)
    linarith
  have hsum_inv : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) ≤ mG 2 + Real.log 4 / Real.log 2 := by
    have h1 := mG_le N hN
    have h2 : ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N ≤ Real.log 4 / Real.log N :=
      div_le_div_of_nonneg_right (by linarith [sum_log_div_le N]) hlN.le
    have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
        mG 2 + (mG N - mG 2) + ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
      unfold mG; ring
    have e2 : Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) + Real.log 4 / Real.log N = Real.log 4 / Real.log 2 := by ring
    linarith
  have htele : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : Nat.primesLE N ⊆ Icc 2 N := fun p hp => mem_Icc.2 ⟨(Nat.mem_primesLE.1 hp).2.two_le, (Nat.mem_primesLE.1 hp).1⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) hsub fun k hk _ => by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    refine hle.trans ?_
    have hrec : ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), ih]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        push_cast; field_simp [hm0]; ring
    rw [hrec N (by omega)]
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  have hlogP : -∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - 1 ≤ Real.log (∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ))) := by
    rw [Real.log_prod (s := Nat.primesLE N) (f := fun p => (1 - 1 / (p : ℝ))) fun p hp => (by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le)
      linarith : (1 - 1 / (p : ℝ)) ≠ 0)]
    have hs : ∑ p ∈ Nat.primesLE N, (-(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∑ p ∈ Nat.primesLE N, Real.log (1 - 1 / (p : ℝ)) := sum_le_sum fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp; ring
      linarith
    rw [sum_sub_distrib, sum_neg_distrib] at hs; linarith
  rw [show Real.exp (-(mG 2 + Real.log 4 / Real.log 2 + 1)) / Real.log N =
      Real.exp (-(mG 2 + Real.log 4 / Real.log 2 + 1) - Real.log (Real.log N)) by rw [Real.exp_sub, Real.exp_log hlN],
    ← Real.exp_log hPpos]
  exact Real.exp_le_exp.2 (by linarith)

private def period (a : ℕ) := (max 2 a).factorial
private def box (L m : ℕ) := range L ×ˢ ((range m).filter m.Coprime)
private def val (a m : ℕ) (p : ℕ × ℕ) := a * (p.2 + p.1 * m)
private noncomputable def weight (n : ℕ) : ℝ := (1 / (n : ℝ)) / Real.log (max 2 n : ℕ)

private lemma logpos (n : ℕ) : 0 < Real.log (max 2 n : ℕ) :=
  Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 n))

private lemma packing {A : Set ℕ} (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a)
    (s : Finset ℕ) (hs : (s : Set ℕ) ⊆ A) :
    ∑ a ∈ s, ((period a).totient : ℝ) / ((a : ℝ) * period a) ≤ 1 := by
  let M := ∏ a ∈ s, a * period a
  have pos (a) (ha : a ∈ s) : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ hs ha)
  have mp : 0 < M := prod_pos fun a ha => Nat.mul_pos (pos a ha) (Nat.factorial_pos _)
  let L (a : ℕ) := M / (a * period a)
  have units (a) (ha : a ∈ s) : L a * (a * period a) = M := Nat.div_mul_cancel (dvd_prod_of_mem _ ha)
  let part (a : ℕ) := (box (L a) (period a)).image (val a (period a))
  have sz (a) (ha : a ∈ s) : (part a).card = L a * (period a).totient := by
    rw [card_image_of_injOn (by
      rintro ⟨i, r⟩ hp ⟨j, t⟩ hq he
      have hr := mem_range.1 (mem_filter.1 (mem_product.1 hp).2).1
      have ht := mem_range.1 (mem_filter.1 (mem_product.1 hq).2).1
      have he' := Nat.eq_of_mul_eq_mul_left (pos a ha) he
      change r + i * period a = t + j * period a at he'
      have hrs := congrArg (· % period a) he'
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at hrs
      subst t
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (Nat.add_left_cancel he')) rfl),
      box, card_product, card_range]; rfl
  have sub (a) (ha : a ∈ s) : part a ⊆ range M := by
    rintro x hx; obtain ⟨⟨i, r⟩, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨hi, hr⟩ := mem_product.1 hp
    have hil := mem_range.1 hi; have hrm := mem_range.1 (mem_filter.1 hr).1
    rw [mem_range, ← units a ha]
    have hh : r + i * period a < L a * period a :=
      (by rw [Nat.add_mul]; omega : r + i * period a < (i + 1) * period a).trans_le (Nat.mul_le_mul_right _ hil)
    simpa [val, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hh (pos a ha)
  have dis (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : Disjoint (part a) (part b) :=
    disjoint_left.2 fun x hx hy => by
      obtain ⟨⟨i, r⟩, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨⟨j, t⟩, hq, he⟩ := mem_image.1 hy
      have hu := (Nat.coprime_add_mul_right_right (period a) r i).2 (mem_filter.1 (mem_product.1 hp).2).2
      have hv := (Nat.coprime_add_mul_right_right (period b) t j).2 (mem_filter.1 (mem_product.1 hq).2).2
      have hcop : a.Coprime (t + j * period b) := hv.coprime_dvd_left (Nat.dvd_factorial (pos a ha) (hab.le.trans (le_max_right ..)))
      have he' : a * (r + i * period a) = b * (t + j * period b) := he.symm
      obtain ⟨q, hq'⟩ := hcop.dvd_of_dvd_mul_right (he' ▸ Nat.dvd_mul_right a _)
      have hq1 : q ≠ 1 := fun h => by simp [h] at hq'; omega
      have hqu : q ∣ r + i * period a := ⟨t + j * period b, Nat.eq_of_mul_eq_mul_left (pos a ha) (by rw [← Nat.mul_assoc, ← hq', he'])⟩
      have hpr := Nat.minFac_prime hq1
      exact hpr.ne_one (Nat.eq_one_of_dvd_coprimes hu
        (Nat.dvd_factorial hpr.pos ((hadm a (hs ha) b (hs hb) q hq'.symm).trans (le_max_right ..))) ((Nat.minFac_dvd _).trans hqu))
  have hh : ∑ a ∈ s, L a * (period a).totient ≤ M :=
    calc _ = ∑ a ∈ s, (part a).card := sum_congr rfl fun a ha => (sz a ha).symm
      _ = (s.biUnion part).card := (card_biUnion fun a ha b hb hab =>
          (lt_or_gt_of_ne hab).elim (dis a b ha hb) fun h => (dis b a hb ha h).symm).symm
      _ ≤ (range M).card := card_le_card (biUnion_subset.2 sub)
      _ = M := card_range _
  refine le_of_mul_le_mul_right (a := (M : ℝ)) ?_ (by exact_mod_cast mp)
  rw [sum_mul, one_mul]
  calc _ = ∑ a ∈ s, (L a : ℝ) * (period a).totient := sum_congr rfl fun a ha => by
        have h : (M : ℝ) = (L a : ℝ) * ((a : ℝ) * period a) := by exact_mod_cast (units a ha).symm
        have hden : (a : ℝ) * period a ≠ 0 := by exact_mod_cast (Nat.mul_pos (pos a ha) (Nat.factorial_pos _)).ne'
        rw [h, mul_comm (L a : ℝ), ← mul_assoc, div_mul_cancel₀ _ hden, mul_comm]
    _ ≤ M := by exact_mod_cast hh

private lemma weights {A : Set ℕ} (h0 : 0 ∉ A)
    (hadm : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℕ, a * t = b → t.minFac ≤ a) :
    Summable (A.indicator weight) := by
  obtain ⟨c, hc, h⟩ := mertens3_lower
  refine summable_of_sum_le (c := 1 / c) (fun n => by
    by_cases hn : n ∈ A
    · simp only [Set.indicator_of_mem hn, weight]; exact div_nonneg (by positivity) (logpos n).le
    · simp [hn]) fun s => ?_
  change (∑ n ∈ s, if n ∈ A then weight n else 0) ≤ _; rw [← sum_filter]
  let T := s.filter (· ∈ A)
  have hT : (T : Set ℕ) ⊆ A := fun _ hx => (mem_filter.1 hx).2
  refine (le_div_iff₀ hc).2 ?_; rw [sum_mul]
  refine (sum_le_sum (g := fun n => ((period n).totient : ℝ) / ((n : ℝ) * period n)) fun n hn => ?_).trans (packing h0 hadm T hT)
  have hnp : 0 < n := Nat.pos_of_ne_zero fun he => h0 (he ▸ hT hn)
  let z := max 2 n
  have hb := h z (le_max_left ..)
  have hpr : (period n).primeFactors = Nat.primesLE z := by
    ext p; simp only [period, Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.1 hd, hp⟩, fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.2 hle, Nat.factorial_ne_zero _⟩⟩
  have he := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (period n))
  push_cast at he; rw [hpr] at he; simp only [one_div] at hb
  have hnp' : 0 < (n : ℝ) := by exact_mod_cast hnp
  have hper : 0 < (period n : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hl : 0 < Real.log (z : ℝ) := logpos n
  rw [he]; change (1 / (n : ℝ) / Real.log (z : ℝ)) * c ≤ _
  calc _ = (c / Real.log (z : ℝ)) / n := by ring
    _ ≤ _ / (n : ℝ) := div_le_div_of_nonneg_right hb hnp'.le
    _ = _ := by field_simp

end OMA.E858

open OMA.E858 Real Filter Finset Asymptotics
open scoped Topology Classical

theorem OMA.solution : type_of% @Erdos858.erdos_858.variants.infinite := by
  intro A _ h0 hadm
  let term (N n : ℕ) : ℝ := if n ∈ (Icc 1 N).filter (· ∈ A) then (1 / (n : ℝ)) / Real.log N else 0
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have limit := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := term) (g := fun _ => (0 : ℝ))
    (weights h0 hadm) (fun n => by
      by_cases hn : n ∈ A
      · have hp : 1 ≤ n := Nat.pos_of_ne_zero fun h => h0 (h ▸ hn)
        exact ((tendsto_const_nhds (x := 1 / (n : ℝ))).div_atTop hlog).congr'
          ((eventually_ge_atTop n).mono fun N hN => by simp [term, hn, hp, hN])
      · simpa [term, hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    ((eventually_ge_atTop (2 : ℕ)).mono fun N hN n => by
      by_cases h : n ∈ (Icc 1 N).filter (· ∈ A)
      · obtain ⟨hb, ha⟩ := mem_filter.1 h
        have hl : Real.log (max 2 n : ℕ) ≤ Real.log N :=
          Real.log_le_log (by positivity) (by exact_mod_cast max_le hN (mem_Icc.1 hb).2)
        have hlN := (logpos n).trans_le hl
        simp only [term, if_pos h, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)) hlN.le),
          Set.indicator_of_mem ha, weight]
        exact div_le_div_of_nonneg_left (by positivity) (logpos n) hl
      · simp only [term, if_neg h, norm_zero]
        by_cases hn : n ∈ A
        · simp only [Set.indicator_of_mem hn, weight]; exact div_nonneg (by positivity) (logpos n).le
        · simp [hn])
  refine (isLittleO_iff_tendsto' ((eventually_ge_atTop (2 : ℕ)).mono fun N hN he =>
    False.elim ((Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne' he))).2 ?_
  refine (show Tendsto (fun N => ∑' n, term N n) atTop (𝓝 0) by simpa using limit).congr' (Eventually.of_forall fun N => ?_)
  change (∑' n, term N n) = (∑ n ∈ (Icc 1 N).filter (· ∈ A), (1 : ℝ) / n) / Real.log N
  rw [tsum_eq_sum (f := term N) (s := (Icc 1 N).filter (· ∈ A)) (fun n hn => by simp only [term, if_neg hn]), sum_div]
  exact sum_congr rfl fun n hn => by simp only [term, if_pos hn]
