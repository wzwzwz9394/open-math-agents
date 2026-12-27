import OMAReductions.R_oeis_a030700_R2_H2_R1
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


namespace OMA.A030700Density

def ZeroFree (e : ℕ) : Prop := 0 ∉ Nat.digits 10 (3 ^ e)

instance zeroFreeDecidable (e : ℕ) : Decidable (ZeroFree e) := by
  unfold ZeroFree
  infer_instance

/-- Every one of the lowest `e / 3` displayed decimal positions is nonzero. -/
def Candidate (e : ℕ) : Prop :=
  ∀ i : Fin (e / 3), 3 ^ e / 10 ^ i.val % 10 ≠ 0

instance candidateDecidable (e : ℕ) : Decidable (Candidate e) := by
  unfold Candidate
  infer_instance

def suffix (d e : ℕ) : ℕ := 3 ^ e % 10 ^ d

theorem decimalSize {d e : ℕ} (he : 3 * d ≤ e) : 10 ^ d ≤ 3 ^ e := calc
  10 ^ d ≤ (3 ^ 3 : ℕ) ^ d := Nat.pow_le_pow_left (by decide) _
  _ = 3 ^ (3 * d) := (pow_mul _ _ _).symm
  _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he

theorem lowDigit_zero_mem {e : ℕ} (i : Fin (e / 3))
    (zero : 3 ^ e / 10 ^ i.val % 10 = 0) : 0 ∈ Nat.digits 10 (3 ^ e) := by
  have size := decimalSize (d := i.val) (by have := i.isLt; omega : 3 * i.val ≤ e)
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) (3 ^ e)).mpr size
  rw [← Nat.getD_digits (3 ^ e) i.val (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi] at zero
  exact zero ▸ List.getElem_mem hi

theorem zeroFree_candidate {e : ℕ} (clear : ZeroFree e) : Candidate e :=
  fun i hz => clear (lowDigit_zero_mem i hz)

theorem suffix_digit {d e i : ℕ} (hi : i < d) :
    suffix d e / 10 ^ i % 10 = 3 ^ e / 10 ^ i % 10 := by
  have hdvd : 10 ^ i * 10 ∣ 10 ^ d := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [suffix, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ hdvd]

end OMA.A030700Density

namespace OMA.A030700Density

/-- Prefixes of width m, with every position occupied by a nonzero decimal digit. -/
def prefixes (m : ℕ) : Finset ℕ :=
  (Finset.range (10^m)).filter fun p => ∀ i : Fin m, p / 10^i.val % 10 ≠ 0

theorem mem_prefixes {m p : ℕ} :
    p ∈ prefixes m ↔ p < 10^m ∧ ∀ i < m, p / 10^i % 10 ≠ 0 := by
  simp only [prefixes, Finset.mem_filter, Finset.mem_range, Fin.forall_iff]

/-- At each step, the units digit has nine choices and the remaining prefix
satisfies the same condition with width decreased by one. -/
theorem prefixes_card_le (m : ℕ) : (prefixes m).card ≤ 9^m := by
  induction m with
  | zero => simp [prefixes]
  | succ m ih =>
    let digits := (Finset.range 10).erase 0
    have hdigits : digits.card = 9 := by decide
    let key (p : ℕ) : ℕ × ℕ := (p/10, p%10)
    have hmaps : Set.MapsTo key (↑(prefixes (m+1))) (↑((prefixes m).product digits)) := by
      intro p hp
      obtain ⟨hb, hnonzero⟩ := mem_prefixes.mp hp
      apply Finset.mem_product.mpr
      refine ⟨mem_prefixes.mpr ⟨?_, ?_⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa only [pow_succ] using hb)
      · intro i hi
        have h := hnonzero (i+1) (by omega)
        simpa only [key, Nat.div_div_eq_div_mul, pow_succ'] using h
      · simpa only [key, pow_zero, Nat.div_one] using hnonzero 0 (by omega)
      · exact Finset.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 10))
    have hinj : Set.InjOn key (↑(prefixes (m+1))) := by
      intro p _ q _ he
      have hq : p/10 = q/10 := congrArg Prod.fst he
      have hr : p%10 = q%10 := congrArg Prod.snd he
      calc
        p = p%10 + 10*(p/10) := (Nat.mod_add_div p 10).symm
        _ = q%10 + 10*(q/10) := by rw [hq, hr]
        _ = q := Nat.mod_add_div q 10
    calc
      _ ≤ ((prefixes m).product digits).card := Finset.card_le_card_of_injOn key hmaps hinj
      _ = (prefixes m).card * 9 := by
        rw [Finset.product_eq_sprod, Finset.card_product, hdigits]
      _ ≤ 9^(m+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

end OMA.A030700Density

namespace OMA.A030700Density

private theorem square_order_two (j : ℕ) :
    orderOf ((3 : ZMod (2^(j+3)))^2) = 2^j := by
  rw [show (3 : ZMod (2^(j+3)))^2 = 1 + 2^3*(1 : ℤ) by norm_num]
  exact ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by decide) (by decide) 1
    (by decide) j

private theorem fourth_order_five (j : ℕ) :
    orderOf ((3 : ZMod (5^(j+1)))^4) = 5^j := by
  rw [show (3 : ZMod (5^(j+1)))^4 = 1 + 5*(16 : ℤ) by norm_num]
  exact ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide) 16 (by decide) j

theorem period_dvd_orderOf_three (d : ℕ) (hd : 3 ≤ d) :
    2^(d-3)*5^(d-1) ∣ orderOf (3 : ZMod (10^d)) := by
  let f₂ := ZMod.castHom (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) d) (ZMod (2^d))
  let f₅ := ZMod.castHom (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) d) (ZMod (5^d))
  have h₂ : orderOf (3 : ZMod (2^d)) ∣ orderOf (3 : ZMod (10^d)) := by
    have h := orderOf_map_dvd f₂.toMonoidHom (3 : ZMod (10^d))
    change orderOf (f₂ (3 : ZMod (10^d))) ∣ _ at h
    rwa [show f₂ (3 : ZMod (10^d)) = 3 from map_natCast f₂ 3] at h
  have h₅ : orderOf (3 : ZMod (5^d)) ∣ orderOf (3 : ZMod (10^d)) := by
    have h := orderOf_map_dvd f₅.toMonoidHom (3 : ZMod (10^d))
    change orderOf (f₅ (3 : ZMod (10^d))) ∣ _ at h
    rwa [show f₅ (3 : ZMod (10^d)) = 3 from map_natCast f₅ 3] at h
  have hs : orderOf ((3 : ZMod (2^d))^2) = 2^(d-3) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = j+3 := ⟨d-3, by omega⟩
    simpa only [Nat.add_sub_cancel] using square_order_two j
  have hf : orderOf ((3 : ZMod (5^d))^4) = 5^(d-1) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = j+1 := ⟨d-1, by omega⟩
    simpa only [Nat.add_sub_cancel] using fourth_order_five j
  have hc : (2^(d-3) : ℕ).Coprime (5^(d-1)) :=
    ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  exact hc.mul_dvd_of_dvd_of_dvd
    (hs ▸ (orderOf_pow_dvd 2).trans h₂) (hf ▸ (orderOf_pow_dvd 4).trans h₅)

theorem pow_three_mod_injOn_Ico (d start : ℕ) (hd : 3 ≤ d) :
    Set.InjOn (fun a : ℕ => 3^a % 10^d) (Set.Ico start (start + 2^(d-3)*5^(d-1))) := by
  let : NeZero ((10 : ℕ)^d) := ⟨by positivity⟩
  have hu : IsUnit (3 : ZMod (10^d)) :=
    (ZMod.isUnit_iff_coprime 3 (10^d)).mpr ((by decide : Nat.Coprime 3 10).pow_right d)
  let period := 2^(d-3)*5^(d-1)
  have same {a b : ℕ} (h : a ≡ b [MOD period]) (hab : a ≤ b)
      (hla : start ≤ a) (hub : b < start + period) : a = b := by
    have hz := Nat.eq_zero_of_dvd_of_lt h.dvd' (show b-a < period by omega)
    omega
  intro a ha b hb he
  change 3^a % 10^d = 3^b % 10^d at he
  rw [← ZMod.natCast_eq_natCast_iff' (3^a) (3^b) (10^d), Nat.cast_pow, Nat.cast_pow] at he
  have h := (hu.isOfFinOrder.pow_eq_pow_iff_modEq).mp he
  have hm := Nat.ModEq.of_dvd (period_dvd_orderOf_three d hd) h
  rcases le_total a b with hab | hba
  · exact same hm hab ha.1 hb.2
  · exact (same hm.symm hba hb.1 ha.2).symm

end OMA.A030700Density

namespace OMA.A030700Density

open Finset

def period (d : ℕ) : ℕ := 2 ^ (d - 3) * 5 ^ (d - 1)

def blockBound (d : ℕ) : ℕ := 9 ^ d

def candidateCount (l u : ℕ) : ℕ := ((Finset.Ico l u).filter Candidate).card

theorem period_mul_forty (d : ℕ) (hd : 3 ≤ d) : period d * 40 = 10 ^ d := by
  unfold period
  calc
    _ = (2 ^ (d - 3) * 2 ^ 3) * (5 ^ (d - 1) * 5 ^ 1) := by ring
    _ = 10 ^ d := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hd, Nat.sub_add_cancel (by omega : 1 ≤ d),
        ← mul_pow]
      rfl

/-- Distinct exponents in one interval give distinct suffixes. -/
theorem candidate_block_le (d start : ℕ) (hd : 3 ≤ d) (hs : 3 * d ≤ start) :
    candidateCount start (start + period d) ≤ blockBound d := by
  let S := (Finset.Ico start (start + period d)).filter Candidate
  have maps : Set.MapsTo (suffix d) (↑S) (↑(prefixes d)) := by
    intro e he
    obtain ⟨heI, hc⟩ := Finset.mem_filter.mp (show e ∈ S from he)
    have heSize : 3 * d ≤ e := hs.trans (Finset.mem_Ico.mp heI).1
    apply mem_prefixes.mpr
    refine ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
    rw [suffix_digit hi]
    exact hc ⟨i, by omega⟩
  have injective : Set.InjOn (suffix d) (↑S) := by
    intro a ha b hb heq
    have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp (show a ∈ S from ha)).1
    have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp (show b ∈ S from hb)).1
    exact pow_three_mod_injOn_Ico d start hd haI hbI heq
  exact (Finset.card_le_card_of_injOn (suffix d) maps injective).trans (prefixes_card_le d)

private theorem count_split_le (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    candidateCount a c ≤ candidateCount a b + candidateCount b c := by
  unfold candidateCount
  have h : (Finset.Ico a c).filter Candidate =
      (Finset.Ico a b).filter Candidate ∪ (Finset.Ico b c).filter Candidate := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨ha, hc⟩, ht⟩
      by_cases tb : t < b
      · exact Or.inl ⟨⟨ha, tb⟩, ht⟩
      · exact Or.inr ⟨⟨by omega, hc⟩, ht⟩
    · rintro (⟨⟨ha, hb⟩, ht⟩ | ⟨⟨hb, hc⟩, ht⟩)
      · exact ⟨⟨ha, by omega⟩, ht⟩
      · exact ⟨⟨by omega, hc⟩, ht⟩
  rw [h]
  exact Finset.card_union_le _ _

private theorem count_blocks (m start q : ℕ) (hm : 3 ≤ m) (hs : 3 * m ≤ start) :
    candidateCount start (start + q * period m) ≤ q * blockBound m := by
  induction q with
  | zero => simp [candidateCount]
  | succ q ih =>
    have step := candidate_block_le m (start + q * period m) hm (by omega)
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc]
    exact (count_split_le _ _ _ (by omega) (by omega)).trans (Nat.add_le_add ih step)

theorem candidate_initial_bound (m N : ℕ) (hm : 3 ≤ m) :
    ((Finset.range N).filter Candidate).card ≤
      3 * m + (N / period m + 1) * blockBound m := by
  let T := period m
  let q := N / T + 1
  have hT : 0 < T := by dsimp [T, period]; positivity
  have htop : N ≤ 3 * m + q * T := by
    have hmod := Nat.mod_lt N hT
    have he := Nat.mod_add_div N T
    have hq : q * T = T * (N / T) + T := by dsimp [q]; ring
    rw [hq]
    omega
  have mono : ((Finset.range N).filter Candidate).card ≤ candidateCount 0 (3 * m + q * T) := by
    apply Finset.card_le_card
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_range.mp hk'.1).trans_le htop⟩, hk'.2⟩
  have first : candidateCount 0 (3 * m) ≤ 3 * m := by
    have h : Finset.Ico 0 (3 * m) = Finset.range (3 * m) := by ext k; simp
    calc
      candidateCount 0 (3 * m) ≤ (Finset.Ico 0 (3 * m)).card := Finset.card_filter_le _ _
      _ = 3 * m := by rw [h, Finset.card_range]
  exact mono.trans
    ((count_split_le _ _ _ (by omega) (by omega)).trans
      (Nat.add_le_add first (count_blocks m (3 * m) q hm le_rfl)))

/-- A bound along powers of ten for the number of exponents passing the suffix test. -/
theorem candidate_power_bound (d : ℕ) (hd : 3 ≤ d) :
    ((Finset.range (10 ^ d)).filter Candidate).card ≤ 3 * d + 41 * 9 ^ d := by
  have hpos : 0 < period d := by unfold period; positivity
  have hquot : 10 ^ d / period d = 40 := by
    rw [← period_mul_forty d hd, Nat.mul_div_cancel_left _ hpos]
  simpa only [hquot, blockBound] using candidate_initial_bound d (10 ^ d) hd

end OMA.A030700Density

namespace OMA.A030700Density

open Filter
open scoped Topology

theorem blockBound_ratio (d : ℕ) (hd : 3 ≤ d) :
    (blockBound d : ℝ) / (period d : ℝ) = 40 * (9 / 10 : ℝ) ^ d := by
  have hT : 0 < (period d : ℝ) := by unfold period; positivity
  have hscale : (period d : ℝ) * 40 = (10 : ℝ) ^ d := by
    exact_mod_cast period_mul_forty d hd
  unfold blockBound
  push_cast
  rw [div_pow, ← hscale]
  field_simp [hT.ne']

/-- The exponents whose lowest `e / 3` decimal positions avoid zero have natural density zero. -/
theorem candidate_density_zero :
    Tendsto (fun n : ℕ => (((Finset.range n).filter Candidate).card : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (by positivity)
  intro ε hε
  have hεhalf : 0 < ε / 2 := by positivity
  have hlim : Tendsto (fun m : ℕ => (40 : ℝ) * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)).const_mul (40 : ℝ)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε / 2) hεhalf)
  let m := k + 3
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hsmall : (blockBound m : ℝ) / period m < ε / 2 :=
    by rw [blockBound_ratio m hm]; exact hk m (by dsimp [m]; omega)
  let C : ℝ := 3 * (m : ℝ) + blockBound m
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / (ε / 2))
  refine eventually_atTop.2 ⟨max 1 n₀, fun n hn => ?_⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT : 0 < (period m : ℝ) := by unfold period; positivity
  have hlarge : C / (ε / 2) < (n : ℝ) :=
    hn₀.trans_le (by exact_mod_cast (show n₀ ≤ n by omega))
  have hconstant : C / n < ε / 2 := by
    have h := (div_lt_iff₀ hεhalf).mp hlarge
    exact (div_lt_iff₀ hnpos).mpr (by simpa only [mul_comm] using h)
  have hdiv : ((n / period m : ℕ) : ℝ) ≤ (n : ℝ) / period m := by
    apply (le_div_iff₀ hT).mpr
    exact_mod_cast Nat.div_mul_le_self n (period m)
  have hcard : (((Finset.range n).filter Candidate).card : ℝ) ≤
      (n : ℝ) * ((blockBound m : ℝ) / period m) + C := by
    calc
      _ ≤ 3 * (m : ℝ) + (((n / period m : ℕ) : ℝ) + 1) * (blockBound m : ℝ) := by
        exact_mod_cast candidate_initial_bound m n hm
      _ ≤ 3 * (m : ℝ) + ((n : ℝ) / period m + 1) * (blockBound m : ℝ) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_right (add_le_add hdiv (le_refl 1)) (Nat.cast_nonneg _))
      _ = _ := by dsimp [C]; ring
  calc
    _ ≤ ((n : ℝ) * ((blockBound m : ℝ) / period m) + C) / n :=
      div_le_div_of_nonneg_right hcard hnpos.le
    _ = (blockBound m : ℝ) / period m + C / n := by field_simp [hnpos.ne', hT.ne']
    _ < ε := by linarith

theorem density_zero_of_subset (p : ℕ → Prop) [DecidablePred p] (hp : ∀ e, p e → Candidate e) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter p).card : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (by positivity)
  intro ε hε
  filter_upwards [(tendsto_order.1 candidate_density_zero).2 ε hε] with n hn
  have hcard : ((Finset.range n).filter p).card ≤ ((Finset.range n).filter Candidate).card :=
    Finset.card_le_card fun e h => by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h₁, hp e h₂⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans_lt hn

/-- The powers of three whose decimal expansions omit zero occupy a
set of exponents of natural density zero. -/
theorem zeroFree_density_zero :
    Tendsto (fun n : ℕ => (((Finset.range n).filter ZeroFree).card : ℝ) / n) atTop (𝓝 0) :=
  density_zero_of_subset ZeroFree (fun _ => zeroFree_candidate)

end OMA.A030700Density

theorem OMA.solution : OMA.R_oeis_a030700_R2_H2_R1.H1 := by
  intro n _ h
  obtain ⟨i, hi⟩ := h
  exact OMA.A030700Density.lowDigit_zero_mem i hi
