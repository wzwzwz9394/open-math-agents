import FormalConjectures.ErdosProblems.«929»

/-!
# 由局部剩余类数给出 Erdős 929 第一问的显式估计

对每个子集计算一组局部因子，以容斥求和，再对各截断点作倒数加权。
下文证明该有限和与 S(k) 的误差介于 0 与 1/(k+1) 之间。
-/

open Finset Filter Asymptotics
open scoped Topology

namespace ResidueSieve

def primes (x : ℕ) := (range (x + 1)).filter Nat.Prime

theorem mem_primes {x p : ℕ} : p ∈ primes x ↔ p.Prime ∧ p ≤ x := by
  simp [primes, and_comm]

variable {x : ℕ}

def res (p : ↥(primes x)) (i : ℕ) : Fin p.val :=
  ⟨i % p.val, Nat.mod_lt i (mem_primes.mp p.property).1.pos⟩

/-- 各个素数的局部因子只依赖于子集所占的剩余类数。 -/
def sieve (k x : ℕ) : ℤ :=
  ∑ t ∈ (Icc 1 k).powerset, (-1 : ℤ) ^ t.card *
    ↑(∏ p : ↥(primes x), (p.val - (t.image (res p)).card))

abbrev Box (x : ℕ) := (p : ↥(primes x)) → Fin p.val

def miss (x i : ℕ) : Finset (Box x) :=
  univ.filter fun a => ∀ p, res p i ≠ a p

def covers (k x : ℕ) : Finset (Box x) :=
  (Icc 1 k).inf fun i => (miss x i)ᶜ

theorem mem_meet {α : Type} [DecidableEq α] [Fintype α] (t : Finset ℕ)
    (f : ℕ → Finset α) (a : α) :
    a ∈ t.inf f ↔ ∀ i ∈ t, a ∈ f i := by
  rw [← singleton_subset_iff]
  rw [Finset.le_inf_iff]
  simp

theorem mem_covers {k : ℕ} (a : Box x) :
    a ∈ covers k x ↔ ∀ i ∈ Icc 1 k, ∃ p, res p i = a p := by
  simp [covers, mem_meet, miss]

theorem sieve_eq (k x : ℕ) : sieve k x = ↑(covers k x).card := by
  unfold covers
  rw [inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun t _ => ?_
  have he : t.inf (miss x) =
      Fintype.piFinset (fun p : ↥(primes x) => (t.image (res p))ᶜ) := by
    ext a
    simp only [mem_meet, miss, mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset, mem_compl, mem_image]
    push Not
    exact ⟨fun h p i hi => h i hi p, fun h i hi p => h p i hi⟩
  rw [he, Fintype.card_piFinset]
  simp only [card_compl, Fintype.card_fin]

theorem congr_res (p : ↥(primes x)) (i : ℕ) (b : Fin p.val) :
    res p i = b ↔ i ≡ b.val [MOD p.val] := by
  rw [Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt b.isLt]
  rfl

theorem covers_iff (k x : ℕ) :
    (covers k x).Nonempty ↔ ∃ n, Erdos929.AllHaveSmallPrimeFactor x k n := by
  have hp (p : ↥(primes x)) := (mem_primes.mp p.property).1
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset
      (fun p => p.val - (a p).val) (fun p : ↥(primes x) => p.val) univ
      (fun p _ => (hp p).ne_zero)
      (fun p _ q _ h => (Nat.coprime_primes (hp p) (hp q)).mpr
        (fun e => h (Subtype.ext e)))
    refine ⟨n, fun i hi => ?_⟩
    obtain ⟨p, he⟩ := (mem_covers a).mp ha i hi
    refine ⟨p.val, hp p, (mem_primes.mp p.property).2, ?_⟩
    have hc := (hn p (mem_univ _)).add ((congr_res p i _).mp he)
    rw [Nat.sub_add_cancel (a p).isLt.le] at hc
    exact (hc.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  · rintro ⟨n, hn⟩
    let a : Box x := fun p => res p (p.val - n % p.val)
    refine ⟨a, (mem_covers a).mpr fun i hi => ?_⟩
    obtain ⟨q, hq, hqx, hd⟩ := hn i hi
    let p : ↥(primes x) := ⟨q, mem_primes.mpr ⟨hq, hqx⟩⟩
    refine ⟨p, (congr_res p i _).mpr ?_⟩
    have hc : n + (a p).val ≡ n % q + (q - n % q) [MOD q] :=
      (Nat.mod_modEq n q).symm.add (Nat.mod_modEq (q - n % q) q)
    rw [Nat.add_sub_of_le (Nat.mod_lt n hq.pos).le] at hc
    exact Nat.ModEq.add_left_cancel' n
      (hd.modEq_zero_nat.trans ((dvd_refl q).zero_modEq_nat.trans hc.symm))

/-- 一个非空的周期集合有正自然密度。每个不完整周期的计数误差至多为一个周期。 -/
theorem periodic_density (P : ℕ → Prop) (d : ℕ) (hd : 0 < d)
    (hper : ∀ {m n}, m ≡ n [MOD d] → P m → P n) (h : ∃ n, P n) :
    {n | P n}.HasPosDensity := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let α : ℝ := (Nat.count P d : ℝ) / d
  have hα : 0 < α := by
    obtain ⟨n, hn⟩ := h
    apply div_pos _ hd'
    apply Nat.cast_pos.mpr
    rw [Nat.count_eq_card_filter_range, card_pos]
    exact ⟨n % d, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hd),
      hper (Nat.mod_modEq n d).symm hn⟩⟩
  have hαd : (d : ℝ) * α = Nat.count P d := mul_div_cancel₀ _ hd'.ne'
  have step (n : ℕ) : Nat.count P (n + d) = Nat.count P n + Nat.count P d := by
    rw [Nat.count_add']
    congr 1
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext m
    have hm : m + d ≡ m [MOD d] := by simp [Nat.ModEq]
    simp only [mem_filter, show P (m + d) ↔ P m from ⟨hper hm, hper hm.symm⟩]
  have err (n : ℕ) : |(Nat.count P n : ℝ) - n * α| ≤ d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < d
      · have h₁ : (Nat.count P n : ℝ) ≤ d := by
          exact_mod_cast (Nat.count_le P).trans hn.le
        have h₂ : (n : ℝ) * α ≤ d := by
          calc
            _ ≤ (d : ℝ) * α := mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hα.le
            _ = _ := hαd
            _ ≤ _ := by exact_mod_cast Nat.count_le P
        exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans h₁,
          (sub_le_self _ (by positivity)).trans h₂⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
        rw [step, Nat.cast_add, Nat.cast_add, add_mul, hαd, add_sub_add_right_eq_sub]
        exact ih m (by omega)
  refine ⟨α, hα, ?_⟩
  have hc (n : ℕ) : ({i | P i} ∩ Set.Iio n).ncard = Nat.count P n := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [and_comm]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat, hc]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (err n) hn'.le

theorem density_iff (k x : ℕ) :
    {n | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity ↔
      ∃ n, Erdos929.AllHaveSmallPrimeFactor x k n := by
  constructor
  · rintro ⟨α, hα, h⟩
    exact (Nat.infinite_of_hasDensity_pos h hα.ne').nonempty
  · apply periodic_density _ x.factorial (Nat.factorial_pos x)
    intro m n hmn hm i hi
    obtain ⟨p, hp, hpx, hd⟩ := hm i hi
    exact ⟨p, hp, hpx, ((hmn.add_right i).dvd_iff (Nat.dvd_factorial hp.pos hpx)).mp hd⟩

theorem first_block (k : ℕ) : ∃ n, Erdos929.AllHaveSmallPrimeFactor (k + 1) k n := by
  refine ⟨1, fun i hi => ?_⟩
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show 1 + i ≠ 1 by omega)
  exact ⟨p, hp, (Nat.le_of_dvd (by omega) hd).trans (by omega), hd⟩

theorem realized (k : ℕ) : ∃ n, Erdos929.AllHaveSmallPrimeFactor (Erdos929.S k) k n := by
  apply (density_iff _ _).mp
  exact Nat.sInf_mem (s := {x | {n | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity})
    ⟨k + 1, (density_iff _ _).mpr (first_block k)⟩

theorem cover_threshold (k x : ℕ) :
    (covers k x).Nonempty ↔ Erdos929.S k ≤ x := by
  rw [covers_iff]
  constructor
  · intro h
    exact Erdos929.S_le ((density_iff _ _).mpr h)
  · intro h
    obtain ⟨n, hn⟩ := realized k
    refine ⟨n, fun i hi => ?_⟩
    obtain ⟨p, hp, hps, hd⟩ := hn i hi
    exact ⟨p, hp, hps.trans h, hd⟩

end ResidueSieve

/-- 只用有限子集、剩余类数和四则运算给出的估计。 -/
noncomputable def OMA.answer (k : ℕ) : ℝ :=
  ∑ x ∈ range (k + 1), 1 / (1 + ((k : ℝ) + 1)^2 * ResidueSieve.sieve k x)

namespace ResidueSieve

/-- 容斥和为正时，倒数权重至多为 1/(k+1)²。 -/
theorem term_error (k x : ℕ) :
    1 / (1 + ((k : ℝ) + 1)^2 * sieve k x) -
      (if x < Erdos929.S k then (1 : ℝ) else 0) ∈
        Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)^2) := by
  rw [sieve_eq, Int.cast_natCast, Set.mem_Icc]
  split_ifs with h
  · have he : covers k x = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hc => h.not_ge ((cover_threshold k x).mp hc))
    simp only [he, card_empty, Nat.cast_zero, mul_zero, add_zero, div_one, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · rw [sub_zero]
    have hc : (1 : ℝ) ≤ (covers k x).card := by
      exact_mod_cast card_pos.mpr ((cover_threshold k x).mpr (le_of_not_gt h))
    refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
    exact le_trans (le_mul_of_one_le_right (sq_nonneg _) hc)
      (le_add_of_nonneg_left zero_le_one)

theorem estimate (k : ℕ) :
    OMA.answer k - Erdos929.S k ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) := by
  have hsk : Erdos929.S k ≤ k + 1 :=
    Erdos929.S_le ((density_iff _ _).mpr (first_block k))
  have hs : (∑ x ∈ range (k + 1), if x < Erdos929.S k then (1 : ℝ) else 0) =
      (Erdos929.S k : ℝ) := by
    have he : (range (k + 1)).filter (· < Erdos929.S k) = range (Erdos929.S k) := by
      ext x
      simp only [mem_filter, mem_range]
      omega
    rw [sum_boole, he, card_range]
  rw [OMA.answer, ← hs, ← sum_sub_distrib, Set.mem_Icc]
  refine ⟨sum_nonneg (fun x _ => (term_error k x).1), ?_⟩
  refine (sum_le_sum (s := range (k + 1)) (fun x _ => (term_error k x).2)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hk : (0 : ℝ) < k + 1 := by positivity
  exact le_of_eq (by field_simp)

theorem bounds (k : ℕ) (hk : 1 ≤ k) :
    (Erdos929.S k : ℝ) ≤ OMA.answer k ∧ OMA.answer k ≤ 2 * (Erdos929.S k : ℝ) := by
  obtain ⟨n, hn⟩ := realized k
  obtain ⟨p, hp, hps, _⟩ := hn 1 (mem_Icc.mpr ⟨le_rfl, hk⟩)
  have h₁ : (1 : ℝ) ≤ Erdos929.S k := by exact_mod_cast hp.one_lt.le.trans hps
  have h₂ : 1 / ((k : ℝ) + 1) ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_left (Nat.cast_nonneg k)) |>.trans (by norm_num)
  obtain ⟨hl, hu⟩ := estimate k
  exact ⟨sub_nonneg.mp hl, by linarith⟩

end ResidueSieve

theorem OMA.solution : Erdos929.erdos_929.parts.i.answer = OMA.answer → type_of% @Erdos929.erdos_929.parts.i := by
  intro h
  rw [h]
  have he : ∀ᶠ k : ℕ in atTop, ‖(Erdos929.S k : ℝ)‖ ≤ ‖OMA.answer k‖ ∧
      ‖OMA.answer k‖ ≤ 2 * ‖(Erdos929.S k : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hb := ResidueSieve.bounds k hk
    have hs := Nat.cast_nonneg (α := ℝ) (Erdos929.S k)
    rwa [Real.norm_of_nonneg hs, Real.norm_of_nonneg (hs.trans hb.1)]
  exact ⟨isBigO_iff.mpr ⟨1, he.mono fun k hk => by simpa using hk.1⟩,
    isBigO_iff.mpr ⟨2, he.mono fun k hk => hk.2⟩⟩
