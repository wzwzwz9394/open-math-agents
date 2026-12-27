import OMAReductions.R_Erdos428_erdos_428_R1

-- Reduction Erdos428.erdos_428.R1.H2.R1 of step Erdos428.erdos_428.R1.H2
-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/Erdos428.erdos_428.R1.lean (via LTS Wiki)
-- Uses Pixelstorm44's extend_center, ratio_before_witness and finite-prefix
-- stabilization argument. The new ingredient is fusion with a prescribed error.

namespace OMA.R_Erdos428_erdos_428_R1_H2_R1

open Set Filter Erdos428
open OMA.R_Erdos428_erdos_428_R1 (extend_center ratio_before_witness)

/-- Extraction. Retain an arbitrary number of seed centers. On one set A
test each additional center m *separately*. Its exceptions may depend on m.
They must move past each prescribed cutoff b. -/
def H1 : Prop :=
  ∀ D N : ℕ, 0 < D →
    let good := fun t : Finset ℕ => ∀ x ≥ N, (∃ n ∈ t, x < n) →
      Nat.primeCounting x ≤ D *
        ((Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n - a).Prime)).card
    ∀ s : Finset ℕ, (∀ k : ℕ, ∃ t : Finset ℕ, s ⊆ t ∧ k ≤ t.card ∧ good t) →
      ∀ k : ℕ, ∃ (t : Finset ℕ) (A : Set ℕ), s ⊆ t ∧ k ≤ t.card ∧
        (∀ n ∈ t, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
        ∀ b : ℕ, ∃ m > b, (∀ a ∈ A, 0 < a → a ≤ b → (m-a).Prime) ∧
          ∀ x ≥ N, Nat.primeCounting x ≤ D *
            ({a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x).ncard

/-- Attainment. Work exclusively with infinite sets of simultaneous centers.
If every divergent error allowance can be met with exact counts through
arbitrarily many centers, can the allowance be replaced by zero? -/
def H2 : Prop :=
  ∀ D N : ℕ, 0 < D → ∀ s : Finset ℕ,
    let hits := fun (A : Set ℕ) (n : ℕ) => ∀ a ∈ A, 0 < a → a < n → (n-a).Prime
    (∀ k : ℕ, ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (t : Finset ℕ) (A : Set ℕ), s ⊆ t ∧ k ≤ t.card ∧
        (∀ n ∈ t, hits A n) ∧ (∃ᶠ n in atTop, hits A n) ∧
        ∀ x ≥ N, Nat.primeCounting x ≤ D * (A ∩ Icc 1 x).ncard +
          if ∃ n ∈ t, x < n then 0 else f x) →
    ∃ B : Set ℕ, (∀ n ∈ s, hits B n) ∧ (∃ᶠ n in atTop, hits B n) ∧
      ∀ x ≥ N, Nat.primeCounting x ≤ D * (B ∩ Icc 1 x).ncard

/-- Closed prefix inequalities pass to the union of the increasing
finite center sets, even when each inequality only holds eventually. -/
theorem assemble (D N : ℕ) (e : ℕ → ℕ) (s : Finset ℕ) (A : Set ℕ)
    (P : Finset ℕ → Prop) (hs : P s)
    (step : ∀ u, P u → ∀ b : ℕ, ∃ m ≥ b, P (insert m u))
    (count : ∀ u, P u → ∀ x ≥ N, (∃ n ∈ u, x < n) →
      Nat.primeCounting x ≤ D *
        ({a ∈ A | ∀ n ∈ u, a < n → (n-a).Prime} ∩ Icc 1 x).ncard + e x) :
    ∃ B : Set ℕ, B ⊆ A ∧ (∀ n ∈ s, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      (∃ᶠ n in atTop, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      ∀ x ≥ N, Nat.primeCounting x ≤ D * (B ∩ Icc 1 x).ncard + e x := by
  classical
  have stage_choice (u : {u // P u}) (b : ℕ) := step u.val u.property b
  choose c hc hp using stage_choice
  let stages : ℕ → {u // P u} := Nat.rec ⟨s, hs⟩
    (fun i u => ⟨insert (c u i) u.val, hp u i⟩)
  let S := fun i => (stages i).val
  have grow : Monotone S := monotone_nat_of_le_succ fun i =>
    Finset.subset_insert (c (stages i) i) _
  have mark (i : ℕ) : ∃ m ∈ S (i+1), i ≤ m :=
    ⟨c (stages i) i, Finset.mem_insert_self .., hc ..⟩
  let B := {a ∈ A | ∀ i, ∀ n ∈ S i, a < n → (n-a).Prime}
  refine ⟨B, fun _ ha => ha.1, fun n hn a ha _ h => ha.2 0 n hn h,
    frequently_atTop.mpr ?_, ?_⟩
  · intro i
    obtain ⟨m, hm, him⟩ := mark i
    exact ⟨m, him, fun a ha _ h => ha.2 (i+1) m hm h⟩
  intro x hx
  have settled : ∀ᶠ j : ℕ in atTop, ∀ a ∈ Finset.Icc 1 x, a ∈ A →
      (∀ m ∈ S j, a < m → (m-a).Prime) → a ∈ B := by
    rw [eventually_all_finset]
    intro a _
    by_cases ha : ∀ i, ∀ m ∈ S i, a < m → (m-a).Prime
    · exact Eventually.of_forall fun _ h _ => ⟨h, ha⟩
    push Not at ha
    obtain ⟨i, m, hm, ham, hbad⟩ := ha
    filter_upwards [eventually_ge_atTop i] with j hij _ h
    exact (hbad (h m (grow hij hm) ham)).elim
  obtain ⟨j, hj, hsettled⟩ := ((eventually_ge_atTop (x+2)).and settled).exists
  obtain ⟨m, hm, hxm⟩ := mark (x+1)
  have hcount := count (S j) (stages j).property x hx ⟨m, grow hj hm, by omega⟩
  refine hcount.trans (Nat.add_le_add (Nat.mul_le_mul_left D ?_) le_rfl)
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
  intro a ha
  exact ⟨hsettled a (Finset.mem_Icc.mpr ha.2) ha.1.1 ha.1.2, ha.2⟩

/-- Adding one new center costs at most M offsets in addition to
the losses of this center alone, if every previous center is at most M. -/
theorem insertion_bound (A : Set ℕ) (u : Finset ℕ) (M m x : ℕ)
    (hu : ∀ n ∈ u, n ≤ M) :
    ({a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x).ncard ≤
      ({a ∈ A | ∀ n ∈ insert m u, a < n → (n-a).Prime} ∩ Icc 1 x).ncard + M := by
  let R := {a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x
  let T := {a ∈ A | ∀ n ∈ insert m u, a < n → (n-a).Prime} ∩ Icc 1 x
  have h : R \ Icc 1 M ⊆ T := by
    rintro a ⟨⟨⟨ha, hp⟩, hx⟩, hM⟩
    refine ⟨⟨ha, ?_⟩, hx⟩
    intro n hn han
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact hp han
    · exact (hM ⟨hx.1, han.le.trans (hu n hn')⟩).elim
  have hc := Set.ncard_le_ncard h ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
  have hab := Set.ncard_le_ncard_sdiff_add_ncard R (Icc 1 M) (Set.finite_Icc 1 M)
  rw [Set.ncard_Icc_nat, Nat.add_sub_cancel] at hab
  exact hab.trans (Nat.add_le_add hc le_rfl)

set_option maxHeartbeats 600000 in
/-- One-center tests imply infinitely many simultaneous centers with
any prescribed divergent additive error. The error vanishes up to
the last seed center, and the new set is a subset of the original one. -/
theorem fusion (D N : ℕ) (s : Finset ℕ) (A : Set ℕ)
    (hs : ∀ n ∈ s, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime)
    (h : ∀ b : ℕ, ∃ m > b, (∀ a ∈ A, 0 < a → a ≤ b → (m-a).Prime) ∧
          ∀ x ≥ N, Nat.primeCounting x ≤ D *
            ({a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x).ncard)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ B : Set ℕ, B ⊆ A ∧ (∀ n ∈ s, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      (∃ᶠ n in atTop, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      ∀ x ≥ N, Nat.primeCounting x ≤ D * (B ∩ Icc 1 x).ncard +
        if ∃ n ∈ s, x < n then 0 else f x := by
  classical
  let e := fun x : ℕ => if ∃ n ∈ s, x < n then 0 else f x
  let U := fun (u : Finset ℕ) (x : ℕ) =>
    {a ∈ A | ∀ n ∈ u, a < n → (n-a).Prime} ∩ Icc 1 x
  let P := fun u : Finset ℕ => ∀ x ≥ N,
    Nat.primeCounting x ≤ D * (U u x).ncard + e x
  have fin (u : Finset ℕ) (x : ℕ) : (U u x).Finite :=
    (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have start : P s := by
    intro x hx
    obtain ⟨m, _, _, hm⟩ := h 0
    refine (hm x hx).trans (le_trans (Nat.mul_le_mul_left D ?_) (Nat.le_add_right _ _))
    refine Set.ncard_le_ncard ?_ (fin s x)
    intro a ha
    exact ⟨⟨ha.1.1, fun n hn han => hs n hn a ha.1.1 ha.2.1 han⟩, ha.2⟩
  refine assemble D N e s A P start ?_ (fun u hu x hx _ => hu x hx)
  intro u hu b
  let M := (s ∪ u).sup id
  have old (n : ℕ) (hn : n ∈ u) : n ≤ M :=
    Finset.le_sup (f := id) (Finset.mem_union_right s hn)
  have seed (n : ℕ) (hn : n ∈ s) : n ≤ M :=
    Finset.le_sup (f := id) (Finset.mem_union_left u hn)
  obtain ⟨z, hz⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop (D*M)))
  let c := max b (max M z)
  have hbc : b ≤ c := le_max_left _ _
  have hMc : M ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hzc : z ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, hcm, hagree, hone⟩ := h c
  refine ⟨m, hbc.trans hcm.le, ?_⟩
  intro x hx
  by_cases hxc : x ≤ c
  · refine (hu x hx).trans (Nat.add_le_add (Nat.mul_le_mul_left D ?_) le_rfl)
    refine Set.ncard_le_ncard ?_ (fin (insert m u) x)
    intro a ha
    refine ⟨⟨ha.1.1, ?_⟩, ha.2⟩
    intro n hn han
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact hagree a ha.1.1 ha.2.1 (ha.2.2.trans hxc)
    · exact ha.1.2 n hn' han
  have hcx := lt_of_not_ge hxc
  have hfree : ¬ ∃ n ∈ s, x < n := by
    rintro ⟨n, hn, hxn⟩
    exact (not_lt_of_ge ((seed n hn).trans (hMc.trans hcx.le))) hxn
  have he : D * M ≤ e x := by
    dsimp only [e]
    rw [if_neg hfree]
    exact hz x (hzc.trans hcx.le)
  have hcost := Nat.mul_le_mul_left D (insertion_bound A u M m x old)
  rw [Nat.mul_add] at hcost
  exact (hone x hx).trans (hcost.trans (Nat.add_le_add le_rfl he))

set_option maxHeartbeats 600000 in
/-- No deterioration of the constant in the lower limit. Specialize
the independent error allowance to the integer square root of π. -/
theorem density_preserved (D N : ℕ) (hD : 0 < D) (s : Finset ℕ) (A : Set ℕ)
    (hs : ∀ n ∈ s, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime)
    (h : ∀ b : ℕ, ∃ m > b, (∀ a ∈ A, 0 < a → a ≤ b → (m-a).Prime) ∧
          ∀ x ≥ N, Nat.primeCounting x ≤ D *
            ({a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x).ncard) :
    ∃ B : Set ℕ, B ⊆ A ∧ (∀ n ∈ s, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      (∃ᶠ n in atTop, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
      1 / (D : ℝ) ≤ liminf (primeDensityRatio B) atTop := by
  let f := fun x => Nat.sqrt (Nat.primeCounting x)
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 (fun m => ?_)
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (m*m))] with x hx
    exact Nat.le_sqrt.mpr hx
  obtain ⟨B, hsub, hb, hw, hcount⟩ := fusion D N s A hs h f hf
  refine ⟨B, hsub, hb, hw, ?_⟩
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  by_contra! hlt
  obtain ⟨r, hbad, hr⟩ := exists_between hlt
  have hp := sub_pos.mpr ((lt_div_iff₀ hd).mp hr)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
  apply (not_le_of_gt hbad)
  apply le_liminf_of_le
  · apply IsCoboundedUnder.of_frequently_le (a := (1 : ℝ))
    apply frequently_atTop.mpr
    intro i
    obtain ⟨n, hn, hh⟩ := frequently_atTop.mp hw (i+1)
    exact ⟨n-1, by omega, ratio_before_witness B n hh⟩
  filter_upwards [eventually_ge_atTop N, hf.eventually (eventually_ge_atTop (k+1)),
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with x hx hkx hpos
  let p := Nat.primeCounting x
  let b := (B ∩ Icc 1 x).ncard
  have hpos' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p from hpos)
  have hsf : (k+1) * f x ≤ p :=
    (Nat.mul_le_mul_right (f x) hkx).trans (Nat.sqrt_le _)
  have hsmall : (f x : ℝ) ≤ (1-r*D) * (p : ℝ) := by
    calc
      (f x : ℝ) = 1 / ((k : ℝ) + 1) * (((k : ℝ) + 1) * f x) := by field_simp
      _ ≤ (1-r*D) * (p : ℝ) := mul_le_mul hk.le (by exact_mod_cast hsf) (by positivity) hp.le
  have haux : p ≤ D*b + f x := by
    refine (hcount x hx).trans (Nat.add_le_add le_rfl ?_)
    split <;> simp
  have hc : (p : ℝ) ≤ (D : ℝ) * b + f x := by exact_mod_cast haux
  change r ≤ (b : ℝ) / p
  apply (le_div_iff₀ hpos').mpr
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hsmall, hc]

set_option maxHeartbeats 600000 in
/-- A criterion for the original existence question, without any
infinite simultaneous-prime requirement on the right side. -/
theorem one_center_iff :
    (∃ B : Set ℕ, (∃ᶠ n in atTop, ∀ a ∈ B, 0 < a → a < n → (n-a).Prime) ∧
        liminf (primeDensityRatio B) atTop > 0) ↔
    ∃ (D N : ℕ) (A : Set ℕ), 0 < D ∧
       ∀ b : ℕ, ∃ m > b, (∀ a ∈ A, 0 < a → a ≤ b → (m-a).Prime) ∧
         ∀ x ≥ N, Nat.primeCounting x ≤ D *
           ({a ∈ A | a < m → (m-a).Prime} ∩ Icc 1 x).ncard := by
  constructor
  · rintro ⟨A, hw, hd⟩
    obtain ⟨d, hd'⟩ := exists_nat_one_div_lt hd
    have hnonneg : atTop.IsBoundedUnder (· ≥ ·) (primeDensityRatio A) := by
      refine ⟨0, ?_⟩
      change ∀ᶠ x : ℕ in atTop, 0 ≤ primeDensityRatio A x
      apply Eventually.of_forall
      intro x
      unfold primeDensityRatio
      positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hd' hnonneg)
    refine ⟨d+1, max N 2, A, by omega, ?_⟩
    intro b
    obtain ⟨m, hm, hp⟩ := frequently_atTop.mp hw (b+1)
    refine ⟨m, hm, fun a ha hpos hab => hp a ha hpos (by omega), ?_⟩
    intro x hx
    have hpi : 0 < Nat.primeCounting x := by
      rw [← Nat.primesLE_card_eq_primeCounting, Finset.card_pos]
      exact ⟨2, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩⟩
    have hratio := (hN x (by omega)).le
    unfold primeDensityRatio at hratio
    have hreal := (div_le_div_iff₀ (by positivity) (by exact_mod_cast hpi)).mp hratio
    rw [one_mul, mul_comm] at hreal
    refine (show Nat.primeCounting x ≤ (d+1) * (A ∩ Icc 1 x).ncard by exact_mod_cast hreal).trans
      (Nat.mul_le_mul_left _ ?_)
    refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
    intro a ha
    exact ⟨⟨ha.1, hp a ha.1 ha.2.1⟩, ha.2⟩
  · rintro ⟨D, N, A, hD, h⟩
    obtain ⟨B, _, _, hw, hd⟩ := density_preserved D N hD ∅ A (by simp) h
    exact ⟨B, hw, lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (D : ℝ)) hd⟩

/-- A simultaneous set supplies the finite counts on every tested prefix. -/
theorem finite_test (D : ℕ) (A : Set ℕ) (t : Finset ℕ)
    (ht : ∀ n ∈ t, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime)
    (x : ℕ) (hc : Nat.primeCounting x ≤ D * (A ∩ Icc 1 x).ncard) :
    Nat.primeCounting x ≤ D *
      ((Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n-a).Prime)).card := by
  let U := (Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n-a).Prime)
  have hsub : A ∩ Icc 1 x ⊆ (U : Set ℕ) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha.2,
      fun n hn => ht n hn a ha.1 ha.2.1⟩
  have h := Set.ncard_le_ncard hsub U.finite_toSet
  rw [Set.ncard_coe_finset] at h
  exact hc.trans (Nat.mul_le_mul_left _ h)

/-- The exact infinite form of the tightness conclusion at a fixed seed. -/
theorem exact_family (htight : OMA.R_Erdos428_erdos_428_R1.H2)
    (D N : ℕ) (hD : 0 < D) (s : Finset ℕ)
    (h : ∀ k : ℕ, ∃ t : Finset ℕ, s ⊆ t ∧ k ≤ t.card ∧
      ∀ x ≥ N, (∃ n ∈ t, x < n) → Nat.primeCounting x ≤ D *
        ((Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n-a).Prime)).card) :
    ∃ A : Set ℕ, (∀ n ∈ s, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
      (∃ᶠ n in atTop, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
      ∀ x ≥ N, Nat.primeCounting x ≤ D * (A ∩ Icc 1 x).ncard := by
  let good := fun t : Finset ℕ => ∀ x ≥ N, (∃ n ∈ t, x < n) →
    Nat.primeCounting x ≤ D *
      ((Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n-a).Prime)).card
  let P := fun u : Finset ℕ => ∀ k : ℕ, ∃ t : Finset ℕ, u ⊆ t ∧ k ≤ t.card ∧ good t
  have step (u) (hu : P u) (b : ℕ) : ∃ m ≥ b, P (insert m u) := by
    obtain ⟨B, hB⟩ := htight D N hD u hu b
    exact extend_center good u b B hB
  have count (u) (hu : P u) (x) (hx : x ≥ N) (hm : ∃ n ∈ u, x < n) :
      Nat.primeCounting x ≤ D *
        ({a ∈ (univ : Set ℕ) | ∀ n ∈ u, a < n → (n-a).Prime} ∩ Icc 1 x).ncard + 0 := by
    obtain ⟨m, hm, hxm⟩ := hm
    obtain ⟨t, hut, _, ht⟩ := hu 0
    let V := (Finset.Icc 1 x).filter (fun a => ∀ n ∈ t, a < n → (n-a).Prime)
    have hsub : (V : Set ℕ) ⊆
        {a ∈ (univ : Set ℕ) | ∀ n ∈ u, a < n → (n-a).Prime} ∩ Icc 1 x := by
      intro a ha
      obtain ⟨ha', hall⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨Set.mem_univ _, fun n hn => hall n (hut hn)⟩, Finset.mem_Icc.mp ha'⟩
    have hv := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset] at hv
    exact (ht x hx ⟨m, hut hm, hxm⟩).trans (Nat.mul_le_mul_left D hv)
  obtain ⟨A, _, ha, hw, hc⟩ := assemble D N (fun _ => 0) s univ P h step count
  exact ⟨A, ha, hw, hc⟩

set_option maxHeartbeats 600000 in
/-- Both new questions are necessary. In particular the attainment
question imposes no extra regularity on prime patterns. -/
theorem necessary (htight : OMA.R_Erdos428_erdos_428_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro D N hD
    dsimp only
    intro s h k
    obtain ⟨A, hs, hw, hc⟩ := exact_family htight D N hD s h
    obtain ⟨u, hu, hcard⟩ := (Nat.frequently_atTop_iff_infinite.mp hw).exists_subset_card_eq k
    refine ⟨s ∪ u, A, Finset.subset_union_left, hcard.ge.trans
      (Finset.card_le_card Finset.subset_union_right), ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_union.mp hn with hn | hn
      · exact hs n hn
      · exact hu hn
    intro b
    obtain ⟨m, hm, hp⟩ := frequently_atTop.mp hw (b+1)
    refine ⟨m, hm, fun a ha hpos hab => hp a ha hpos (by omega), ?_⟩
    intro x hx
    refine (hc x hx).trans (Nat.mul_le_mul_left D ?_)
    refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
    intro a ha
    exact ⟨⟨ha.1, hp a ha.1 ha.2.1⟩, ha.2⟩
  · intro D N hD s
    dsimp only
    intro h
    apply exact_family htight D N hD s
    intro k
    obtain ⟨t, A, hs, hk, ht, _, hc⟩ := h k id tendsto_id
    refine ⟨t, hs, hk, ?_⟩
    intro x hx hn
    have hb := hc x hx
    rw [if_pos hn, Nat.add_zero] at hb
    exact finite_test D A t ht x hb

theorem main : H1 → H2 → OMA.R_Erdos428_erdos_428_R1.H2 := by
  intro h₁ h₂ D N hD
  dsimp only
  intro s h L
  have exact_seed := h₂ D N hD s
  dsimp only at exact_seed
  have lift (k : ℕ) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
      ∃ (t : Finset ℕ) (A : Set ℕ), s ⊆ t ∧ k ≤ t.card ∧
        (∀ n ∈ t, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
        (∃ᶠ n in atTop, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
        ∀ x ≥ N, Nat.primeCounting x ≤ D * (A ∩ Icc 1 x).ncard +
          if ∃ n ∈ t, x < n then 0 else f x := by
    obtain ⟨t, A, hs, hk, ht, htest⟩ := h₁ D N hD s h k
    obtain ⟨B, _, hb, hw, hc⟩ := fusion D N t A ht htest f hf
    exact ⟨t, B, hs, hk, hb, hw, hc⟩
  obtain ⟨A, hs, hw, hc⟩ := exact_seed lift
  obtain ⟨m, hm, hp⟩ := frequently_atTop.mp hw L
  refine ⟨m, fun k => ?_⟩
  obtain ⟨u, hu, hcard⟩ := (Nat.frequently_atTop_iff_infinite.mp hw).exists_subset_card_eq k
  let t := insert m (s ∪ u)
  have ht (n) (hn : n ∈ t) : ∀ a ∈ A, 0 < a → a < n → (n-a).Prime := by
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact hp
    rcases Finset.mem_union.mp hn with hn | hn
    · exact hs n hn
    · exact hu hn
  have hst : s ⊆ t := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hut : u ⊆ t := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  exact ⟨t, hst, hcard.ge.trans (Finset.card_le_card hut),
    fun x hx _ => finite_test D A t ht x (hc x hx),
    m, Finset.mem_insert_self .., hm, le_rfl⟩

theorem characterization : OMA.R_Erdos428_erdos_428_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_Erdos428_erdos_428_R1_H2_R1
