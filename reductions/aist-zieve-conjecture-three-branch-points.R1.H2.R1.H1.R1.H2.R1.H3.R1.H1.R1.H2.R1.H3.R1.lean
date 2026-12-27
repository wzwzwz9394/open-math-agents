import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1
-- Credit: @pokemonlover1234
--
-- Lossless 3-way terminal reduction of the genus-0 single-leaf odd_cnt >= 3 stratum H3
-- (A = {p, q, 1^s}, 3 <= p <= q, s >= 2, B = {1, w} + Bp0, C = {v} + Cp0, w, v >= 3,
-- C.gcd = 1, odd(B) + odd(C) >= 3).
-- Inside R1 itself we:
-- 1. Unpack the unordered triple {A, B, C} = {a, b, c} cleanly via cyclic rotation and
-- inversion, proving 3 <= p <= q, s >= 2, |Bp0| >= 2, |Cp0| >= 3, C.gcd = 1, and
-- B.card <= s + 2 or C.card <= s + 2.
-- 2. Prove the complete (w, v) = (3, 3) boundary family unconditionally via 2-edge gluing
-- (realizable_h3_w3v3), reducing all remaining triples to w + v >= 7.
-- 3. Prove Odd ((Bp0 + Cp0).gcd) from 3 <= odd(B) + odd(C) and parity of B.sum = C.sum,
-- eliminating (Bp0 + Cp0).gcd = 2 cleanly.
-- Splits the remaining w + v >= 7 triples along exact proof-engine boundaries into three
-- disjoint terminal leaves (each with a prebuilt, Lean-verified proof under 512 KiB):
-- H1 (Case 2):  3 <= (Bp0 + Cp0).gcd.
-- H2 (Case 1A): (Bp0 + Cp0).gcd = 1, w = 3, 4 <= v, Bp0 constant 3 or constant 2.
-- H3 (Case 1B): (Bp0 + Cp0).gcd = 1, 4 <= w or (w = 3 and 2 in Bp0 and 3 in Bp0).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma a_split_r2 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ a = p ::ₘ q ::ₘ Multiset.replicate (a.count 1) 1 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hne with ⟨p, hp_f, hp_le⟩
  have her_card : ((a.filter (2 ≤ ·)).erase p).card = 1 := by
    rw [Multiset.card_erase_of_mem hp_f, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨q, hq_er⟩
  have hfilt_eq : a.filter (2 ≤ ·) = p ::ₘ {q} := by
    rw [← Multiset.cons_erase hp_f, hq_er]
  have hq_f : q ∈ a.filter (2 ≤ ·) := by rw [hfilt_eq]; simp
  have ha_lt2 : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 x hm; omega)
  refine ⟨p, q, (Multiset.mem_filter.mp hp_f).2, hp_le q hq_f, ?_⟩
  have h1 := Multiset.filter_add_not (2 ≤ ·) a
  rw [hfilt_eq, ha_lt2] at h1
  conv_lhs => rw [← h1]
  simp only [← Multiset.singleton_add]; abel

/-- Cyclic rotation of realizability `(a, b, c) -> (b, c, a)`. -/
private lemma realizable_rot_abc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = b ∧ fullCycleType y = c ∧ fullCycleType z = a ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hxyz' : y * z * x = 1 := by
    calc y * z * x = x⁻¹ * (x * y * z) * x := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive y z x := by
    have hset : ({x, y, z} : Set (Perm (Fin d))) = {y, z, x} := by
      ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hset ▸ hg, hgi⟩
  exact ⟨y, z, x, hfy, hfz, hfx, hxyz', htr'⟩

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

-- Write your proof section here (keep 'end <namespace>' at the bottom).

/-- Leaf H3 Section 1: `(w, v) = (3, 3)` reduces to two exact 1-parameter families,
    both closed by 2-edge gluing via `universal_multiTree_edgeAt`. -/
private lemma realizable_h3_w3v3 {d p q s : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hB_b : Branch d B) (hC_b : Branch d C)
    (_hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card)
    (hBC : B.card + C.card = p + q)
    (hmin_s : B.card ≤ s + 2 ∨ C.card ≤ s + 2)
    (hB1 : B.count 1 = 1) (hC1 : 1 ∉ C)
    (hB_le3 : ∀ x ∈ B, x ≤ 3) (hC_le3 : ∀ y ∈ C, y ≤ 3)
    (h3B : 3 ∈ B) (h3C : 3 ∈ C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hBpos : ∀ x ∈ B, 0 < x := hB_b.1
  have hCpos : ∀ y ∈ C, 0 < y := hC_b.1
  have hBsum : B.sum = d := hB_b.2.1
  have hCsum : C.sum = d := hC_b.2.1
  have hCgcd : C.gcd = 1 := hC_b.2.2.2
  have hBcs := multiset_card_sum_123 hBpos hB_le3
  have hCcs := multiset_card_sum_123 hCpos hC_le3
  have hC_cnt1 : C.count 1 = 0 := Multiset.count_eq_zero.mpr hC1
  set b2 := B.count 2; set b3 := B.count 3
  set c2 := C.count 2; set c3 := C.count 3
  have hb3_1 : 1 ≤ b3 := Multiset.count_pos.mpr h3B
  have hc3_1 : 1 ≤ c3 := Multiset.count_pos.mpr h3C
  have hc2_1 : 1 ≤ c2 := by
    by_contra h0
    have hc2_0 : c2 = 0 := by omega
    have h3dvd : 3 ∣ C.gcd := by
      rw [Multiset.dvd_gcd]; intro y hy
      have h1 := hCpos y hy; have h3 := hC_le3 y hy
      have hne1 : y ≠ 1 := fun h => hC1 (h ▸ hy)
      have hne2 : y ≠ 2 := fun h => by
        have : 0 < C.count 2 := Multiset.count_pos.mpr (h ▸ hy); omega
      have : y = 3 := by omega
      rw [this]
    rw [hCgcd] at h3dvd; exact absurd (Nat.le_of_dvd (by omega) h3dvd) (by omega)
  have hB_rep : B = 1 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate b3 3) := by
    ext x
    by_cases h1 : x = 1
    · subst h1; simp [hB1, Multiset.mem_replicate]
    · by_cases h2 : x = 2
      · subst h2; simp [b2, Multiset.mem_replicate]
      · by_cases h3 : x = 3
        · subst h3; simp [b3, Multiset.mem_replicate]
        · have h0 : B.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => by
            have := hBpos x hm; have := hB_le3 x hm; omega)
          simp [h0, h1, h2, h3, Multiset.mem_replicate]
  have hC_rep : C = Multiset.replicate c2 2 + Multiset.replicate c3 3 := by
    ext y
    by_cases h2 : y = 2
    · subst h2; simp [c2, Multiset.mem_replicate]
    · by_cases h3 : y = 3
      · subst h3; simp [c3, Multiset.mem_replicate]
      · have h0 : C.count y = 0 := Multiset.count_eq_zero.mpr (fun hm => by
          have := hCpos y hm; have := hC_le3 y hm
          have hne1 : y ≠ 1 := fun h => hC1 (h ▸ hm); omega)
        simp [h0, h2, h3, Multiset.mem_replicate]
  have hfam : (b2 = 0 ∧ c2 = 2 ∧ b3 = c3 + 1) ∨ (b2 = 2 ∧ c2 = 1 ∧ c3 = b3 + 1) := by
    clear * - hBcs hCcs hB1 hC_cnt1 hBsum hCsum hBC hmin_s hd hb3_1 hc3_1 hc2_1; omega
  rcases hfam with ⟨hb2_0, hc2_2, hb3_eq⟩ | ⟨hb2_2, hc2_1, hc3_eq⟩
  · -- Family 1: B = [1, 3^{c3+1}], C = [2, 2, 3^{c3}], p + q = 2*c3 + 4
    have hc3_2 : 2 ≤ c3 := by clear * - hCcs hC_cnt1 hc2_2 hC4; omega
    rcases Nat.even_or_odd p with ⟨k, hp_ev⟩ | ⟨k, hp_od⟩
    · -- p = 2*k (even, k >= 2): glue (w=3, v=3) with (w1=1, v1=2) and (w2=2, v2=1)
      set m := k - 1
      have hm1 : 1 ≤ m := by clear * - hp3 hp_ev; omega
      have hm_lt : m < c3 := by clear * - hBcs hCcs hB1 hC_cnt1 hb2_0 hc2_2 hb3_eq hBC hpq hp_ev hc3_2 hm1; omega
      have hT1 : HasMultiTreeEdgeAt (3 * m + 2) (1 ::ₘ 1 ::ₘ Multiset.replicate m 3)
          (2 ::ₘ Multiset.replicate m 3) 1 2 := by
        apply universal_multiTree_edgeAt
        · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm1; omega
        · omega
        · omega
        · omega
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · rw [Multiset.mem_replicate] at h; clear * - h; omega
        · intro y hy; rw [Multiset.mem_replicate] at hy; clear * - hy; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm1; omega
        · exact Or.inl (Multiset.mem_cons_self _ _)
      have hT2_mt : HasMultiTree (3 * (c3 - m) + 1) (1 ::ₘ Multiset.replicate (c3 - m) 3)
          (2 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3) := by
        apply universal_multiTree (2 * (c3 - m) + 2)
        · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega
        · exact Multiset.cons_ne_zero
        · exact Multiset.cons_ne_zero
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · rw [Multiset.mem_replicate] at h; clear * - h; omega
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
          · omega
          · rcases Multiset.mem_cons.mp h with rfl | h2
            · omega
            · rw [Multiset.mem_replicate] at h2; clear * - h2; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * - hm_lt; omega
        · have hg : ((1 ::ₘ Multiset.replicate (c3 - m) 3) + (2 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3)).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (by simp)
          rw [hg, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega
      have hT2 : HasMultiTreeEdgeAt (3 * (c3 - m) + 2) (2 ::ₘ Multiset.replicate (c3 - m) 3)
          (1 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3) 2 1 :=
        multiTree_to_edge_w1 (by omega) (by omega)
          (by simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega)
          (by simpa using hT2_mt)
      rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      apply realizable_cast (by clear * - hBcs hB1 hBsum hb2_0 hb3_eq hm_lt; omega :
        (3 * m + 2) + (3 * (c3 - m) + 2) = d)
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]
        have hf1 : (1 ::ₘ Multiset.replicate m 3).card + (Multiset.replicate m 3).card + 1 = p := by
          simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hp3 hp_ev; omega
        have hf2 : (Multiset.replicate (c3 - m) 3).card + (2 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3).card + 1 = q := by
          simp only [Multiset.card_cons, Multiset.card_replicate]
          clear * - hBcs hCcs hB1 hC_cnt1 hb2_0 hc2_2 hb3_eq hBC hp3 hp_ev hm_lt; omega
        rw [hf1, hf2]
        have hs_eq : (3 * m + 2 - p) + (3 * (c3 - m) + 2 - q) = s := by
          clear * - hBcs hCcs hB1 hC_cnt1 hBsum hb2_0 hc2_2 hb3_eq hBC hd hp3 hp_ev hm_lt hm1; omega
        rw [← hs_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
      · rw [hfy, hB_rep, hb2_0, hb3_eq]; simp only [Multiset.replicate_zero, zero_add]
        have : 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate (c3 - m) 3) = Multiset.replicate (c3 + 1) 3 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hm_lt; omega
        rw [← this]; simp only [← Multiset.singleton_add]; abel
      · rw [hfz, hC_rep, hc2_2]
        have : 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate (c3 - m - 1) 3) = Multiset.replicate c3 3 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hm_lt; omega
        have h22 : Multiset.replicate 2 2 = 2 ::ₘ {2} := rfl
        rw [← this, h22]; simp only [← Multiset.singleton_add]; abel
    · -- p = 2*k + 1 (odd, k >= 1): glue (w=3, v=3) with (w1=2, v1=1) and (w2=1, v2=2)
      set m := k - 1
      have hk1 : 1 ≤ k := by clear * - hp3 hp_od; omega
      have hm_lt : m < c3 := by clear * - hBcs hCcs hB1 hC_cnt1 hb2_0 hc2_2 hb3_eq hBC hpq hp_od hc3_2; omega
      have hT1 : HasMultiTreeEdgeAt (3 * m + 3) (2 ::ₘ 1 ::ₘ Multiset.replicate m 3)
          (1 ::ₘ 2 ::ₘ Multiset.replicate m 3) 2 1 := by
        apply universal_multiTree_edgeAt
        · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
        · omega
        · omega
        · omega
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · rw [Multiset.mem_replicate] at h; clear * - h; omega
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
          · omega
          · rw [Multiset.mem_replicate] at h; clear * - h; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
        · exact Or.inl (Multiset.mem_cons_self _ _)
      have hT2_mt : HasMultiTree (3 * (c3 - m)) (Multiset.replicate (c3 - m) 3)
          (1 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3) := by
        apply universal_multiTree (2 * (c3 - m) + 1)
        · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega
        · exact Multiset.card_pos.mp (by simp; clear * - hm_lt; omega)
        · exact Multiset.cons_ne_zero
        · intro x hx; rw [Multiset.mem_replicate] at hx; clear * - hx; omega
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
          · omega
          · rcases Multiset.mem_cons.mp h with rfl | h2
            · omega
            · rw [Multiset.mem_replicate] at h2; clear * - h2; omega
        · simp only [Multiset.sum_replicate, smul_eq_mul]; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * - hm_lt; omega
        · have hg : (Multiset.replicate (c3 - m) 3 + (1 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3)).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (by simp)
          rw [hg, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega
      have hT2 : HasMultiTreeEdgeAt (3 * (c3 - m) + 1) (1 ::ₘ Multiset.replicate (c3 - m) 3)
          (2 ::ₘ 2 ::ₘ Multiset.replicate (c3 - m - 1) 3) 1 2 :=
        multiTree_to_edge_1v (by omega) (by omega)
          (by simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hm_lt; omega)
          (by simpa using hT2_mt)
      rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      apply realizable_cast (by clear * - hBcs hB1 hBsum hb2_0 hb3_eq hm_lt; omega :
        (3 * m + 3) + (3 * (c3 - m) + 1) = d)
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]
        have hf1 : (1 ::ₘ Multiset.replicate m 3).card + (2 ::ₘ Multiset.replicate m 3).card + 1 = p := by
          simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hp_od hk1; omega
        have hf2 : (Multiset.replicate (c3 - m) 3).card + (2 ::ₘ Multiset.replicate (c3 - m - 1) 3).card + 1 = q := by
          simp only [Multiset.card_cons, Multiset.card_replicate]
          clear * - hBcs hCcs hB1 hC_cnt1 hb2_0 hc2_2 hb3_eq hBC hp_od hk1 hm_lt; omega
        rw [hf1, hf2]
        have hs_eq : (3 * m + 3 - p) + (3 * (c3 - m) + 1 - q) = s := by
          clear * - hBcs hCcs hB1 hC_cnt1 hBsum hb2_0 hc2_2 hb3_eq hBC hd hp_od hk1 hm_lt; omega
        rw [← hs_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
      · rw [hfy, hB_rep, hb2_0, hb3_eq]; simp only [Multiset.replicate_zero, zero_add]
        have : 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate (c3 - m) 3) = Multiset.replicate (c3 + 1) 3 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hm_lt; omega
        rw [← this]; simp only [← Multiset.singleton_add]; abel
      · rw [hfz, hC_rep, hc2_2]
        have : 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate (c3 - m - 1) 3) = Multiset.replicate c3 3 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hm_lt; omega
        have h22 : Multiset.replicate 2 2 = 2 ::ₘ {2} := rfl
        rw [← this, h22]; simp only [← Multiset.singleton_add]; abel
  · -- Family 2: B = [1, 2, 2, 3^{b3}], C = [2, 3^{b3+1}], p + q = 2*b3 + 5
    have hb3_2 : 2 ≤ b3 := by clear * - hCcs hC_cnt1 hc2_1 hc3_eq hC4; omega
    have hsplit_oe : ∃ f1 f2 k m : ℕ,
        ((f1 = p ∧ f2 = q) ∨ (f1 = q ∧ f2 = p)) ∧
        f1 = 2 * k + 1 ∧ f2 = 2 * m + 2 ∧ 1 ≤ k ∧ 1 ≤ m ∧ k + m = b3 + 1 := by
      have hpq_sum : p + q = 2 * b3 + 5 := by
        clear * - hBcs hCcs hB1 hC_cnt1 hb2_2 hc2_1 hc3_eq hBC; omega
      rcases Nat.even_or_odd p with ⟨t, hp_ev⟩ | ⟨t, hp_od⟩
      · refine ⟨q, p, b3 + 2 - t, t - 1, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (clear * - hp3 hpq hpq_sum hp_ev; omega)
      · refine ⟨p, q, t, b3 + 1 - t, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (clear * - hp3 hpq hpq_sum hp_od; omega)
    rcases hsplit_oe with ⟨f1, f2, k, m, hord, hf1_eq, hf2_eq, hk1, hm1, hkm⟩
    have hfin : ∀ (g1 g2 : ℕ), ((g1 = p ∧ g2 = q) ∨ (g1 = q ∧ g2 = p)) →
        (∃ x y z : Perm (Fin d), fullCycleType x = g1 ::ₘ g2 ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z) →
        ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = B ∧ fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
      intro g1 g2 ho ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      · exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
    have hk_le : k ≤ b3 := by clear * - hkm hm1; omega
    apply hfin f1 f2 hord
    have hT1 : HasMultiTreeEdgeAt (3 * k) (2 ::ₘ 1 ::ₘ Multiset.replicate (k - 1) 3)
        (1 ::ₘ 2 ::ₘ Multiset.replicate (k - 1) 3) 2 1 := by
      apply universal_multiTree_edgeAt
      · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hk1; omega
      · omega
      · omega
      · omega
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
        · omega
        · rw [Multiset.mem_replicate] at h; clear * - h; omega
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
        · omega
        · rw [Multiset.mem_replicate] at h; clear * - h; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * - hk1; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * - hk1; omega
      · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hk1; omega
      · exact Or.inl (Multiset.mem_cons_self _ _)
    have hT2_mt : HasMultiTree (3 * (b3 - k) + 4) (2 ::ₘ 2 ::ₘ Multiset.replicate (b3 - k) 3)
        (1 ::ₘ Multiset.replicate (b3 + 1 - k) 3) := by
      apply universal_multiTree (2 * (b3 - k) + 4)
      · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hk_le; omega
      · exact Multiset.cons_ne_zero
      · exact Multiset.cons_ne_zero
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
        · omega
        · rcases Multiset.mem_cons.mp h with rfl | h2
          · omega
          · rw [Multiset.mem_replicate] at h2; clear * - h2; omega
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
        · omega
        · rw [Multiset.mem_replicate] at h; clear * - h; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * - hk_le; omega
      · have hg : ((2 ::ₘ 2 ::ₘ Multiset.replicate (b3 - k) 3) + (1 ::ₘ Multiset.replicate (b3 + 1 - k) 3)).gcd = 1 :=
          multiset_gcd_eq_one_of_mem_one (by simp)
        rw [hg, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hk_le; omega
    have hT2 : HasMultiTreeEdgeAt (3 * (b3 - k) + 5) (1 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (b3 - k) 3)
        (2 ::ₘ Multiset.replicate (b3 + 1 - k) 3) 1 2 :=
      multiTree_to_edge_1v (by omega) (by omega)
        (by simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hk_le; omega)
        (by simpa using hT2_mt)
    rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    apply realizable_cast (by clear * - hBcs hB1 hBsum hb2_2 hk_le; omega :
      3 * k + (3 * (b3 - k) + 5) = d)
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hf1' : (1 ::ₘ Multiset.replicate (k - 1) 3).card + (2 ::ₘ Multiset.replicate (k - 1) 3).card + 1 = f1 := by
        simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hf1_eq hk1; omega
      have hf2' : (2 ::ₘ 2 ::ₘ Multiset.replicate (b3 - k) 3).card +
          (Multiset.replicate (b3 + 1 - k) 3).card + 1 = f2 := by
        simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hf2_eq hkm hk_le; omega
      rw [hf1', hf2']
      have hs_eq : (3 * k - f1) + (3 * (b3 - k) + 5 - f2) = s := by
        have hpq_eq : f1 + f2 = p + q := by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        clear * - hBcs hB1 hBsum hb2_2 hd hpq_eq hf1_eq hf2_eq hkm hk_le hk1; omega
      rw [← hs_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    · rw [hfy, hB_rep, hb2_2]
      have : 3 ::ₘ (Multiset.replicate (k - 1) 3 + Multiset.replicate (b3 - k) 3) = Multiset.replicate b3 3 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hk1 hk_le; omega
      have h22 : Multiset.replicate 2 2 = 2 ::ₘ {2} := rfl
      rw [← this, h22]; simp only [← Multiset.singleton_add]; abel
    · rw [hfz, hC_rep, hc2_1, hc3_eq]
      have : 3 ::ₘ (Multiset.replicate (k - 1) 3 + Multiset.replicate (b3 + 1 - k) 3) = Multiset.replicate (b3 + 1) 3 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; clear * - hk1 hk_le; omega
      have h21 : Multiset.replicate 1 2 = {2} := rfl
      rw [← this, h21]; simp only [← Multiset.singleton_add]; abel

private lemma multiset_pair_eq {α : Type*} [DecidableEq α] {x y u v : α}
    (h : ({x, y} : Multiset α) = {u, v}) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x ∈ ({u, v} : Multiset α) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have h2 : ({y} : Multiset α) = {v} := by
      have := congrArg (fun m : Multiset α => m.erase x) h
      simpa [Multiset.insert_eq_cons] using this
    exact Multiset.singleton_inj.mp h2
  · right; refine ⟨rfl, ?_⟩
    have h2 : ({y} : Multiset α) = {u} := by
      have := congrArg (fun m : Multiset α => m.erase x) h
      have hcomm : ({u, x} : Multiset α) = {x, u} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
      rw [hcomm] at this
      simpa [Multiset.insert_eq_cons] using this
    exact Multiset.singleton_inj.mp h2

private lemma multiset_triple_eq {α : Type*} [DecidableEq α] {A B C a b c : α}
    (h : ({A, B, C} : Multiset α) = {a, b, c}) :
    (A = a ∧ ((B = b ∧ C = c) ∨ (B = c ∧ C = b))) ∨
    (A = b ∧ ((B = a ∧ C = c) ∨ (B = c ∧ C = a))) ∨
    (A = c ∧ ((B = a ∧ C = b) ∨ (B = b ∧ C = a))) := by
  have hA : A ∈ ({a, b, c} : Multiset α) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl
  · left; refine ⟨rfl, multiset_pair_eq ?_⟩
    have := congrArg (fun m : Multiset α => m.erase A) h
    simpa [Multiset.insert_eq_cons] using this
  · right; left; refine ⟨rfl, multiset_pair_eq ?_⟩
    have := congrArg (fun m : Multiset α => m.erase A) h
    have hcomm : ({a, A, c} : Multiset α) = {A, a, c} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    rw [hcomm] at this
    simpa [Multiset.insert_eq_cons] using this
  · right; right; refine ⟨rfl, multiset_pair_eq ?_⟩
    have := congrArg (fun m : Multiset α => m.erase A) h
    have hcomm : ({a, b, A} : Multiset α) = {A, a, b} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    rw [hcomm] at this
    simpa [Multiset.insert_eq_cons] using this

private lemma even_sum_of_all_even {s : Multiset ℕ} (h : ∀ x ∈ s, 2 ∣ x) : 2 ∣ s.sum :=
  Multiset.dvd_sum h

private lemma filter_odd_empty_of_all_even {s : Multiset ℕ} (h : ∀ x ∈ s, 2 ∣ x) :
    (s.filter Odd).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx hodd
  rcases h x hx with ⟨k, rfl⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma realizable_h3_unpack_dispatch {d : ℕ} {A B C : Multiset ℕ}
    (hA_b : Branch d A) (hB_b : Branch d B) (hC_b : Branch d C)
    (hA4 : 4 ≤ A.card) (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card)
    (hsum_card : A.card + B.card + C.card = d + 2)
    (hmin_A : B.card ≤ A.card ∨ C.card ≤ A.card)
    (hrA2 : (A.filter (2 ≤ ·)).card = 2) (h2nA : 2 ∉ A)
    (h1B : 1 ∈ B) (h1nC : 1 ∉ C) (hB1 : B.count 1 = 1)
    (hodd3 : 3 ≤ (B.filter Odd).card + (C.filter Odd).card)
    (hB3 : ∃ x ∈ B, 3 ≤ x) (hC3 : ∃ y ∈ C, 3 ≤ y)
    (h1 : ∀ (d p q s w v : ℕ) (Bp0 Cp0 : Multiset ℕ),
      3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
      3 ≤ w → 3 ≤ v → 7 ≤ w + v → 3 ≤ (Bp0 + Cp0).gcd →
      2 ≤ Bp0.card → 3 ≤ Cp0.card →
      (Bp0.card + 2) + (Cp0.card + 1) = p + q →
      1 + w + Bp0.sum = d → v + Cp0.sum = d →
      (v ::ₘ Cp0).gcd = 1 →
      (∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w) → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ w ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
        x * y * z = 1 ∧ Transitive x y z)
    (h2 : ∀ (d p q s v : ℕ) (Bp0 Cp0 : Multiset ℕ),
      3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d → 4 ≤ v →
      ((∀ x ∈ Bp0, x = 3) ∨ (∀ x ∈ Bp0, x = 2)) →
      2 ≤ Bp0.card → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) → 3 ≤ Cp0.card →
      1 + 3 + Bp0.sum = d → v + Cp0.sum = d →
      Bp0.card + Cp0.card = p + q - 3 →
      (v ::ₘ Cp0).gcd = 1 → (Bp0 + Cp0).gcd = 1 →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ 3 ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
        x * y * z = 1 ∧ Transitive x y z)
    (h3 : ∀ (d p q s w v : ℕ) (Bp0 Cp0 : Multiset ℕ),
      3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
      3 ≤ w → 3 ≤ v → 7 ≤ w + v →
      (∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w) → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) →
      2 ≤ Bp0.card → 3 ≤ Cp0.card →
      1 + w + Bp0.sum = d → v + Cp0.sum = d →
      Bp0.card + Cp0.card = p + q - 3 →
      (v ::ₘ Cp0).gcd = 1 → (Bp0 + Cp0).gcd = 1 →
      (4 ≤ w ∨ (w = 3 ∧ 2 ∈ Bp0 ∧ 3 ∈ Bp0)) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ w ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
        x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases a_split_r2 hA_b hrA2 with ⟨p, q, hp2, hpq, hA_eq⟩
  set s := A.count 1
  have hp_mem : p ∈ A := by rw [hA_eq]; simp
  have hp3 : 3 ≤ p := by
    have : p ≠ 2 := fun h => h2nA (h ▸ hp_mem)
    omega
  have hA_card : A.card = s + 2 := by
    have := congrArg Multiset.card hA_eq
    simp only [Multiset.card_cons, Multiset.card_replicate] at this
    omega
  have hs2 : 2 ≤ s := by omega
  have hd_eq : p + q + s = d := by
    have := congrArg Multiset.sum hA_eq
    rw [hA_b.2.1] at this
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  have hBC_card : B.card + C.card = p + q := by omega
  have hmin_s : B.card ≤ s + 2 ∨ C.card ≤ s + 2 := by rwa [hA_card] at hmin_A
  have hB_ne : B ≠ 0 := Multiset.card_pos.mp (by omega)
  have hC_ne : C ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_max_exists hB_ne with ⟨w, hw_mem, hw_max⟩
  rcases multiset_max_exists hC_ne with ⟨v, hv_mem, hv_max⟩
  have hw3 : 3 ≤ w := by rcases hB3 with ⟨x, hx, hx3⟩; exact le_trans hx3 (hw_max x hx)
  have hv3 : 3 ≤ v := by rcases hC3 with ⟨y, hy, hy3⟩; exact le_trans hy3 (hv_max y hy)
  by_cases hwv : w = 3 ∧ v = 3
  · rcases hwv with ⟨rfl, rfl⟩
    rw [hA_eq]
    exact realizable_h3_w3v3 hp3 hpq hs2 hd_eq hB_b hC_b hB4 hC4 hBC_card hmin_s hB1 h1nC
      hw_max hv_max hw_mem hv_mem
  · have hwv7 : 7 ≤ w + v := by omega
    have hw_in_er1 : w ∈ B.erase 1 := (Multiset.mem_erase_of_ne (by omega)).mpr hw_mem
    set Bp0 := (B.erase 1).erase w
    set Cp0 := C.erase v
    have hB_eq : B = 1 ::ₘ w ::ₘ Bp0 := by
      rw [Multiset.cons_erase hw_in_er1, Multiset.cons_erase h1B]
    have hC_eq : C = v ::ₘ Cp0 := (Multiset.cons_erase hv_mem).symm
    have hBp0_card_eq : Bp0.card + 2 = B.card := by
      have := congrArg Multiset.card hB_eq; simp only [Multiset.card_cons] at this; omega
    have hCp0_card_eq : Cp0.card + 1 = C.card := by
      have := congrArg Multiset.card hC_eq; simp only [Multiset.card_cons] at this; omega
    have hBp0_card2 : 2 ≤ Bp0.card := by omega
    have hCp0_card3 : 3 ≤ Cp0.card := by omega
    have hB_sum : 1 + w + Bp0.sum = d := by
      have := congrArg Multiset.sum hB_eq; rw [hB_b.2.1] at this
      simp only [Multiset.sum_cons] at this; omega
    have hC_sum : v + Cp0.sum = d := by
      have := congrArg Multiset.sum hC_eq; rw [hC_b.2.1] at this
      simp only [Multiset.sum_cons] at this; omega
    have hBC_sub : Bp0.card + Cp0.card = p + q - 3 := by omega
    have hCgcd : (v ::ₘ Cp0).gcd = 1 := hC_eq ▸ hC_b.2.2.2
    have hBp0_bd : ∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w := fun x hx => by
      have hx_er1 : x ∈ B.erase 1 := Multiset.mem_of_mem_erase hx
      have hx_B : x ∈ B := Multiset.mem_of_mem_erase hx_er1
      have hx_ne1 : x ≠ 1 := by
        intro h1; subst h1
        have hcnt := Multiset.count_pos.mpr hx_er1
        rw [Multiset.count_erase_self, hB1] at hcnt; omega
      have hx_pos := hB_b.1 x hx_B
      exact ⟨by omega, hw_max x hx_B⟩
    have hCp0_bd : ∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v := fun y hy => by
      have hy_C : y ∈ C := Multiset.mem_of_mem_erase hy
      have hy_ne1 : y ≠ 1 := fun h => h1nC (h ▸ hy_C)
      have hy_pos := hC_b.1 y hy_C
      exact ⟨by omega, hv_max y hy_C⟩
    set m := (Bp0 + Cp0).gcd
    have hm_pos : 0 < m := multiset_gcd_pos (by
      intro h0; have := congrArg Multiset.card h0
      simp only [Multiset.card_add, Multiset.card_zero] at this; omega)
      (fun z hz => by
        rcases Multiset.mem_add.mp hz with hb | hc
        · have := (hBp0_bd z hb).1; omega
        · have := (hCp0_bd z hc).1; omega)
    have hm_not2 : ¬ (2 ∣ m) := by
      intro h2m
      have h2B : ∀ x ∈ Bp0, 2 ∣ x := fun x hx =>
        dvd_trans h2m (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
      have h2C : ∀ y ∈ Cp0, 2 ∣ y := fun y hy =>
        dvd_trans h2m (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
      have h2Bs : 2 ∣ Bp0.sum := even_sum_of_all_even h2B
      have h2Cs : 2 ∣ Cp0.sum := even_sum_of_all_even h2C
      have hnot_both_odd : ¬ (Odd w ∧ Odd v) := by
        rintro ⟨⟨kw, rfl⟩, ⟨kv, rfl⟩⟩
        rcases h2Bs with ⟨kb, hkb⟩; rcases h2Cs with ⟨kc, hkc⟩
        omega
      have hBp_odd0 : (Bp0.filter Odd).card = 0 := filter_odd_empty_of_all_even h2B
      have hCp_odd0 : (Cp0.filter Odd).card = 0 := filter_odd_empty_of_all_even h2C
      have hB_odd_eq : (B.filter Odd).card = 1 + (if Odd w then 1 else 0) := by
        rw [hB_eq, Multiset.filter_cons_of_pos _ (by decide : Odd 1), Multiset.card_cons]
        by_cases hwo : Odd w
        · rw [if_pos hwo, Multiset.filter_cons_of_pos _ hwo, Multiset.card_cons, hBp_odd0]
        · rw [if_neg hwo, Multiset.filter_cons_of_neg _ hwo, hBp_odd0]
      have hC_odd_eq : (C.filter Odd).card = (if Odd v then 1 else 0) := by
        rw [hC_eq]
        by_cases hvo : Odd v
        · rw [if_pos hvo, Multiset.filter_cons_of_pos _ hvo, Multiset.card_cons, hCp_odd0]
        · rw [if_neg hvo, Multiset.filter_cons_of_neg _ hvo, hCp_odd0]
      rw [hB_odd_eq, hC_odd_eq] at hodd3
      split_ifs at hodd3 with hwo hvo
      · exact hnot_both_odd ⟨hwo, hvo⟩
      · omega
      · omega
      · omega
    rw [hA_eq, hB_eq, hC_eq]
    by_cases hm3 : 3 ≤ m
    · exact h1 d p q s w v Bp0 Cp0 hp3 hpq hs2 hd_eq hw3 hv3 hwv7 hm3
        hBp0_card2 hCp0_card3 (by omega) hB_sum hC_sum hCgcd hBp0_bd hCp0_bd
    · have hm1 : m = 1 := by
        have hm_ne2 : m ≠ 2 := fun h => hm_not2 (h ▸ dvd_rfl)
        omega
      by_cases hw4 : 4 ≤ w
      · exact h3 d p q s w v Bp0 Cp0 hp3 hpq hs2 hd_eq hw3 hv3 hwv7
          hBp0_bd hCp0_bd hBp0_card2 hCp0_card3 hB_sum hC_sum hBC_sub hCgcd hm1 (Or.inl hw4)
      · have hw_eq3 : w = 3 := by omega
        subst hw_eq3
        have hv4 : 4 ≤ v := by omega
        by_cases hall3 : ∀ x ∈ Bp0, x = 3
        · exact h2 d p q s v Bp0 Cp0 hp3 hpq hs2 hd_eq hv4 (Or.inl hall3)
            hBp0_card2 hCp0_bd hCp0_card3 hB_sum hC_sum hBC_sub hCgcd hm1
        · by_cases hall2 : ∀ x ∈ Bp0, x = 2
          · exact h2 d p q s v Bp0 Cp0 hp3 hpq hs2 hd_eq hv4 (Or.inr hall2)
              hBp0_card2 hCp0_bd hCp0_card3 hB_sum hC_sum hBC_sub hCgcd hm1
          · push Not at hall3 hall2
            rcases hall3 with ⟨x2, hx2_mem, hx2_ne3⟩
            rcases hall2 with ⟨x3, hx3_mem, hx3_ne2⟩
            have h2in : 2 ∈ Bp0 := by
              have hbd := hBp0_bd x2 hx2_mem
              have : x2 = 2 := by omega
              exact this ▸ hx2_mem
            have h3in : 3 ∈ Bp0 := by
              have hbd := hBp0_bd x3 hx3_mem
              have : x3 = 3 := by omega
              exact this ▸ hx3_mem
            exact h3 d p q s 3 v Bp0 Cp0 hp3 hpq hs2 hd_eq le_rfl hv3 hwv7
              hBp0_bd hCp0_bd hBp0_card2 hCp0_card3 hB_sum hC_sum hBC_sub hCgcd hm1
              (Or.inr ⟨rfl, h2in, h3in⟩)

/-- Case 2 (`3 ≤ (Bp0 + Cp0).gcd`, `7 ≤ w + v`): high common-divisor subcase of single-leaf `H3`. -/
def H1 : Prop :=
  ∀ (d p q s w v : ℕ) (Bp0 Cp0 : Multiset ℕ),
    3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    3 ≤ w → 3 ≤ v → 7 ≤ w + v → 3 ≤ (Bp0 + Cp0).gcd →
    2 ≤ Bp0.card → 3 ≤ Cp0.card →
    (Bp0.card + 2) + (Cp0.card + 1) = p + q →
    1 + w + Bp0.sum = d → v + Cp0.sum = d →
    (v ::ₘ Cp0).gcd = 1 →
    (∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w) → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Case 1A (`(Bp0 + Cp0).gcd = 1`, `w = 3`, `4 ≤ v`, `Bp0` constant `3` or `2`). -/
def H2 : Prop :=
  ∀ (d p q s v : ℕ) (Bp0 Cp0 : Multiset ℕ),
    3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d → 4 ≤ v →
    ((∀ x ∈ Bp0, x = 3) ∨ (∀ x ∈ Bp0, x = 2)) →
    2 ≤ Bp0.card → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) → 3 ≤ Cp0.card →
    1 + 3 + Bp0.sum = d → v + Cp0.sum = d →
    Bp0.card + Cp0.card = p + q - 3 →
    (v ::ₘ Cp0).gcd = 1 → (Bp0 + Cp0).gcd = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ 3 ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Case 1B (`(Bp0 + Cp0).gcd = 1`, `7 ≤ w + v`, `4 ≤ w ∨ (w = 3 ∧ 2 ∈ Bp0 ∧ 3 ∈ Bp0)`). -/
def H3 : Prop :=
  ∀ (d p q s w v : ℕ) (Bp0 Cp0 : Multiset ℕ),
    3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    3 ≤ w → 3 ≤ v → 7 ≤ w + v →
    (∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w) → (∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v) →
    2 ≤ Bp0.card → 3 ≤ Cp0.card →
    1 + w + Bp0.sum = d → v + Cp0.sum = d →
    Bp0.card + Cp0.card = p + q - 3 →
    (v ::ₘ Cp0).gcd = 1 → (Bp0 + Cp0).gcd = 1 →
    (4 ≤ w ∨ (w = 3 ∧ 2 ∈ Bp0 ∧ 3 ∈ Bp0)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp0 ∧ fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 d _hd10 a b c ha hb hc ha4 hab hbc hsum _hc6 hra4 _hrb2 _hrc2
    _hror _h2nb _h2nc _h2ones ha3 hb3 hc3 hex _hal _hbl _hcl _hlcm
  have hb4 : 4 ≤ b.card := le_trans ha4 hab
  have hc4 : 4 ≤ c.card := le_trans hb4 hbc
  rcases hex with ⟨A, B, C, htrip, hrA2, h2nA, h1B, h1nC, hB1, hodd3, _hnoaw⟩
  rcases multiset_triple_eq htrip with
    ⟨rfl, _⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · omega
  · have hres := realizable_h3_unpack_dispatch hb ha hc hb4 ha4 hc4 (by omega)
      (Or.inl hab) hrA2 h2nA h1B h1nC hB1 hodd3 ha3 hc3 h1 h2 h3
    exact realizable_rot_abc (realizable_rot_abc (realizable_swap_bc hres))
  · have hres := realizable_h3_unpack_dispatch hb hc ha hb4 hc4 ha4 (by omega)
      (Or.inr hab) hrA2 h2nA h1B h1nC hB1 hodd3 hc3 ha3 h1 h2 h3
    exact realizable_rot_abc (realizable_rot_abc hres)
  · have hres := realizable_h3_unpack_dispatch hc ha hb hc4 ha4 hb4 (by omega)
      (Or.inl (le_trans hab hbc)) hrA2 h2nA h1B h1nC hB1 hodd3 ha3 hb3 h1 h2 h3
    exact realizable_rot_abc hres
  · have hres := realizable_h3_unpack_dispatch hc hb ha hc4 hb4 ha4 (by omega)
      (Or.inr (le_trans hab hbc)) hrA2 h2nA h1B h1nC hB1 hodd3 hb3 ha3 h1 h2 h3
    exact realizable_rot_abc (realizable_swap_bc hres)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
