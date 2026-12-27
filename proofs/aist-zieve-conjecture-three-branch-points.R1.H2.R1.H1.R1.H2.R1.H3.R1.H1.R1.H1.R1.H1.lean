import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Proof of H3.R1.H1.R1.H1.R1.H1 (genus-0 r=2 triple-1, w = 2 or v = 2)
-- Credit: @pokemonlover1234
--
-- Proves all genus-0 r = 2 triple-1 covers (3 <= p <= q, 5 <= q, 3 <= s) where at
-- least one non-r2 partition is supported on {1, 2} (w = 2, v >= 3 after symmetry).
-- Uses HasC2Leaves multi-leaf lifting over hasC2_caseA_exact and hasC2_of_CPQ_wt:
-- - v = 3 (C = {3^a, 2^b, 1^c}): closed-form 3*x_3 + 2*x_1 token decomposition.
-- - v >= 4: parity-preserving shrink of Y_ge2 by k (kRem = 0 unconditionally) + 4-rule
-- Case A / Case B split via prefix_wt_greedy and kCp in {k, k - 1}.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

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

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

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

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma forall₂_le_refl (L : List ℕ) : List.Forall₂ (· ≤ ·) L L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons le_rfl ih

private lemma forall₂_le_map_sub_one (L : List ℕ) :
    List.Forall₂ (· ≤ ·) (L.map (fun x => x - 1)) L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons x _ ih => exact List.Forall₂.cons (Nat.sub_le x 1) ih

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma forall₂_le_trans {A B C : List ℕ}
    (h1 : List.Forall₂ (· ≤ ·) A B) (h2 : List.Forall₂ (· ≤ ·) B C) :
    List.Forall₂ (· ≤ ·) A C := by
  induction h1 generalizing C with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2p => exact List.Forall₂.cons (le_trans hab hbc) (ih h2p)

private lemma forall₂_take {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.take n) (m.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => exact List.Forall₂.cons hr (ih n)

private lemma forall₂_drop {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.drop n) (m.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr hp ih =>
    cases n with
    | zero => exact List.Forall₂.cons hr hp
    | succ n => exact ih n

private lemma forall₂_eraseIdx {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : ℕ) : List.Forall₂ R (l.eraseIdx i) (m.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons hr hp ih =>
    cases i with
    | zero => exact hp
    | succ i => exact List.Forall₂.cons hr (ih i)

private lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : ℕ} (hi1 : i < l.length) (hi2 : i < m.length) :
    R l[i] m[i] := by
  induction h generalizing i with
  | nil => simp at hi1
  | cons hr _ ih =>
    cases i with
    | zero => exact hr
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private lemma list_perm_cons_eraseIdx {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l[i] :: l.eraseIdx i).Perm l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap a (t[i]'(Nat.lt_of_succ_lt_succ hi)) _).trans
        (List.Perm.cons a (ih (Nat.lt_of_succ_lt_succ hi)))

/-- Helper: `((L.take ep).map f).sum + ((L.drop ep).map f).sum = (L.map f).sum`. -/
private lemma list_map_sum_take_drop (L : List ℕ) (f : ℕ → ℕ) (ep : ℕ) :
    ((L.take ep).map f).sum + ((L.drop ep).map f).sum = (L.map f).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- Decompose a multiset supported on `{1, 2, 3}` into replicates. -/
private lemma multiset_eq_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 1) 1 + Multiset.replicate (m.count 2) 2 +
      Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases h2 : x = 2
    · subst h2; simp
    · by_cases h3 : x = 3
      · subst h3; simp
      · simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hpos x hmem; have := hle3 x hmem; omega

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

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

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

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

private lemma perm_apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u ∧ p u ≠ u := by
  have hne : p u ≠ u := fun hf => by have := (oL_eq_one_iff p u).mpr hf; omega
  have hcy : (p.cycleOf u).IsCycle := Equiv.Perm.isCycle_cycleOf p hne
  have hord : orderOf (p.cycleOf u) = 2 := by
    rw [Equiv.Perm.IsCycle.orderOf hcy, ← oL_eq_card_cycleOf hne]; exact h2
  have hpow : (p.cycleOf u) ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpp : (p ^ 2) u = u := by
    have := congrArg (fun q : Perm (Fin d) => q u) hpow
    simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
  exact ⟨by simpa [sq] using hpp, hne⟩

private lemma sameCycle_eq_or_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
    (h2 : oL p u = 2) (hsc : p.SameCycle u v) : v = u ∨ v = p u := by
  rcases perm_apply_apply_of_oL_two h2 with ⟨hpp, _⟩
  rcases hsc with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, (p ^ n) u = u ∨ (p ^ n) u = p u := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hpp])
  have hinv : p⁻¹ u = p u := by rw [inv_eq_iff_eq]; exact hpp.symm
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    have hneg : ∀ m : ℕ, (p⁻¹ ^ m) u = u ∨ (p⁻¹ ^ m) u = p u := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h, hinv])
        · exact Or.inl (by rw [h, perm_inv_apply])
    simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

/-- A genus-0 `r = 2` map with all black vertices of degree `2` (`c = 2^(d/2)`),
    tracking disjoint white-vertex orbit representatives partitioned into cycle (`bC`),
    `p`-face (`bP`), and `q`-face (`bQ`) buckets. -/
private def HasC2List (d p q s : ℕ) (bC bP bQ : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate (d / 2) 2 ∧
    2 * (d / 2) = d ∧
    oL x fp = p ∧ oL x fq = q ∧ ¬ x.SameCycle fp fq ∧
    uC.map (oL y) = bC ∧ uP.map (oL y) = bP ∧ uQ.map (oL y) = bQ ∧
    (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uP, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
    (∀ u ∈ uQ, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)

private lemma HasC2List.swap_pq {d p q s : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC bP bQ) : HasC2List d q p s bC bQ bP := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  refine ⟨x, y, z, fq, fp, uC, uQ, uP, hxyz, htr, ?_, ?_, hfz, hd2, hfq, hfp,
    fun h => hne h.symm, hmC, hmQ, hmP, ?_, fun u hu => ⟨(hiC u hu).2, (hiC u hu).1⟩, hiQ, hiP⟩
  · rw [hfx, Multiset.cons_swap]
  · rw [hfy]
    have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left bC List.perm_append_comm
    exact Multiset.coe_eq_coe.mpr hperm
  · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left uC List.perm_append_comm
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2List.perm {d p q s : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
    (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
    (h : HasC2List d p q s bC bP bQ) : HasC2List d p q s bC' bP' bQ' := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  have liftPerm : ∀ {b b' : List ℕ}, b.Perm b' →
      ∀ {u : List (Fin d)}, u.map (oL y) = b → ∃ u' : List (Fin d), u.Perm u' ∧ u'.map (oL y) = b' := by
    intro b b' hp
    induction hp with
    | nil =>
      intro u hm
      have hu : u = [] := List.map_eq_nil_iff.mp hm
      subst hu; exact ⟨[], List.Perm.refl _, rfl⟩
    | cons _ _ ih =>
      intro u hm
      rcases u with _ | ⟨a, us⟩
      · simp at hm
      simp only [List.map_cons, List.cons.injEq] at hm
      rcases ih hm.2 with ⟨us', hus', hms'⟩
      exact ⟨a :: us', hus'.cons a, by simp [hm.1, hms']⟩
    | swap _ _ _ =>
      intro u hm
      rcases u with _ | ⟨a, _ | ⟨b, us⟩⟩
      · simp at hm
      · simp at hm
      simp only [List.map_cons, List.cons.injEq] at hm
      exact ⟨b :: a :: us, List.Perm.swap b a us, by simp [hm.1, hm.2.1, hm.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro u hm
      rcases ih1 hm with ⟨u1, hu1, hm1⟩
      rcases ih2 hm1 with ⟨u2, hu2, hm2⟩
      exact ⟨u2, hu1.trans hu2, hm2⟩
  rcases liftPerm hC hmC with ⟨uC', huC, hmC'⟩
  rcases liftPerm hP hmP with ⟨uP', huP, hmP'⟩
  rcases liftPerm hQ hmQ with ⟨uQ', huQ, hmQ'⟩
  have hperm_u : (uC ++ uP ++ uQ).Perm (uC' ++ uP' ++ uQ') := (huC.append huP).append huQ
  have hperm_b : (bC ++ bP ++ bQ).Perm (bC' ++ bP' ++ bQ') := (hC.append hP).append hQ
  refine ⟨x, y, z, fp, fq, uC', uP', uQ', hxyz, htr, hfx, ?_, hfz, hd2,
    hfp, hfq, hne, hmC', hmP', hmQ', ?_,
    fun u hu => hiC u (huC.mem_iff.mpr hu),
    fun u hu => hiP u (huP.mem_iff.mpr hu),
    fun u hu => hiQ u (huQ.mem_iff.mpr hu)⟩
  · rw [hfy]; exact Multiset.coe_eq_coe.mpr hperm_b
  · exact (hperm_u.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2List.base_one : HasC2List 2 1 1 0 [2] [] [] := by
  have hct : (swap (0 : Fin 2) 1).cycleType = {2} := by
    have hcy : (swap (0 : Fin 2) 1).IsCycle := Equiv.Perm.isCycle_swap (by decide)
    rw [hcy.cycleType]; decide
  refine ⟨1, swap (0 : Fin 2) 1, swap (0 : Fin 2) 1, 1, 0, [0], [], [],
    by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, rfl, rfl,
    by simp, ?_, by simp, by simp⟩
  · rw [transitive_iff_yz (by decide)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · simp [fullCycleType]
  · simp [fullCycleType, hct]
  · simp [fullCycleType, hct]
  · exact (oL_eq_one_iff (1 : Perm (Fin 2)) 1).mpr rfl
  · exact (oL_eq_one_iff (1 : Perm (Fin 2)) 0).mpr rfl
  · rintro ⟨k, hk⟩; simp at hk
  · have ho : oL (swap (0 : Fin 2) 1) 0 = 2 := by
      have hcy : (swap (0 : Fin 2) 1).IsCycle := Equiv.Perm.isCycle_swap (by decide)
      rw [oL_eq_card_cycleOf (by decide), hcy.cycleOf_eq (by decide)]; decide
    simp [ho]
  · intro u hu; simp at hu; subst hu
    exact ⟨⟨0, SameCycle.refl _ 0, by simp [SameCycle.refl]⟩,
           ⟨1, ⟨1, by decide⟩, by simp [SameCycle.refl]⟩⟩

private lemma HasC2List.subdiv_cycle_core {d r : ℕ} (hr : 1 ≤ r) (hd : d = 2 * r)
    (h : HasC2List d r r 0 (List.replicate r 2) [] []) :
    HasC2List (d + 2) (r + 1) (r + 1) 0 (List.replicate (r + 1) 2) [] [] := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, _, _⟩
  have huP_nil : uP = [] := List.map_eq_nil_iff.mp hmP
  have huQ_nil : uQ = [] := List.map_eq_nil_iff.mp hmQ
  subst huP_nil; subst huQ_nil
  have huC_ne : uC ≠ [] := by intro h0; rw [h0] at hmC; simp at hmC; omega
  rcases List.exists_cons_of_ne_nil huC_ne with ⟨u0, uC_rest, huC_eq⟩
  have hu0_in : u0 ∈ uC := by rw [huC_eq]; simp
  have hy_u0_2 : oL y u0 = 2 := by
    have hmem : oL y u0 ∈ List.replicate r 2 := by
      rw [← hmC]; exact List.mem_map.mpr ⟨u0, hu0_in, rfl⟩
    exact (List.mem_replicate.mp hmem).2
  rcases (hiC u0 hu0_in).1 with ⟨a1, hya1, hxa1_fp⟩
  rcases (hiC u0 hu0_in).2 with ⟨a2, hya2, hxa2_fq⟩
  have hy_a1_2 : oL y a1 = 2 := by rw [← oL_of_sameCycle hya1]; exact hy_u0_2
  have ha12_sc : y.SameCycle a1 a2 := hya1.symm.trans hya2
  have ha12_ne : a1 ≠ a2 := by
    intro heq; subst heq; exact hne (hxa1_fp.symm.trans hxa2_fq)
  rcases perm_apply_apply_of_oL_two hy_a1_2 with ⟨hyya1, _⟩
  have ha2_eq : a2 = y a1 := by
    rcases sameCycle_eq_or_apply_of_oL_two hy_a1_2 ha12_sc with h0 | h0
    · exact absurd h0.symm ha12_ne
    · exact h0
  let u : Fin d := a1
  have hxu_fq : x.SameCycle u fq := by
    have : y a2 = u := by rw [ha2_eq, hyya1]
    rw [← this]; exact hxa2_fq
  have hzu_2 : oL z u = 2 := by
    have hm := oL_mem_fullCycleType z u
    rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
  rcases perm_apply_apply_of_oL_two hzu_2 with ⟨hzzu, huv_ne⟩
  let v : Fin d := z u
  have hxv_fp : x.SameCycle v fp := by
    have hxyv : x (y u) = v := by
      calc x (y u) = x (y (z v)) := by rw [hzzu]
        _ = (x * y * z) v := by simp [Perm.mul_apply]
        _ = v := by rw [hxyz]; rfl
    have h1 : x.SameCycle (y u) v := ⟨1, by simpa using hxyv⟩
    exact h1.symm.trans hxa1_fp
  -- Build the subdivided map on Fin (d + 2)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have h10 : (1 : Fin (d + 2)) ≠ 0 := h01.symm
  have h1_eq : (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ := by ext; simp
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hs2_ne0 : ∀ i : Fin d, s2 i ≠ 0 := fun i => Fin.succ_ne_zero _
  have hs2_ne1 : ∀ i : Fin d, s2 i ≠ 1 := fun i h => by
    rw [h1_eq] at h; exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
  have hs2_inj : Function.Injective s2 := fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)
  let t : Perm (Fin (d + 2)) := swap (0 : Fin (d + 2)) (s2 u)
  let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
  let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
  let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
  let x' : Perm (Fin (d + 2)) := swap (s2 v) 1 * swap (s2 u) 0 * x0
  let y' : Perm (Fin (d + 2)) := y0 * swap (0 : Fin (d + 2)) 1
  let z' : Perm (Fin (d + 2)) := t * z0 * t * swap (1 : Fin (d + 2)) (s2 u)
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by rw [h1_eq]; simp only [x0, ext0_succ, ext0_zero]
  have hx0_s : ∀ i : Fin d, x0 (s2 i) = s2 (x i) := fun i => by simp only [x0, s2, ext0_succ]
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by rw [h1_eq]; simp only [y0, ext0_succ, ext0_zero]
  have hy0_s : ∀ i : Fin d, y0 (s2 i) = s2 (y i) := fun i => by simp only [y0, s2, ext0_succ]
  have hz0_0 : z0 0 = 0 := ext0_zero _
  have hz0_1 : z0 1 = 1 := by rw [h1_eq]; simp only [z0, ext0_succ, ext0_zero]
  have hz0_s : ∀ i : Fin d, z0 (s2 i) = s2 (z i) := fun i => by simp only [z0, s2, ext0_succ]
  have huv_s : s2 v ≠ s2 u := fun h => huv_ne (hs2_inj h)
  have hyz_inv : ∀ i : Fin d, x (y (z i)) = i := fun i => by
    have := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simpa [Perm.mul_apply] using this
  have hmul : x' * y' * z' = 1 := by
    refine Equiv.ext fun w => ?_
    refine Fin.cases ?_ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
    · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', t]
      rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,
        swap_apply_left, hz0_s, swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,
        swap_apply_of_ne_of_ne (hs2_ne0 v) (hs2_ne1 v), hy0_s, hx0_s, hyz_inv,
        swap_apply_left, swap_apply_of_ne_of_ne (hs2_ne0 v).symm h01]
    · rw [← h1_eq]
      simp only [Perm.mul_apply, Perm.one_apply, x', y', z', t]
      rw [swap_apply_left, swap_apply_right, hz0_0, swap_apply_left,
        swap_apply_of_ne_of_ne (hs2_ne0 u) (hs2_ne1 u), hy0_s, hx0_s,
        show x (y u) = v from by rw [← hzzu]; exact hyz_inv v,
        swap_apply_of_ne_of_ne huv_s (hs2_ne0 v), swap_apply_left]
    · change (x' * y' * z') (s2 i) = s2 i
      by_cases hiu : i = u
      · subst hiu
        simp only [Perm.mul_apply, x', y', z', t]
        rw [swap_apply_right, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
          hz0_1, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
          swap_apply_right, hy0_0, hx0_0, swap_apply_right,
          swap_apply_of_ne_of_ne huv_s.symm (hs2_ne1 u)]
      · by_cases hiv : i = v
        · subst hiv
          simp only [Perm.mul_apply, x', y', z', t]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
            swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s, hz0_s, hzzu,
            swap_apply_right, swap_apply_left, hy0_1, hx0_1,
            swap_apply_of_ne_of_ne (hs2_ne1 u).symm h10, swap_apply_right]
        · have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
          have hzi_ne_v : z i ≠ v := fun h => hiu (z.injective h)
          simp only [Perm.mul_apply, x', y', z', t]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
            hz0_s,
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (hs2_ne1 (z i)),
            hy0_s, hx0_s, hyz_inv,
            swap_apply_of_ne_of_ne (fun h => hiu (hs2_inj h)) (hs2_ne0 i),
            swap_apply_of_ne_of_ne (fun h => hiv (hs2_inj h)) (hs2_ne1 i)]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy01 : y' 0 = 1 := by simp only [y', Perm.mul_apply, swap_apply_left, hy0_1]
    have hz1u : z' 1 = s2 u := by
      simp only [z', t, Perm.mul_apply, swap_apply_left, swap_apply_right, hz0_0]
    have hz0v : z' 0 = s2 v := by
      simp only [z', t, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm, swap_apply_left, hz0_s,
        swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s]
    have hstep : ∀ i : Fin d,
        (∃ g ∈ G, g (s2 i) = s2 (y i)) ∧ (∃ g ∈ G, g (s2 i) = s2 (z i)) := by
      intro i
      refine ⟨⟨y', hy', by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (hs2_ne0 i) (hs2_ne1 i), hy0_s]⟩, ?_⟩
      by_cases hiu : i = u
      · refine ⟨z' * y'⁻¹ * z', G.mul_mem (G.mul_mem hz' (G.inv_mem hy')) hz', ?_⟩
        have hzu' : z' (s2 u) = 1 := by
          simp only [z', t, Perm.mul_apply]
          rw [swap_apply_right, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1,
            swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
        have hy10 : y'⁻¹ 1 = 0 := by rw [inv_eq_iff_eq]; exact hy01.symm
        rw [hiu]
        simp only [Perm.mul_apply, hzu', hy10, hz0v]
        rfl
      · by_cases hiv : i = v
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          have hzv' : z' (s2 v) = 0 := by
            simp only [z', t, Perm.mul_apply]
            rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
              swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s, hz0_s, hzzu, swap_apply_right]
          rw [hiv]
          simp only [Perm.mul_apply, hzv', hy01, hz1u]
          exact congrArg s2 hzzu.symm
        · have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
          refine ⟨z', hz', ?_⟩
          simp only [z', t, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
            hz0_s,
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ i : Fin d, ∃ g ∈ G, g (s2 i) = s2 (g0 i) := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs => intro i; rcases hs with rfl | rfl; exact (hstep i).1; exact (hstep i).2
      | one => intro i; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro i; rcases ih2 i with ⟨g2, hg2, h2⟩; rcases ih1 (f2 i) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro i; rcases ih (f⁻¹ i) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (s2 (f⁻¹ i)) = s2 i := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ w : Fin (d + 2), ∃ g ∈ G, g 0 = w := by
      intro w
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
      · rw [← h1_eq]; exact ⟨y', hy', hy01⟩
      · rcases htr_yz u i with ⟨g0, hg0, hgi⟩
        rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
        exact ⟨g * z' * y', G.mul_mem (G.mul_mem hg hz') hy',
          by simp only [Perm.mul_apply, hy01, hz1u, hgg, hgi]; rfl⟩
    intro a b
    rcases hreach0 a with ⟨ga, hga, ha⟩
    rcases hreach0 b with ⟨gb, hgb, hb⟩
    exact ⟨gb * ga⁻¹, G.mul_mem hgb (G.inv_mem hga), by simp [← ha, hb]⟩
  -- Compute fullCycleType of x', y', z'
  have hx0_sc : ∀ i j : Fin d, x0.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := fun i j => by
    simp only [x0, s2, ext0_sameCycle_succ]
  have hx0_n0 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 0 := fun i => ext0_not_sameCycle_zero (ext0 x) i.succ
  have hx0_n1 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 1 := fun i h => by
    rw [h1_eq] at h
    exact ext0_not_sameCycle_zero x i ((ext0_sameCycle_succ (ext0 x) i.succ 0).mp h)
  have hx0_n01 : ¬ x0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 x) 0 h.symm
  have hx0_oL : ∀ i : Fin d, oL x0 (s2 i) = oL x i := fun i => by simp only [x0, s2, ext0_oL_succ]
  have hx0_oL0 : oL x0 0 = 1 := ext0_oL_zero _
  have hx0_oL1 : oL x0 1 = 1 := by rw [h1_eq]; simp only [x0, ext0_oL_succ, ext0_oL_zero]
  have hnuv : ¬ x0.SameCycle (s2 u) (s2 v) := fun hc =>
    hne (hxv_fp.symm.trans (((hx0_sc u v).mp hc).symm.trans hxu_fq))
  have hn0v : ¬ x0.SameCycle 0 (s2 v) := fun hc => hx0_n0 v hc.symm
  let x1 : Perm (Fin (d + 2)) := swap (s2 u) 0 * x0
  have hx1_n1 : ¬ x1.SameCycle (s2 v) 1 := by
    intro hsc
    have h := (sameCycle_swap_mul_other x0 hnuv hn0v (y := 1)).mp hsc
    exact hx0_n1 v h
  have hfx1 : fullCycleType x1 + {r} = (r ::ₘ r ::ₘ {1}) + {r + 1} := by
    have h := fullCycleType_swap_mul x0 (hx0_n0 u)
    have hct0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by
      simp only [x0, ext0_fullCycleType]
    rw [hct0, hfx, hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq] at h
    have hpair : ({r, 1} : Multiset ℕ) = {r} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType x1 + {r} + {1} = ((r ::ₘ r ::ₘ {1}) + {r + 1}) + {1} := by
      simpa [x1, Multiset.replicate_zero, ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    exact add_right_cancel h2
  have hfx' : fullCycleType x' = (r + 1) ::ₘ (r + 1) ::ₘ Multiset.replicate 0 1 := by
    have hfx1_eq : fullCycleType x1 = (r + 1) ::ₘ r ::ₘ {1} := by
      have h1 : fullCycleType x1 + {r} = ((r + 1) ::ₘ r ::ₘ {1}) + {r} := by
        rw [hfx1]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have h := fullCycleType_swap_mul x1 hx1_n1
    have hoLv : oL x1 (s2 v) = r := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by
      rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    rw [hoLv, hoL1, hfx1_eq] at h
    have hpair : ({r, 1} : Multiset ℕ) = {r} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType (swap (s2 v) 1 * x1) + ({r} + {1}) =
        ((r + 1) ::ₘ (r + 1) ::ₘ Multiset.replicate 0 1) + ({r} + {1}) := by
      rw [h]; simp only [Multiset.replicate_zero, ← Multiset.singleton_add, add_zero]; abel
    have h3 := add_right_cancel h2
    have hx'_eq0 : x' = swap (s2 v) 1 * x1 := mul_assoc _ _ _
    rw [hx'_eq0]
    exact h3
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hy0_oL1 : oL y0 1 = 1 := by rw [h1_eq]; simp only [y0, ext0_oL_succ, ext0_oL_zero]
  have hfy' : fullCycleType y' = ((List.replicate (r + 1) 2 ++ [] ++ [] : List ℕ) : Multiset ℕ) := by
    have h := fullCycleType_mul_swap y0 hny01
    have hct0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by simp only [y0, ext0_fullCycleType]
    rw [hct0, hfy, ext0_oL_zero, hy0_oL1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ ((List.replicate r 2 : List ℕ) : Multiset ℕ)) + ({1} + {1}) := by
      simpa [y', List.append_nil, ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    have h3 := add_right_cancel h2
    simpa [List.replicate_succ, List.append_nil] using h3
  have hfz' : fullCycleType z' = Multiset.replicate ((d + 2) / 2) 2 := by
    let z1 : Perm (Fin (d + 2)) := t * z0 * t
    have hct_z1 : fullCycleType z1 = fullCycleType z0 := by
      have : z1 = t * z0 * t⁻¹ := by simp [z1, t]
      rw [this, fullCycleType_conj]
    have hz1_1 : z1 1 = 1 := by
      simp only [z1, t, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1,
        swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
    have hz1_su : z1 (s2 u) = s2 u := by
      simp only [z1, t, Perm.mul_apply, swap_apply_right, hz0_0, swap_apply_left]
    have hnz1 : ¬ z1.SameCycle 1 (s2 u) := by
      rintro ⟨k, hk⟩
      have hfix : (z1 ^ k) 1 = 1 := by
        have : ∀ n : ℕ, (z1 ^ n) 1 = 1 := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hz1_1]
        have hinv1 : z1⁻¹ 1 = 1 := by rw [inv_eq_iff_eq]; exact hz1_1.symm
        have hneg : ∀ n : ℕ, (z1⁻¹ ^ n) 1 = 1 := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hinv1]
        cases k with
        | ofNat n => simpa using this n
        | negSucc n => simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
      exact hs2_ne1 u (hfix ▸ hk).symm
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hct_z1, show fullCycleType z0 = fullCycleType z + {1} + {1} from by simp only [z0, ext0_fullCycleType],
      hfz, (oL_eq_one_iff z1 1).mpr hz1_1, (oL_eq_one_iff z1 (s2 u)).mpr hz1_su] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType z' + ({1} + {1}) =
        (2 ::ₘ Multiset.replicate (d / 2) 2) + ({1} + {1}) := by
      simpa [z', ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    have h3 := add_right_cancel h2
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h3
  -- Orbit lengths and incidence on the new map
  have hy'_sc_s : ∀ i j : Fin d, y'.SameCycle (s2 i) (s2 j) ↔ y.SameCycle i j := by
    intro i j
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [sameCycle_mul_swap_other y0 hni0 hni1]
    simp only [y0, s2, ext0_sameCycle_succ]
  have hy'_n0_s : ∀ i : Fin d, ¬ y'.SameCycle 0 (s2 i) := by
    intro i hsc
    rcases (sameCycle_mul_swap y0 hny01 (s2 i)).mp hsc with h0 | h1
    · exact ext0_not_sameCycle_zero (ext0 y) i.succ h0.symm
    · rw [h1_eq] at h1
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h1).symm
  have hy'_oL_0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left y0 hny01, ext0_oL_zero, hy0_oL1]
  have hy'_oL_s : ∀ i : Fin d, oL y' (s2 i) = oL y i := by
    intro i
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [oL_mul_swap_other y0 hni0 hni1]; simp only [y0, s2, ext0_oL_succ]
  have hx1_ni1 : ∀ i : Fin d, ¬ x1.SameCycle 1 (s2 i) := by
    intro i hc
    exact hx0_n1 i ((sameCycle_swap_mul_other x0 (hx0_n1 u) hx0_n01 (y := s2 i)).mp hc).symm
  have hx'_eq : x' = swap (s2 v) 1 * x1 := mul_assoc _ _ _
  have hx'_sc_s : ∀ i j : Fin d, x'.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := by
    intro i j
    have h1 : x1.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]
    have h2 : x'.SameCycle (s2 i) (s2 j) ↔ x1.SameCycle (s2 i) (s2 j) := by
      rw [hx'_eq]
      by_cases hsc : x1.SameCycle (s2 v) (s2 i)
      · rw [show (swap (s2 v) 1 * x1).SameCycle (s2 i) (s2 j) ↔
            (swap (s2 v) 1 * x1).SameCycle (s2 v) (s2 j) from
          ⟨fun h => ((sameCycle_swap_mul x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).trans h,
           fun h => ((sameCycle_swap_mul x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).symm.trans h⟩,
          sameCycle_swap_mul x1 hx1_n1 (s2 j)]
        constructor
        · rintro (hj | hj)
          · exact hsc.symm.trans hj
          · exact absurd hj (hx1_ni1 j)
        · intro hij; exact Or.inl (hsc.trans hij)
      · exact sameCycle_swap_mul_other x1 hsc (hx1_ni1 i) (y := s2 j)
    exact h2.trans h1
  have hx'_fp : oL x' (s2 fp) = r + 1 := by
    have hsc : x'.SameCycle (s2 v) (s2 fp) := (hx'_sc_s v fp).mpr hxv_fp
    rw [← oL_of_sameCycle hsc, hx'_eq, oL_swap_mul_left x1 hx1_n1]
    have hoLv : oL x1 (s2 v) = r := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by
      rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    omega
  have hx'_fq : oL x' (s2 fq) = r + 1 := by
    have hsc1 : x1.SameCycle (s2 u) (s2 fq) := by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq
    have hne_vq : ¬ x1.SameCycle (s2 v) (s2 fq) := by
      intro hc
      have : x.SameCycle v fq := by
        simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using hc
      exact hne (hxv_fp.symm.trans this)
    rw [hx'_eq, oL_swap_mul_other x1 hne_vq (hx1_ni1 fq), ← oL_of_sameCycle hsc1,
      oL_swap_mul_left x0 (hx0_n0 u), hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq]
  have hx'_1_fp : x'.SameCycle 1 (s2 fp) := by
    have h1 : x'.SameCycle (s2 v) 1 := (sameCycle_swap_mul x1 hx1_n1 1).mpr (Or.inr (SameCycle.refl _ 1))
    exact h1.symm.trans ((hx'_sc_s v fp).mpr hxv_fp)
  have hx'_0_fq : x'.SameCycle 0 (s2 fq) := by
    have h0u : x1.SameCycle (s2 u) 0 := (sameCycle_swap_mul x0 (hx0_n0 u) 0).mpr (Or.inr (SameCycle.refl _ 0))
    have h0q : x1.SameCycle 0 (s2 fq) := h0u.symm.trans (by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq)
    have hne_v0 : ¬ x1.SameCycle (s2 v) 0 := fun hc => by
      have : x1.SameCycle (s2 v) (s2 u) := hc.trans h0u.symm
      have : x.SameCycle v u := by simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using this
      exact hne (hxv_fp.symm.trans (this.trans hxu_fq))
    have hne_10 : ¬ x1.SameCycle 1 0 := fun hc =>
      hx1_ni1 u (hc.trans h0u.symm)
    exact (sameCycle_swap_mul_other x1 hne_v0 hne_10 (y := s2 fq)).mpr h0q
  refine ⟨x', y', z', s2 fp, s2 fq, 0 :: uC.map s2, [], [],
    hmul, htr', hfx', hfy', hfz', by omega, hx'_fp, hx'_fq,
    fun hc => hne ((hx'_sc_s fp fq).mp hc), ?_, rfl, rfl, ?_, ?_, by simp, by simp⟩
  · simp only [List.map_cons, List.map_map, hy'_oL_0, List.replicate_succ]
    congr 1
    simpa [Function.comp_def, hy'_oL_s] using hmC
  · simp only [List.append_nil, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun i _ => hy'_n0_s i, ?_⟩
    rw [List.pairwise_map]
    simp only [List.append_nil] at hpw
    exact hpw.imp (fun {a b} hab hsc => hab ((hy'_sc_s a b).mp hsc))
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · refine ⟨⟨0, SameCycle.refl _ 0, by simpa [y', hy0_1] using hx'_1_fp⟩,
              ⟨1, ⟨1, by simp only [zpow_one, y', Perm.mul_apply, swap_apply_left, hy0_1]⟩,
               by simpa [y', hy0_0] using hx'_0_fq⟩⟩
    · rcases List.mem_map.mp hw' with ⟨i, hi, rfl⟩
      rcases (hiC i hi).1 with ⟨a, hya, hxa⟩
      rcases (hiC i hi).2 with ⟨b, hyb, hxb⟩
      have hy'_s : ∀ k : Fin d, y' (s2 k) = s2 (y k) := fun k => by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (hs2_ne0 k) (hs2_ne1 k), hy0_s]
      exact ⟨⟨s2 a, (hy'_sc_s i a).mpr hya, by rw [hy'_s]; exact (hx'_sc_s (y a) fp).mpr hxa⟩,
             ⟨s2 b, (hy'_sc_s i b).mpr hyb, by rw [hy'_s]; exact (hx'_sc_s (y b) fq).mpr hxb⟩⟩

private lemma HasC2List.subdiv_cycle {r : ℕ} (hr : 1 ≤ r)
    (h : HasC2List (2 * r) r r 0 (List.replicate r 2) [] []) :
    HasC2List (2 * (r + 1)) (r + 1) (r + 1) 0 (List.replicate (r + 1) 2) [] [] :=
  HasC2List.subdiv_cycle_core hr rfl h

private lemma hasC2_cycle (r : ℕ) (hr : 1 ≤ r) :
    HasC2List (2 * r) r r 0 (List.replicate r 2) [] [] := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact HasC2List.base_one
    | succ r' => exact HasC2List.subdiv_cycle (by omega) (ih (by omega))

/-- Core loop lift: applies `lift_opA 0 ∘ lift_opW a` at an edge `a` touching `fp`,
    increasing `oL y a` by `+2`, `p` by `+1`, `s` by `+1`, and adding a `2`-cycle to `z`. -/
private lemma lift_loop_at_core {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 2} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 1 ∧ oL x2 fq.succ.succ = q ∧
      ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 2 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x2.SameCycle (y2 e.succ.succ) fq.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_a0,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ := by
    have h1 : x1.SameCycle (y a).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_fq : oL x1 fq.succ = q := by
    have hnq : ¬ (ext0 x).SameCycle (y a).succ fq.succ := fun hc =>
      hne (hxa.symm.trans ((ext0_sameCycle_succ x (y a) fq).mp hc))
    rw [oL_mul_swap_other (ext0 x) hnq (fun hc => ext0_not_sameCycle_zero x fq hc.symm),
      ext0_oL_succ, hfq]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Step 2: lift_opA at 0 : Fin (d + 1)
  rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2,
    hy2_nsc, hy2_sc, _, _⟩
  let t2 : Perm (Fin (d + 2)) := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let x2 := t2 * ext0 x1 * t2
  let y2 := t2 * ext0 y1
  let z2 := ext0 z1 * t2
  have ht2_s : ∀ i : Fin d, t2 i.succ.succ = i.succ.succ := fun i =>
    swap_apply_of_ne_of_ne (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
  have hx2_conj : ∀ u v : Fin (d + 2), x2.SameCycle (t2 u) (t2 v) ↔ (ext0 x1).SameCycle u v := by
    intro u v
    have : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [conj_zpow] at hk
      have := congrArg (fun w => t2⁻¹ w) hk
      simpa [Perm.mul_apply] using this
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [conj_zpow]; simp [Perm.mul_apply, hk]
  have hx2_sc_s : ∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j := by
    intro i j
    rw [← ht2_s i, ← ht2_s j, hx2_conj, ext0_sameCycle_succ, hx1_sc]
  have hx2_oL_s : ∀ i : Fin d, oL x2 i.succ.succ = oL x1 i.succ := by
    intro i
    have hcard : (orbSet x2 i.succ.succ).card = (orbSet (ext0 x1) i.succ.succ).card := by
      refine Finset.card_bij (fun w _ => t2 w) (fun w hw => ?_) (fun _ _ _ _ h => t2.injective h)
        (fun w hw => ⟨t2 w, ?_, by simp [t2]⟩)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i] at hw; exact (hx2_conj _ _).mp (by simpa [t2] using hw)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i]; exact (hx2_conj _ _).mpr hw
    change (orbSet x2 i.succ.succ).card = oL x1 i.succ
    rw [hcard]
    exact ext0_oL_succ x1 i.succ
  have hfx2' : fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hfx2, hfx1', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hfy2' : fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 2} := by
    have h2 := hfy2; rw [hy1_0] at h2
    have h3 : (fullCycleType y2 + {oL y a}) + {oL y a + 1} =
        (fullCycleType y + {oL y a + 2}) + {oL y a + 1} := by
      calc (fullCycleType y2 + {oL y a}) + {oL y a + 1}
          = (fullCycleType y2 + {oL y a + 1}) + {oL y a} := by abel
        _ = (fullCycleType y1 + {oL y a + 2}) + {oL y a} := by rw [h2]
        _ = (fullCycleType y1 + {oL y a}) + {oL y a + 2} := by abel
        _ = (fullCycleType y + {oL y a + 1}) + {oL y a + 2} := by rw [hfy1]
        _ = (fullCycleType y + {oL y a + 2}) + {oL y a + 1} := by abel
    exact add_right_cancel h3
  have hfz2' : fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 := by
    have h2 := hfz2; rw [hz1_0, hfz1, hfz] at h2
    have h3 : fullCycleType z2 + {1} = (2 ::ₘ Multiset.replicate (d / 2) 2) + {1} := by
      rw [h2]; simp only [← Multiset.singleton_add]; abel
    have h4 := add_right_cancel h3
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h4
  refine ⟨x2, y2, z2, hxyz2, htr2, hfx2', hfy2', hfz2',
    by rw [hx2_oL_s, hx1_fp], by rw [hx2_oL_s, hx1_fq],
    fun hc => hne ((hx2_sc_s fp fq).mp hc), ?_, ?_, ?_, ?_⟩
  · intro e
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]
      have h1 : oL y1 e.succ = oL y e + 1 := (hy1_same e hsc).1
      have hsc1 : y1.SameCycle 0 e.succ := hy1_a0.symm.trans (hy1_same e hsc).2
      have h2 : oL y2 e.succ.succ = oL y1 e.succ + 1 := (hy2_sc e.succ hsc1).1
      omega
    · simp only [hsc, ↓reduceIte]
      have h1 : oL y1 e.succ = oL y e := (hy1_other e hsc).1
      have hnsc1 : ¬ y1.SameCycle 0 e.succ := fun hc => (hy1_other e hsc).2 (hy1_a0.trans hc)
      have h2 : oL y2 e.succ.succ = oL y1 e.succ := (hy2_nsc e.succ hnsc1).1
      omega
  · intro e1 e2
    simp only [y2, t2, sameCycle_swap_zero_mul_iff, y1, sameCycle_mul_swap_zero_iff]
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy2e : y2 e.succ.succ = 0 := by
        simp only [y2, t2, y1, Perm.mul_apply, swap_apply_left, ext0_zero, ext0_succ]
      rw [hy2e, ← show t2 (0 : Fin (d + 1)).succ = 0 from swap_apply_left _ _, ← ht2_s fp,
        hx2_conj, ext0_sameCycle_succ]
      exact hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by
        simp [y2, ext0_succ, hy1e, ht2_s]
      rw [hy2e]; exact (hx2_sc_s (y e) fp).mpr hxe
  · intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by
      simp [y2, ext0_succ, hy1e, ht2_s]
    rw [hy2e]; exact (hx2_sc_s (y e) fq).mpr hxe

/-- Core pendant lift: applies `lift_opB 0 ∘ lift_opW a` at an edge `a` touching `fp`,
    increasing `oL y a` by `+1`, `p` by `+2`, adding a new white leaf `0` touching `fp`,
    and adding a `2`-cycle to `z`. -/
private lemma lift_pendant_at_core {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 2 ∧ oL x2 fq.succ.succ = q ∧
      ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
      oL y2 0 = 1 ∧ x2.SameCycle (y2 0) fp.succ.succ ∧
      (∀ e : Fin d, ¬ y2.SameCycle 0 e.succ.succ) ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x2.SameCycle (y2 e.succ.succ) fq.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hz1_0, _,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ := by
    have h1 : x1.SameCycle (y a).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_fq : oL x1 fq.succ = q := by
    have hnq : ¬ (ext0 x).SameCycle (y a).succ fq.succ := fun hc =>
      hne (hxa.symm.trans ((ext0_sameCycle_succ x (y a) fq).mp hc))
    rw [oL_mul_swap_other (ext0 x) hnq (fun hc => ext0_not_sameCycle_zero x fq hc.symm),
      ext0_oL_succ, hfq]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy1_0_val : y1 0 = (y a).succ := by simp [y1, ext0_succ]
  have hx1_y10 : x1.SameCycle (y1 0) fp.succ := by rw [hy1_0_val]; exact (hx1_sc (y a) fp).mpr hxa
  -- Step 2: lift_opB at 0 : Fin (d + 1)
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, _, _, _, _, hy2_pres⟩
  let x2 := ext0 x1 * swap (y1 0).succ (0 : Fin (d + 2))
  let y2 := ext0 y1
  let z2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2)) * ext0 z1
  have hx2_sc : ∀ i j : Fin (d + 1), x2.SameCycle i.succ j.succ ↔ x1.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x1 (y1 0) i j
  have hx2_0_fp : x2.SameCycle 0 fp.succ.succ := by
    have h1 : x2.SameCycle (y1 0).succ 0 :=
      (sameCycle_mul_swap (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx2_sc (y1 0) fp.succ).mpr hx1_y10)
  have hx2_fp : oL x2 fp.succ.succ = p + 2 := by
    have hsc : x2.SameCycle (y1 0).succ fp.succ.succ := (hx2_sc (y1 0) fp.succ).mpr hx1_y10
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hx1_y10, hx1_fp]
  have hx2_fq : oL x2 fq.succ.succ = q := by
    have hnq : ¬ (ext0 x1).SameCycle (y1 0).succ fq.succ.succ := fun hc =>
      hne ((hx1_sc fp fq).mp (hx1_y10.symm.trans ((ext0_sameCycle_succ x1 (y1 0) fq.succ).mp hc)))
    rw [oL_mul_swap_other (ext0 x1) hnq (fun hc => ext0_not_sameCycle_zero x1 fq.succ hc.symm),
      ext0_oL_succ, hx1_fq]
  have hfx2' : fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [oL_of_sameCycle hx1_y10, hx1_fp, hfx1'] at h1
    have h2 : fullCycleType x2 + {p + 1} = ((p + 2) ::ₘ q ::ₘ Multiset.replicate s 1) + {p + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} := by
    rw [hfy2, add_right_comm, hfy1]
  have hfz2' : fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 := by
    have h1 := hfz2; rw [hz1_0, hfz1, hfz] at h1
    have h2 : fullCycleType z2 + {1} = (2 ::ₘ Multiset.replicate (d / 2) 2) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    have h3 := add_right_cancel h2
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h3
  refine ⟨x2, y2, z2, hxyz2, htr2, hfx2', hfy2', hfz2', hx2_fp, hx2_fq,
    fun hc => hne ((hx1_sc fp fq).mp ((hx2_sc fp.succ fq.succ).mp hc)),
    hy2_0, by simpa [y2, ext0_zero] using hx2_0_fp,
    fun e hc => ext0_not_sameCycle_zero y1 e.succ hc.symm, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [(hy2_pres e.succ).1]
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]; exact (hy1_same e hsc).1
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  · intro e1 e2
    rw [(hy2_pres e1.succ).2 e2.succ]; exact sameCycle_mul_swap_zero_iff y a e1 e2
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy2e : y2 e.succ.succ = (0 : Fin (d + 1)).succ := by
        simp only [y2, y1, Perm.mul_apply, ext0_succ, swap_apply_left, ext0_zero]
      rw [hy2e]; exact (hx2_sc 0 fp.succ).mpr hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
      rw [hy2e]; exact (hx2_sc (y e).succ fp.succ).mpr ((hx1_sc (y e) fp).mpr hxe)
  · intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
    rw [hy2e]; exact (hx2_sc (y e).succ fq.succ).mpr ((hx1_sc (y e) fq).mpr hxe)

private lemma HasC2List.add_loop_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2) (p + 1) q (s + 1) ((w + 2) :: bC) bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uC with _ | ⟨u0, uC'⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases hmC with ⟨hw0, hmC'⟩
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_loop_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ, ¬ y.SameCycle a e := by
    simp only [List.cons_append, List.pairwise_cons] at hpw
    intro e he hc; exact hpw.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((((w + 2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((((w + 2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, (u0 :: uC').map s2, uP.map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · rw [← List.map_append, ← List.map_append, List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiP i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_loop_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2) (p + 1) q (s + 1) bC ((w + 2) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uP with _ | ⟨u0, uP'⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hmP with ⟨hw0, hmP'⟩
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_loop_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
    have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) := by
      have h1 : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP')) := List.perm_middle
      exact h1.append_right uQ
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
  have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ, ¬ y.SameCycle a e := by
    rw [List.pairwise_cons] at hpw_rot
    intro e he hc; exact hpw_rot.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((bC ++ ((w + 2) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((bC ++ ((w + 2) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, uC.map s2, (u0 :: uP').map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · rw [← List.map_append, ← List.map_append, List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiP i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_pendant_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2) (p + 2) q s ((w + 1) :: bC) (1 :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uC with _ | ⟨u0, uC'⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases hmC with ⟨hw0, hmC'⟩
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_pendant_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ, ¬ y.SameCycle a e := by
    simp only [List.cons_append, List.pairwise_cons] at hpw
    intro e he hc; exact hpw.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((((w + 1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((((w + 1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, (u0 :: uC').map s2, 0 :: uP.map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
  · simp only [List.map_cons, hy2_0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · have hperm : (((u0 :: uC').map s2) ++ (0 :: uP.map s2) ++ uQ.map s2).Perm
        (0 :: (((u0 :: uC') ++ uP ++ uQ).map s2)) := by
      have h1 : (((u0 :: uC').map s2) ++ (0 :: uP.map s2)).Perm (0 :: (((u0 :: uC').map s2) ++ uP.map s2)) :=
        List.perm_middle
      simpa [List.map_append] using h1.append_right (uQ.map s2)
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨by intro w hw; rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hy2_n0 i, ?_⟩
    rw [List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩
      rcases hiP i hi with ⟨e1, hye1, hxe1⟩
      exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_pendant_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2) (p + 2) q s bC (1 :: (w + 1) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uP with _ | ⟨u0, uP'⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hmP with ⟨hw0, hmP'⟩
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_pendant_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
    have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) :=
      (List.perm_middle : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP'))).append_right uQ
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
  have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ, ¬ y.SameCycle a e := by
    rw [List.pairwise_cons] at hpw_rot
    intro e he hc; exact hpw_rot.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((bC ++ (1 :: (w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((bC ++ (1 :: (w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, uC.map s2, 0 :: (u0 :: uP').map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
  · simp only [List.map_cons, hy2_0, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · have hperm : (uC.map s2 ++ (0 :: (u0 :: uP').map s2) ++ uQ.map s2).Perm
        (0 :: ((uC ++ (u0 :: uP') ++ uQ).map s2)) := by
      have h1 : (uC.map s2 ++ (0 :: (u0 :: uP').map s2)).Perm (0 :: (uC.map s2 ++ (u0 :: uP').map s2)) :=
        List.perm_middle
      rw [List.map_append, List.map_append]
      exact h1.append_right (uQ.map s2)
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨by intro w hw; rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hy2_n0 i, ?_⟩
    rw [List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩
      rcases hiP i hi with ⟨e1, hye1, hxe1⟩
      exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_loops_C_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2 * m) (p + m) q (s + m) ((w + 2 * m) :: bC) bP bQ := by
  induction m generalizing d p s w with
  | zero => simpa using h
  | succ m ih =>
    have h2 := ih h.add_loop_C
    have hd : d + 2 + 2 * m = d + 2 * (m + 1) := by omega
    have hp : p + 1 + m = p + (m + 1) := by omega
    have hs : s + 1 + m = s + (m + 1) := by omega
    have hw : w + 2 + 2 * m = w + 2 * (m + 1) := by omega
    rw [hd, hp, hs, hw] at h2
    exact h2

private lemma HasC2List.add_loops_C_aux {bC0 bC : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bC0 bC) :
    ∀ {d p q s : ℕ} {pre bP bQ : List ℕ},
    HasC2List d p q s (bC0 ++ pre) bP bQ →
    ∃ lp, bC.sum = bC0.sum + 2 * lp ∧
      HasC2List (d + 2 * lp) (p + lp) q (s + lp) (bC ++ pre) bP bQ := by
  induction hrel with
  | nil =>
    intro d p q s pre bP bQ h
    exact ⟨0, by simp, by simpa using h⟩
  | @cons a b l1 l2 hhead _ ih =>
    intro d p q s pre bP bQ h
    rcases hhead with ⟨m, rfl⟩
    have h1 : HasC2List (d + 2 * m) (p + m) q (s + m) ((a + 2 * m) :: (l1 ++ pre)) bP bQ :=
      h.add_loops_C_head m
    have h2 : HasC2List (d + 2 * m) (p + m) q (s + m) (l1 ++ ((a + 2 * m) :: pre)) bP bQ :=
      h1.perm List.perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
    rcases ih h2 with ⟨lp', hsum', h3⟩
    have h4 : HasC2List (d + 2 * m + 2 * lp') (p + m + lp') q (s + m + lp')
        (((a + 2 * m) :: l2) ++ pre) bP bQ :=
      h3.perm List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
    refine ⟨m + lp', by simp only [List.sum_cons]; omega, ?_⟩
    have hd : d + 2 * m + 2 * lp' = d + 2 * (m + lp') := by omega
    have hp : p + m + lp' = p + (m + lp') := by omega
    have hs : s + m + lp' = s + (m + lp') := by omega
    rw [hd, hp, hs] at h4
    exact h4

private lemma HasC2List.add_loops_C {d p q s : ℕ} {bC0 bC bP bQ : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bC0 bC)
    (h : HasC2List d p q s bC0 bP bQ) :
    HasC2List (d + 2 * ((bC.sum - bC0.sum) / 2)) (p + (bC.sum - bC0.sum) / 2) q
      (s + (bC.sum - bC0.sum) / 2) bC bP bQ := by
  rcases HasC2List.add_loops_C_aux hrel (pre := []) (by simpa using h) with ⟨lp, hsum, h1⟩
  have hlp : (bC.sum - bC0.sum) / 2 = lp := by omega
  rw [hlp]; simpa using h1

private lemma HasC2List.add_loops_P_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2 * m) (p + m) q (s + m) bC ((w + 2 * m) :: bP) bQ := by
  induction m generalizing d p s w with
  | zero => simpa using h
  | succ m ih =>
    have h2 := ih h.add_loop_P
    have hd : d + 2 + 2 * m = d + 2 * (m + 1) := by omega
    have hp : p + 1 + m = p + (m + 1) := by omega
    have hs : s + 1 + m = s + (m + 1) := by omega
    have hw : w + 2 + 2 * m = w + 2 * (m + 1) := by omega
    rw [hd, hp, hs, hw] at h2
    exact h2

private lemma HasC2List.add_loops_P_aux {bP0 bP : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bP0 bP) :
    ∀ {d p q s : ℕ} {pre bC bQ : List ℕ},
    HasC2List d p q s bC (bP0 ++ pre) bQ →
    ∃ lp, bP.sum = bP0.sum + 2 * lp ∧
      HasC2List (d + 2 * lp) (p + lp) q (s + lp) bC (bP ++ pre) bQ := by
  induction hrel with
  | nil =>
    intro d p q s pre bC bQ h
    exact ⟨0, by simp, by simpa using h⟩
  | @cons a b l1 l2 hhead _ ih =>
    intro d p q s pre bC bQ h
    rcases hhead with ⟨m, rfl⟩
    have h1 : HasC2List (d + 2 * m) (p + m) q (s + m) bC ((a + 2 * m) :: (l1 ++ pre)) bQ :=
      h.add_loops_P_head m
    have h2 : HasC2List (d + 2 * m) (p + m) q (s + m) bC (l1 ++ ((a + 2 * m) :: pre)) bQ :=
      h1.perm (List.Perm.refl _) List.perm_middle.symm (List.Perm.refl _)
    rcases ih h2 with ⟨lp', hsum', h3⟩
    have h4 : HasC2List (d + 2 * m + 2 * lp') (p + m + lp') q (s + m + lp')
        bC (((a + 2 * m) :: l2) ++ pre) bQ :=
      h3.perm (List.Perm.refl _) List.perm_middle (List.Perm.refl _)
    refine ⟨m + lp', by simp only [List.sum_cons]; omega, ?_⟩
    have hd : d + 2 * m + 2 * lp' = d + 2 * (m + lp') := by omega
    have hp : p + m + lp' = p + (m + lp') := by omega
    have hs : s + m + lp' = s + (m + lp') := by omega
    rw [hd, hp, hs] at h4
    exact h4

private lemma HasC2List.add_loops_P {d p q s : ℕ} {bC bP0 bP bQ : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bP0 bP)
    (h : HasC2List d p q s bC bP0 bQ) :
    HasC2List (d + 2 * ((bP.sum - bP0.sum) / 2)) (p + (bP.sum - bP0.sum) / 2) q
      (s + (bP.sum - bP0.sum) / 2) bC bP bQ := by
  rcases HasC2List.add_loops_P_aux hrel (pre := []) (by simpa using h) with ⟨lp, hsum, h1⟩
  have hlp : (bP.sum - bP0.sum) / 2 = lp := by omega
  rw [hlp]; simpa using h1

private lemma forall₂_le_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1) :
    L0.sum ≤ L1.sum := by
  induction h with
  | nil => exact le_refl 0
  | cons hab _ ih => simp only [List.sum_cons]; omega

private lemma forall₂_le_eq_of_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1)
    (hsum : L1.sum ≤ L0.sum) : L0 = L1 := by
  induction h with
  | nil => rfl
  | cons hab htail ih =>
    have hts := forall₂_le_sum_le htail
    simp only [List.sum_cons] at hsum
    congr 1
    · omega
    · exact ih (by omega)

private lemma forall₂_le_dec_one {L0 L1 : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) L0 L1) (hlt : L0.sum < L1.sum) :
    ∃ (L1' rest : List ℕ) (w : ℕ),
      List.Forall₂ (· ≤ ·) L0 L1' ∧ L1'.sum + 1 = L1.sum ∧
      L1'.Perm (w :: rest) ∧ L1.Perm ((w + 1) :: rest) := by
  induction hle with
  | nil => simp at hlt
  | @cons a b t0 t1 hab htail ih =>
    by_cases hlt_ab : a < b
    · refine ⟨(b - 1) :: t1, t1, b - 1, List.Forall₂.cons (by omega) htail,
        by simp only [List.sum_cons]; omega, List.Perm.refl _, ?_⟩
      rw [show b - 1 + 1 = b by omega]
    · simp only [List.sum_cons] at hlt
      rcases ih (by omega) with ⟨t1', rest', w, hle', hsum', hp1, hp2⟩
      refine ⟨b :: t1', b :: rest', w, List.Forall₂.cons hab hle',
        by simp only [List.sum_cons]; omega,
        (hp1.cons b).trans (List.Perm.swap w b rest'),
        (hp2.cons b).trans (List.Perm.swap (w + 1) b rest')⟩

private lemma list_two_mul_len_le_sum {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) :
    2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs := ih (fun y hy => h2 y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma list_exists_eq_one_of_sum_lt {L : List ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (hlt : L.sum < 2 * L.length) : 1 ∈ L := by
  by_contra h1
  have h2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    have hge := hpos x hx
    have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
    omega
  have := list_two_mul_len_le_sum h2
  omega

private lemma list_exists_ge_two_of_len_lt_sum {L : List ℕ}
    (hlt : L.length < L.sum) : ∃ y ∈ L, 2 ≤ y := by
  by_contra hno
  have hle1 : ∀ x ∈ L, x ≤ 1 := fun x hx => by
    by_contra hx2
    exact hno ⟨x, hx, by omega⟩
  have hle : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 1) → M.sum ≤ M.length := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hM
      have hx := hM x (by simp)
      have hxs := ih (fun y hy => hM y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons]; omega
  have := hle L hle1
  omega

private lemma HasC2List.grow_tree_P {d p q s : ℕ} {bC0 bC1 bP0 bQ : List ℕ}
    (h : HasC2List d p q s bC0 [] bQ)
    (hle : List.Forall₂ (· ≤ ·) bC0 bC1)
    (hPpos : ∀ x ∈ bP0, 1 ≤ x)
    (hdeg : (bC1.sum - bC0.sum) + (bP0.sum - bP0.length) = bP0.length)
    (hCgt : bP0 ≠ [] → bC0.sum < bC1.sum) :
    HasC2List (d + 2 * bP0.length) (p + 2 * bP0.length) q s bC1 bP0 bQ := by
  suffices key : ∀ n : ℕ, ∀ {bC1 bP0 : List ℕ},
      bP0.length = n →
      List.Forall₂ (· ≤ ·) bC0 bC1 →
      (∀ x ∈ bP0, 1 ≤ x) →
      (bC1.sum - bC0.sum) + (bP0.sum - bP0.length) = bP0.length →
      (bP0 ≠ [] → bC0.sum < bC1.sum) →
      HasC2List (d + 2 * n) (p + 2 * n) q s bC1 bP0 bQ by
    exact key bP0.length rfl hle hPpos hdeg hCgt
  intro n
  induction n with
  | zero =>
    intro bC1 bP0 hlen hle' _ hdeg' _
    have hP0 : bP0 = [] := List.eq_nil_of_length_eq_zero hlen
    subst hP0
    have hsum_le : bC1.sum ≤ bC0.sum := by simp at hdeg'; omega
    have hCeq : bC0 = bC1 := forall₂_le_eq_of_sum_le hle' hsum_le
    subst hCeq; simpa using h
  | succ k ih =>
    intro bC1 bP0 hlen hle' hPpos' hdeg' hCgt'
    have hne : bP0 ≠ [] := fun h0 => by simp [h0] at hlen
    have hClt : bC0.sum < bC1.sum := hCgt' hne
    have hPsum_ge : bP0.length ≤ bP0.sum := list_sum_ge_len_of_pos hPpos'
    have hPsum_lt : bP0.sum < 2 * bP0.length := by omega
    have h1_mem : 1 ∈ bP0 := list_exists_eq_one_of_sum_lt hPpos' hPsum_lt
    rcases List.perm_cons_erase h1_mem with hp1
    set bP_rem := bP0.erase 1
    have hp1_len : bP_rem.length = k := by
      have := hp1.length_eq; simp only [List.length_cons] at this; omega
    have hp1_sum : bP0.sum = 1 + bP_rem.sum := by
      have := hp1.sum_eq; simp only [List.sum_cons] at this; exact this
    have hrem_pos : ∀ x ∈ bP_rem, 1 ≤ x := fun x hx =>
      hPpos' x (hp1.mem_iff.mpr (List.mem_cons_of_mem 1 hx))
    by_cases hall1 : bP0.sum = bP0.length
    · rcases forall₂_le_dec_one hle' hClt with ⟨bC1', rest, w, hle1, hsum1, hpc1, hpc2⟩
      have hC0_le : bC0.sum ≤ bC1'.sum := forall₂_le_sum_le hle1
      have hih := ih (bC1 := bC1') (bP0 := bP_rem) hp1_len hle1 hrem_pos (by omega)
        (fun hne' => by
          have hk_pos : 0 < k := by
            cases hbr : bP_rem with
            | nil => exact absurd hbr hne'
            | cons _ _ => rw [hbr] at hp1_len; simp at hp1_len; omega
          omega)
      have hih_p := hih.perm hpc1 (List.Perm.refl _) (List.Perm.refl _)
      have hstep := hih_p.add_pendant_C
      have hstep_p := hstep.perm hpc2.symm hp1.symm (List.Perm.refl _)
      have hd : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
      have hp : p + 2 * k + 2 = p + 2 * (k + 1) := by omega
      rw [hd, hp] at hstep_p
      exact hstep_p
    · have hrem_gt : bP_rem.length < bP_rem.sum := by omega
      rcases list_exists_ge_two_of_len_lt_sum hrem_gt with ⟨y, hy_mem, hy2⟩
      have hpy : bP_rem.Perm (y :: bP_rem.erase y) := List.perm_cons_erase hy_mem
      set bP_rest := bP_rem.erase y
      set bP' := (y - 1) :: bP_rest
      have hP'_len : bP'.length = k := by
        have := hpy.length_eq; simp only [bP', List.length_cons] at this ⊢; omega
      have hP'_pos : ∀ x ∈ bP', 1 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hrem_pos x (hpy.mem_iff.mpr (List.mem_cons_of_mem y hx'))
      have hP'_sum : bP'.sum + 1 = bP_rem.sum := by
        have := hpy.sum_eq; simp only [bP', List.sum_cons] at this ⊢; omega
      have hih := ih (bC1 := bC1) (bP0 := bP') hP'_len hle' hP'_pos (by omega) (fun _ => hClt)
      have hstep := hih.add_pendant_P
      have hy_eq : y - 1 + 1 = y := by omega
      rw [hy_eq] at hstep
      have hperm_P : (1 :: y :: bP_rest).Perm bP0 :=
        (hpy.symm.cons 1).trans hp1.symm
      have hstep_p := hstep.perm (List.Perm.refl _) hperm_P (List.Perm.refl _)
      have hd : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
      have hp : p + 2 * k + 2 = p + 2 * (k + 1) := by omega
      rw [hd, hp] at hstep_p
      exact hstep_p

private lemma list_filter_even_le_sub_len {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hpos x (by simp)
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hxs_sum := list_sum_ge_len_of_pos hxs_pos
    have hih := ih hxs_pos
    by_cases he : Even x
    · have hmod : x % 2 = 0 := Nat.even_iff.mp he
      simp only [List.filter_cons, he, decide_true, ↓reduceIte, List.length_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.sum_cons]; omega

private lemma list_sub_even_ge1 {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {m : ℕ}
    (hm : 2 * m + (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length) :
    ∃ L0 : List ℕ, (∀ x ∈ L0, 1 ≤ x) ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) L0 L ∧
      L.sum = L0.sum + 2 * m := by
  induction L generalizing m with
  | nil =>
    simp at hm
    exact ⟨[], by simp, List.Forall₂.nil, by simp [hm]⟩
  | cons x xs ih =>
    have hx := hpos x (by simp)
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hxs_sum := list_sum_ge_len_of_pos hxs_pos
    have hxs_fe := list_filter_even_le_sub_len hxs_pos
    let kmax := (x - 1) / 2
    let k := min m kmax
    have hk_eq : 2 * kmax + (if Even x then 1 else 0) = x - 1 := by
      by_cases he : Even x
      · have hmod : x % 2 = 0 := Nat.even_iff.mp he; simp [he, kmax]; omega
      · have hmod : x % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h); simp [he, kmax]; omega
    have hm' : 2 * (m - k) + (xs.filter (fun y => decide (Even y))).length ≤ xs.sum - xs.length := by
      by_cases hmk : m ≤ kmax
      · have : m - k = 0 := by simp [k]; omega
        rw [this]; simpa using hxs_fe
      · have hk_val : k = kmax := by simp [k]; omega
        rw [hk_val]
        by_cases he : Even x
        · simp only [List.filter_cons, he, decide_true, ↓reduceIte, List.length_cons, List.sum_cons] at hm
          simp only [he, ↓reduceIte] at hk_eq
          omega
        · simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.sum_cons] at hm
          simp only [he, ↓reduceIte] at hk_eq
          omega
    rcases ih hxs_pos hm' with ⟨xs0, hxs0_pos, hrel, hsum⟩
    refine ⟨(x - 2 * k) :: xs0, ?_, List.Forall₂.cons ⟨k, by omega⟩ hrel, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hxs0_pos y hy'
    · simp only [List.sum_cons]; omega

private lemma list_filter_odd_le_sub_two_len {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) :
    (L.filter (fun x => decide (Odd x))).length ≤ L.sum - 2 * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs_2 : ∀ y ∈ xs, 2 ≤ y := fun y hy => h2 y (by simp [hy])
    have hxs_sum := list_two_mul_len_le_sum hxs_2
    have hih := ih hxs_2
    by_cases ho : Odd x
    · have hmod : x % 2 = 1 := Nat.odd_iff.mp ho
      simp only [List.filter_cons, ho, decide_true, ↓reduceIte, List.length_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, ho, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.sum_cons]; omega

private lemma list_sub_even_ge2 {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {m : ℕ}
    (hm : 2 * m + (L.filter (fun x => decide (Odd x))).length ≤ L.sum - 2 * L.length) :
    ∃ L0 : List ℕ, (∀ x ∈ L0, 2 ≤ x) ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) L0 L ∧
      L.sum = L0.sum + 2 * m := by
  induction L generalizing m with
  | nil =>
    simp at hm
    exact ⟨[], by simp, List.Forall₂.nil, by simp [hm]⟩
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs_2 : ∀ y ∈ xs, 2 ≤ y := fun y hy => h2 y (by simp [hy])
    have hxs_sum := list_two_mul_len_le_sum hxs_2
    have hxs_fo := list_filter_odd_le_sub_two_len hxs_2
    let kmax := (x - 2) / 2
    let k := min m kmax
    have hk_eq : 2 * kmax + (if Odd x then 1 else 0) = x - 2 := by
      by_cases ho : Odd x
      · have hmod : x % 2 = 1 := Nat.odd_iff.mp ho; simp [ho, kmax]; omega
      · have hmod : x % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h); simp [ho, kmax]; omega
    have hm' : 2 * (m - k) + (xs.filter (fun y => decide (Odd y))).length ≤ xs.sum - 2 * xs.length := by
      by_cases hmk : m ≤ kmax
      · have : m - k = 0 := by simp [k]; omega
        rw [this]; simpa using hxs_fo
      · have hk_val : k = kmax := by simp [k]; omega
        rw [hk_val]
        by_cases ho : Odd x
        · simp only [List.filter_cons, ho, decide_true, ↓reduceIte, List.length_cons, List.sum_cons] at hm
          simp only [ho, ↓reduceIte] at hk_eq
          omega
        · simp only [List.filter_cons, ho, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.sum_cons] at hm
          simp only [ho, ↓reduceIte] at hk_eq
          omega
    rcases ih hxs_2 hm' with ⟨xs0, hxs0_2, hrel, hsum⟩
    refine ⟨(x - 2 * k) :: xs0, ?_, List.Forall₂.cons ⟨k, by omega⟩ hrel, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hxs0_2 y hy'
    · simp only [List.sum_cons]; omega

private lemma forall₂_replicate_le {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L, m ≤ x) :
    List.Forall₂ (· ≤ ·) (List.replicate L.length m) L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma forall₂_le_split {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B) :
    ∀ {d1 d2 : ℕ}, B.sum - A.sum = d1 + d2 →
    ∃ M : List ℕ, List.Forall₂ (· ≤ ·) A M ∧ List.Forall₂ (· ≤ ·) M B ∧
      M.sum - A.sum = d1 ∧ B.sum - M.sum = d2 := by
  induction hle with
  | nil =>
    intro d1 d2 hsum
    simp at hsum
    exact ⟨[], .nil, .nil, by simp; omega, by simp; omega⟩
  | @cons a b ta tb hab htail ih =>
    intro d1 d2 hsum
    have hts := forall₂_le_sum_le htail
    simp only [List.sum_cons] at hsum
    let t := min d1 (b - a)
    rcases ih (d1 := d1 - t) (d2 := d2 - ((b - a) - t)) (by omega) with
      ⟨tm, hAM, hMB, h1, h2⟩
    have hts1 := forall₂_le_sum_le hAM
    have hts2 := forall₂_le_sum_le hMB
    refine ⟨(a + t) :: tm, List.Forall₂.cons (by omega) hAM,
      List.Forall₂.cons (by omega) hMB,
      by simp only [List.sum_cons]; omega,
      by simp only [List.sum_cons]; omega⟩

private lemma forall₂_even_sum_le {A B : List ℕ}
    (h : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A B) : A.sum ≤ B.sum := by
  induction h with
  | nil => exact le_refl 0
  | cons hk _ ih => rcases hk with ⟨k, rfl⟩; simp only [List.sum_cons]; omega

private lemma forall₂_even_split {A B : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A B) :
    ∀ {m1 m2 : ℕ}, B.sum = A.sum + 2 * (m1 + m2) →
    ∃ M : List ℕ,
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A M ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) M B ∧
      M.sum = A.sum + 2 * m1 ∧ B.sum = M.sum + 2 * m2 := by
  induction hrel with
  | nil =>
    intro m1 m2 hsum
    simp at hsum
    exact ⟨[], .nil, .nil, by simp; omega, by simp; omega⟩
  | @cons a b ta tb hk htail ih =>
    intro m1 m2 hsum
    rcases hk with ⟨k, rfl⟩
    have hts := forall₂_even_sum_le htail
    simp only [List.sum_cons] at hsum
    let t := min m1 k
    rcases ih (m1 := m1 - t) (m2 := m2 - (k - t)) (by omega) with ⟨tm, hAM, hMB, h1, h2⟩
    refine ⟨(a + 2 * t) :: tm,
      List.Forall₂.cons ⟨t, rfl⟩ hAM,
      List.Forall₂.cons ⟨k - t, by omega⟩ hMB,
      by simp only [List.sum_cons]; omega,
      by simp only [List.sum_cons]; omega⟩

private lemma hasC2_of_CPQ {p q s lp lq dpP dpQ : ℕ} {C P Q : List ℕ}
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hP1 : ∀ x ∈ P, 1 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hs_eq : lp + lq = s)
    (hp_eq : p = C.length + 2 * P.length + lp)
    (hq_eq : q = C.length + 2 * Q.length + lq)
    (hdpP_nil : P = [] → dpP = 0) (hdpP_lt : P ≠ [] → dpP < P.length)
    (hdpQ_nil : Q = [] → dpQ = 0) (hdpQ_lt : Q ≠ [] → dpQ < Q.length)
    (hP_fe : (P.filter (fun x => decide (Even x))).length ≤ dpP)
    (hP_ub : dpP ≤ P.sum - P.length)
    (hP_ev : Even (P.sum - P.length - dpP))
    (hP_lp : (P.sum - P.length - dpP) / 2 ≤ lp)
    (hQ_fe : (Q.filter (fun x => decide (Even x))).length ≤ dpQ)
    (hQ_ub : dpQ ≤ Q.sum - Q.length)
    (hQ_ev : Even (Q.sum - Q.length - dpQ))
    (hQ_lq : (Q.sum - Q.length - dpQ) / 2 ≤ lq)
    (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤ (P.length - dpP) + (Q.length - dpQ))
    (hsum_eq : C.sum + P.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C P Q := by
  have hr_pos : 1 ≤ C.length := by
    cases C with
    | nil => exact absurd rfl hCne
    | cons _ _ => simp
  have hdpP_le : dpP ≤ P.length := by
    by_cases h0 : P = []
    · simp [h0, hdpP_nil h0]
    · have := hdpP_lt h0; omega
  have hdpQ_le : dpQ ≤ Q.length := by
    by_cases h0 : Q = []
    · simp [h0, hdpQ_nil h0]
    · have := hdpQ_lt h0; omega
  have hP_sum_ge : P.length ≤ P.sum := list_sum_ge_len_of_pos hP1
  have hQ_sum_ge : Q.length ≤ Q.sum := list_sum_ge_len_of_pos hQ1
  have hC_sum_ge : 2 * C.length ≤ C.sum := list_two_mul_len_le_sum hC2
  set lpP := (P.sum - P.length - dpP) / 2
  set lqQ := (Q.sum - Q.length - dpQ) / 2
  have hlpP_eq : 2 * lpP = P.sum - P.length - dpP := by
    rcases hP_ev with ⟨k, hk⟩; simp only [lpP]; omega
  have hlqQ_eq : 2 * lqQ = Q.sum - Q.length - dpQ := by
    rcases hQ_ev with ⟨k, hk⟩; simp only [lqQ]; omega
  set lpC := lp - lpP
  set lqC := lq - lqQ
  rcases list_sub_even_ge1 hP1 (m := lpP) (by omega) with ⟨P0, hP0_1, hP0_rel, hP0_sum⟩
  rcases list_sub_even_ge1 hQ1 (m := lqQ) (by omega) with ⟨Q0, hQ0_1, hQ0_rel, hQ0_sum⟩
  have hP0_len : P0.length = P.length := hP0_rel.length_eq
  have hQ0_len : Q0.length = Q.length := hQ0_rel.length_eq
  rcases list_sub_even_ge2 hC2 (m := lpC + lqC) (by omega) with ⟨C2, hC2_2, hC2_rel, hC2_sum⟩
  have hC2_len : C2.length = C.length := hC2_rel.length_eq
  rcases forall₂_even_split hC2_rel (m1 := lpC) (m2 := lqC) hC2_sum with
    ⟨C3, hC23_rel, hC3C_rel, hC3_sum, hC_sum3⟩
  set C0 := List.replicate C.length 2
  have hC0_sum : C0.sum = 2 * C.length := by simp [C0, Nat.mul_comm]
  have hC02_le : List.Forall₂ (· ≤ ·) C0 C2 := by
    have := forall₂_replicate_le hC2_2
    rwa [hC2_len] at this
  rcases forall₂_le_split hC02_le (d1 := P.length - dpP) (d2 := Q.length - dpQ) (by omega) with
    ⟨C1, hC01_le, hC12_le, hC1_sub, hC2_sub⟩
  have h0 : HasC2List (2 * C.length) C.length C.length 0 C0 [] [] :=
    hasC2_cycle C.length hr_pos
  have h1 : HasC2List (2 * C.length + 2 * P0.length) (C.length + 2 * P0.length) C.length 0 C1 P0 [] :=
    h0.grow_tree_P hC01_le hP0_1 (by omega) (fun hne0 => by
      have hneP : P ≠ [] := fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hP0_len, h]))
      have := hdpP_lt hneP
      omega)
  have h2a := h1.swap_pq
  have h2b := h2a.grow_tree_P hC12_le hQ0_1 (by omega) (fun hne0 => by
    have hneQ : Q ≠ [] := fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hQ0_len, h]))
    have := hdpQ_lt hneQ
    omega)
  have h2 := h2b.swap_pq
  have h3 := h2.add_loops_P hP0_rel
  have h4 := h3.add_loops_C hC23_rel
  have h5a := h4.swap_pq
  have h5b := h5a.add_loops_P hQ0_rel
  have h5c := h5b.add_loops_C hC3C_rel
  have h5 := h5c.swap_pq
  have hlpP_div : (P.sum - P0.sum) / 2 = lpP := by omega
  have hlpC_div : (C3.sum - C2.sum) / 2 = lpC := by omega
  have hlqQ_div : (Q.sum - Q0.sum) / 2 = lqQ := by omega
  have hlqC_div : (C.sum - C3.sum) / 2 = lqC := by omega
  have hd_eq : 2 * C.length + 2 * P0.length + 2 * Q0.length +
      2 * ((P.sum - P0.sum) / 2) + 2 * ((C3.sum - C2.sum) / 2) +
      2 * ((Q.sum - Q0.sum) / 2) + 2 * ((C.sum - C3.sum) / 2) = p + q + s := by omega
  have hp_fin : C.length + 2 * P0.length + (P.sum - P0.sum) / 2 + (C3.sum - C2.sum) / 2 = p := by omega
  have hq_fin : C.length + 2 * Q0.length + (Q.sum - Q0.sum) / 2 + (C.sum - C3.sum) / 2 = q := by omega
  have hs_fin : 0 + (P.sum - P0.sum) / 2 + (C3.sum - C2.sum) / 2 +
      (Q.sum - Q0.sum) / 2 + (C.sum - C3.sum) / 2 = s := by omega
  rw [hd_eq, hp_fin, hq_fin, hs_fin] at h5
  exact h5

-- ============================================================================
-- Section 1B: `O_small / O_big` Midpoint Theorem for `c = (2^k, 1)`
-- ============================================================================

/-- Loop weight `wt x = (x - 1) / 2` satisfies `2 * ∑ wt(L) + L.length + #even(L) = L.sum`
    for every list `L` of positive integers. -/
private lemma list_wt_identity {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    2 * (L.map (fun x => (x - 1) / 2)).sum + L.length +
      (L.filter (fun x => decide (Even x))).length = L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have iht := ih (fun x hx => hpos x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    by_cases he : Even a
    · simp only [decide_eq_true he, ↓reduceIte, List.length_cons]
      rcases he with ⟨k, rfl⟩; omega
    · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
      have ho : Odd a := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, rfl⟩; omega

private lemma list_filter_odd_add_even (L : List ℕ) :
    (L.filter (fun x => decide (Odd x))).length +
      (L.filter (fun x => decide (Even x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases he : Even a
    · have hno : ¬ Odd a := Nat.not_odd_iff_even.mpr he
      simp only [decide_eq_true he, decide_eq_false hno, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      simp only [decide_eq_false he, decide_eq_true ho, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Loop-weight wrapper around `hasC2_of_CPQ`. -/
private lemma hasC2_of_CPQ_wt {p q s : ℕ} {C P Q : List ℕ}
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hP1 : ∀ x ∈ P, 1 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hP_odd : P ≠ [] → ∃ x ∈ P, Odd x) (hQ_odd : Q ≠ [] → ∃ x ∈ Q, Odd x)
    (hP_wt : (P.map (fun x => (x - 1) / 2)).sum + C.length + 2 * P.length ≤ p)
    (hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum + C.length + 2 * Q.length ≤ q)
    (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤
      (P.filter (fun x => decide (Odd x))).length + (Q.filter (fun x => decide (Odd x))).length)
    (hcard_eq : 2 * (C.length + P.length + Q.length) + s = p + q)
    (hsum_eq : C.sum + P.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C P Q := by
  set lp := p - C.length - 2 * P.length
  set lq := q - C.length - 2 * Q.length
  set dpP := (P.filter (fun x => decide (Even x))).length
  set dpQ := (Q.filter (fun x => decide (Even x))).length
  have hP_id := list_wt_identity hP1
  have hQ_id := list_wt_identity hQ1
  have hP_oe := list_filter_odd_add_even P
  have hQ_oe := list_filter_odd_add_even Q
  have hP_lt : P ≠ [] → dpP < P.length := by
    intro hne
    rcases hP_odd hne with ⟨x, hx, hxo⟩
    have hpos : 0 < (P.filter (fun a => decide (Odd a))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hxo⟩)
    omega
  have hQ_lt : Q ≠ [] → dpQ < Q.length := by
    intro hne
    rcases hQ_odd hne with ⟨x, hx, hxo⟩
    have hpos : 0 < (Q.filter (fun a => decide (Odd a))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hxo⟩)
    omega
  exact hasC2_of_CPQ (lp := lp) (lq := lq) (dpP := dpP) (dpQ := dpQ)
    hCne hC2 hP1 hQ1 (by omega) (by omega) (by omega)
    (fun h => by simp [dpP, h]) hP_lt (fun h => by simp [dpQ, h]) hQ_lt
    le_rfl (by omega) ⟨(P.map (fun x => (x - 1) / 2)).sum, by omega⟩ (by omega)
    le_rfl (by omega) ⟨(Q.map (fun x => (x - 1) / 2)).sum, by omega⟩ (by omega)
    (by omega) hsum_eq

private lemma list_map_wt_sum_ge {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L, m ≤ (x - 1) / 2) :
    L.length * m ≤ (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have iht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma list_perm_partition_odd_even (L : List ℕ) :
    L.Perm (L.filter (fun x => decide (Odd x)) ++ L.filter (fun x => decide (Even x))) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases he : Even a
    · have hno : ¬ Odd a := Nat.not_odd_iff_even.mpr he
      simp only [decide_eq_true he, decide_eq_false hno, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      simp only [decide_eq_false he, decide_eq_true ho, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

/-- Helper: move a target element `t ∈ L` to the head of `L`. -/
private lemma list_perm_cons_of_mem {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
    ∃ L', L.Perm (t :: L') :=
  ⟨L.erase t, List.perm_cons_erase ht⟩

/-- Forget tracked buckets on `HasC2List` to obtain realizability for `c = replicate (d / 2) 2`. -/
private lemma HasC2List.toRealizable {d p q s : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
    (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) = b)
    (hc : Multiset.replicate (d / 2) 2 = c)
    (h : HasC2List d p q s bC bP bQ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, by rw [hfy, hb], by rw [hfz, hc], hxyz, htr⟩

/-- Helper: `sum(L) - L.length - |L_even|` is always even for positive lists `L`. -/
private lemma list_sum_sub_len_sub_even_is_even {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length ∧
    Even (L.sum - L.length - (L.filter (fun x => decide (Even x))).length) := by
  have hid := list_wt_identity hpos
  have hle : L.length ≤ L.sum := by
    have := list_length_mul_le_sum (L := L) (a := 1) hpos
    omega
  refine ⟨by omega, ?_⟩
  refine ⟨(L.map (fun x => (x - 1) / 2)).sum, ?_⟩
  omega

/-- Helper: for `C` with all elements `≥ 2`, `|C_odd| ≤ C.sum - 2 * C.length`. -/
private lemma list_odd_le_sum_sub_two_len {C : List ℕ} (hC2 : ∀ x ∈ C, 2 ≤ x) :
    (C.filter (fun x => decide (Odd x))).length ≤ C.sum - 2 * C.length ∧
    2 * C.length ≤ C.sum := by
  induction C with
  | nil => simp
  | cons a t ih =>
    have ha := hC2 a (List.mem_cons_self)
    have ⟨ho, hs⟩ := ih (fun x hx => hC2 x (List.mem_cons_of_mem _ hx))
    by_cases hao : Odd a
    · have ha3 : 3 ≤ a := by rcases hao with ⟨k, rfl⟩; omega
      simp [hao]; omega
    · simp [hao]; omega

/-- Universal sorting-free Case A theorem for `HasC2List` (`P = []`, `|C| = p`, `lp = 0, lq = s`):
    succeeds whenever `C` has length `p`, all `≥ 2`, some element `≥ 3`, `|C_odd| ≤ |Q_odd|`, and `|Q_odd| ≥ 1`. -/
private lemma hasC2_caseA_exact {p q s : ℕ} {C Q : List ℕ}
    (hp1 : 1 ≤ p) (hClen : C.length = p) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hCge3 : ∃ x ∈ C, 3 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hQodd_pos : 1 ≤ (Q.filter (fun x => decide (Odd x))).length)
    (hCodd_le : (C.filter (fun x => decide (Odd x))).length ≤
      (Q.filter (fun x => decide (Odd x))).length)
    (hcard : 2 * (C.length + Q.length) + s = p + q)
    (hsum : C.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C [] Q := by
  have hCne : C ≠ [] := by intro h0; rw [h0] at hClen; simp at hClen; omega
  have hQne : Q ≠ [] := by intro h0; rw [h0] at hQodd_pos; simp at hQodd_pos
  have ⟨hCodd_le_ex, hC2len⟩ := list_odd_le_sum_sub_two_len hC2
  have hCex_pos : 1 ≤ C.sum - 2 * C.length := by
    rcases hCge3 with ⟨x, hxC, hx3⟩
    rcases List.append_of_mem hxC with ⟨l1, l2, rfl⟩
    have h1 := (list_odd_le_sum_sub_two_len (C := l1) (fun y hy => hC2 y (by simp [hy]))).2
    have h2 := (list_odd_le_sum_sub_two_len (C := l2) (fun y hy => hC2 y (by simp [hy]))).2
    simp only [List.sum_append, List.sum_cons, List.length_append, List.length_cons] at *
    omega
  have ⟨hfeQ_le, hfeQ_ev⟩ := list_sum_sub_len_sub_even_is_even hQ1
  have hfoeQ := list_filter_odd_add_even Q
  have hQlen_le_sum : Q.length ≤ Q.sum := by
    have := list_length_mul_le_sum (L := Q) (a := 1) hQ1
    omega
  set feQ := (Q.filter (fun x => decide (Even x))).length
  set T := Q.sum - Q.length
  by_cases hcase : T ≤ feQ + 2 * s
  · refine hasC2_of_CPQ (lp := 0) (lq := s) (dpP := 0) (dpQ := feQ) hCne hC2
      (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
      (by simp [hClen]; omega) (fun _ => rfl) (fun h => absurd rfl h)
      (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
      le_rfl hfeQ_le hfeQ_ev (by omega) (by simp; omega) (by simp; exact hsum)
  · refine hasC2_of_CPQ (lp := 0) (lq := s) (dpP := 0) (dpQ := T - 2 * s) hCne hC2
      (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
      (by simp [hClen]; omega) (fun _ => rfl) (fun h => absurd rfl h)
      (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega)
      (by refine ⟨s, ?_⟩; omega) (by omega)
      (by simp; omega) (by simp; exact hsum)

/-- Helper: greedily pick prefix length `ep ≤ L.length` maximizing `base + sum (2 + (x - 1)/2) ≤ p`. -/
private lemma prefix_wt_greedy (L : List ℕ) (base p : ℕ) (h0 : base ≤ p) :
    ∃ ep ≤ L.length,
      base + ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ≤ p ∧
      (ep = L.length ∨
        p < base + ((L.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1)) := by
  induction L generalizing base with
  | nil => exact ⟨0, le_rfl, by simpa using h0, Or.inl rfl⟩
  | cons a t ih =>
    by_cases h1 : base + (a - 1) / 2 + 2 ≤ p
    · rcases ih (base + (a - 1) / 2 + 2) h1 with ⟨ep, hep, hle, hmax⟩
      refine ⟨ep + 1, by simp; omega, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega, ?_⟩
      rcases hmax with rfl | hgt
      · exact Or.inl (by simp)
      · exact Or.inr (by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega)
    · exact ⟨0, by simp, by simpa using h0, Or.inr (by simp [List.take_succ_cons]; omega)⟩

/-- A genus-0 `r = 2` map with `z`-cycle type `{2^((d-r)/2), 1^r}`, tracking white-vertex
    buckets `bC` (touching both `fp` and `fq`), `bP` (touching `fp`), and `bQ` (touching `fq`). -/
private def HasC2Leaves (d p q s r : ℕ) (bC bP bQ : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 ∧
    2 * ((d - r) / 2) + r = d ∧
    oL x fp = p ∧ oL x fq = q ∧ ¬ x.SameCycle fp fq ∧
    uC.map (oL y) = bC ∧ uP.map (oL y) = bP ∧ uQ.map (oL y) = bQ ∧
    (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uP, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
    (∀ u ∈ uQ, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)

private lemma HasC2List.toLeaves {d p q s : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC bP bQ) : HasC2Leaves d p q s 0 bC bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  exact ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, by simpa using hfz, by omega,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩

private lemma HasC2Leaves.swap_pq {d p q s r : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC bP bQ) : HasC2Leaves d q p s r bC bQ bP := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  refine ⟨x, y, z, fq, fp, uC, uQ, uP, hxyz, htr, ?_, ?_, hfz, hd2, hfq, hfp,
    fun h => hne h.symm, hmC, hmQ, hmP, ?_, fun u hu => ⟨(hiC u hu).2, (hiC u hu).1⟩, hiQ, hiP⟩
  · rw [hfx, Multiset.cons_swap]
  · rw [hfy]
    have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left bC List.perm_append_comm
    exact Multiset.coe_eq_coe.mpr hperm
  · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left uC List.perm_append_comm
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2Leaves.perm {d p q s r : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
    (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
    (h : HasC2Leaves d p q s r bC bP bQ) : HasC2Leaves d p q s r bC' bP' bQ' := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  have liftPerm : ∀ {b b' : List ℕ}, b.Perm b' →
      ∀ {u : List (Fin d)}, u.map (oL y) = b → ∃ u' : List (Fin d), u.Perm u' ∧ u'.map (oL y) = b' := by
    intro b b' hp
    induction hp with
    | nil => intro u hm; exact ⟨[], by cases u <;> simp_all, by simp⟩
    | cons a _ ih =>
      intro u hm
      cases u with
      | nil => simp at hm
      | cons u0 us =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases ih hm.2 with ⟨us', hus', hmap⟩
        exact ⟨u0 :: us', hus'.cons u0, by simp [hm.1, hmap]⟩
    | swap a b l =>
      intro u hm
      cases u with
      | nil => simp at hm
      | cons u0 us =>
        cases us with
        | nil => simp at hm
        | cons u1 us' =>
          simp only [List.map_cons, List.cons.injEq] at hm
          exact ⟨u1 :: u0 :: us', List.Perm.swap u1 u0 us', by simp [hm.1, hm.2.1, hm.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro u hm
      rcases ih1 hm with ⟨u1, hu1, hm1⟩
      rcases ih2 hm1 with ⟨u2, hu2, hm2⟩
      exact ⟨u2, hu1.trans hu2, hm2⟩
  rcases liftPerm hC hmC with ⟨uC', huC', hmC'⟩
  rcases liftPerm hP hmP with ⟨uP', huP', hmP'⟩
  rcases liftPerm hQ hmQ with ⟨uQ', huQ', hmQ'⟩
  refine ⟨x, y, z, fp, fq, uC', uP', uQ', hxyz, htr, hfx, ?_, hfz, hd2, hfp, hfq, hne,
    hmC', hmP', hmQ', ?_, fun u hu => hiC u (huC'.symm.subset hu),
    fun u hu => hiP u (huP'.symm.subset hu), fun u hu => hiQ u (huQ'.symm.subset hu)⟩
  · rw [hfy]; exact Multiset.coe_eq_coe.mpr ((hC.append hP).append hQ)
  · exact (((huC'.append huP').append huQ').pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2Leaves.toRealizable {d p q s r : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
    (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) = b)
    (hc : Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 = c)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, by rw [hfy, hb], by rw [hfz, hc], hxyz, htr⟩

/-- Core 1-black-leaf lift via `lift_opW` at dart `a` touching `fp`: increments `oL y a`, `p`, `r`,
    and preserves all `y`-orbit separation and `fp`/`fq` incidences of every vertex. -/
private lemma lift_leaf_at_core {d p q s r : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1)
    (hd2 : 2 * ((d - r) / 2) + r = d)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x1 y1 z1 : Perm (Fin (d + 1))),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y1 + {oL y a} = fullCycleType y + {oL y a + 1} ∧
      fullCycleType z1 = Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 ∧
      oL x1 fp.succ = p + 1 ∧ oL x1 fq.succ = q ∧ ¬ x1.SameCycle fp.succ fq.succ ∧
      (∀ e : Fin d, oL y1 e.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y1.SameCycle e1.succ e2.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x1.SameCycle (y1 e.succ) fp.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x1.SameCycle (y1 e.succ) fq.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, _, _, hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hy1_sc : ∀ i j : Fin d, y1.SameCycle i.succ j.succ ↔ y.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff y a i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ := by
    have h1 : x1.SameCycle (y a).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_fq : oL x1 fq.succ = q := by
    have hnq : ¬ (ext0 x).SameCycle (y a).succ fq.succ := fun hc =>
      hne (hxa.symm.trans ((ext0_sameCycle_succ x (y a) fq).mp hc))
    rw [oL_mul_swap_other (ext0 x) hnq (fun hc => ext0_not_sameCycle_zero x fq hc.symm),
      ext0_oL_succ, hfq]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 =
      Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 := by
    rw [show (d + 1) - (r + 1) = d - r by omega, hfz1, hfz, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  have hy1_oL : ∀ e : Fin d, oL y1 e.succ = if y.SameCycle a e then oL y e + 1 else oL y e := by
    intro e
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]
      have hsc1 : y1.SameCycle a.succ e.succ := (hy1_sc a e).mpr hsc
      have hsc0 : y1.SameCycle a.succ 0 :=
        (sameCycle_mul_swap (ext0 y) (ext0_not_sameCycle_zero y a) 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc1, oL_of_sameCycle hsc0, hy1_0, oL_of_sameCycle hsc]
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  have hinc_p : ∀ e : Fin d, x.SameCycle (y e) fp → x1.SameCycle (y1 e.succ) fp.succ := by
    intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy1_a : y1 e.succ = 0 := by
        change ext0 y (swap e.succ (0 : Fin (d + 1)) e.succ) = 0
        rw [swap_apply_left, ext0_zero]
      rw [hy1_a]; exact hx1_0_fp
    · have hy1_e : y1 e.succ = (y e).succ := by
        change ext0 y (swap a.succ (0 : Fin (d + 1)) e.succ) = (y e).succ
        rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _), ext0_succ]
      rw [hy1_e]; exact (hx1_sc (y e) fp).mpr hxe
  have hinc_q : ∀ e : Fin d, x.SameCycle (y e) fq → x1.SameCycle (y1 e.succ) fq.succ := by
    intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1_e : y1 e.succ = (y e).succ := by
      change ext0 y (swap a.succ (0 : Fin (d + 1)) e.succ) = (y e).succ
      rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _), ext0_succ]
    rw [hy1_e]; exact (hx1_sc (y e) fq).mpr hxe
  exact ⟨x1, y1, z1, hxyz1, htr1, hfx1', hfy1, hfz1', hx1_fp, hx1_fq,
    fun hc => hne ((hx1_sc fp fq).mp hc), hy1_oL, hy1_sc, hinc_p, hinc_q⟩

/-- Attach 1 black leaf onto `w :: bC` on the `p`-face. -/
private lemma HasC2Leaves.add_leaf_C_p {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r (w :: bC) bP bQ) :
    HasC2Leaves (d + 1) (p + 1) q s (r + 1) ((w + 1) :: bC) bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  cases uC with
  | nil => simp at hmC
  | cons u0 us =>
    simp only [List.map_cons, List.cons.injEq] at hmC
    rcases (hiC u0 (List.mem_cons_self)).1 with ⟨a, hya, hxa⟩
    rcases lift_leaf_at_core hxyz htr hfx hfz hd2 hfp hfq hne hxa with
      ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hfq1, hne1, hy1_oL, hy1_sc, hinc_p, hinc_q⟩
    have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya, hmC.1]
    have hfy1' : fullCycleType y1 = ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [hoLa, hfy] at hfy1
      have h2 : fullCycleType y1 + {w} = ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
        rw [hfy1]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hpw_head : ∀ v ∈ us ++ uP ++ uQ, ¬ y.SameCycle a v := fun v hv hsc => by
      have hpw' : (u0 :: (us ++ uP ++ uQ)).Pairwise (fun a b => ¬ y.SameCycle a b) := by
        simpa [List.cons_append] using hpw
      have h0 : ¬ y.SameCycle u0 v := (List.pairwise_cons.mp hpw').1 v hv
      exact h0 (hya.trans hsc)
    have hmap_us : (us.map Fin.succ).map (oL y1) = bC := by
      rw [← hmC.2, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_left uP hv)), ↓reduceIte]
    have hmap_P : (uP.map Fin.succ).map (oL y1) = bP := by
      rw [← hmP, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_right us hv)), ↓reduceIte]
    have hmap_Q : (uQ.map Fin.succ).map (oL y1) = bQ := by
      rw [← hmQ, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v, hpw_head v (List.mem_append_right (us ++ uP) hv), ↓reduceIte]
    refine ⟨x1, y1, z1, fp.succ, fq.succ, u0.succ :: us.map Fin.succ, uP.map Fin.succ, uQ.map Fin.succ,
      hxyz1, htr1, hfx1, hfy1', hfz1, by omega, hfp1, hfq1, hne1, ?_, hmap_P, hmap_Q, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hy1_oL u0, hya.symm, ↓reduceIte, hmC.1, hmap_us]
    · have hmap_all : (u0.succ :: us.map Fin.succ) ++ uP.map Fin.succ ++ uQ.map Fin.succ =
          ((u0 :: us) ++ uP ++ uQ).map Fin.succ := by simp [List.map_append]
      rw [hmap_all, List.pairwise_map]
      exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
    · intro u hu
      have hu_mem : ∃ e ∈ (u0 :: us), e.succ = u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨u0, List.mem_cons_self, rfl⟩
        · rcases List.mem_map.mp hu' with ⟨e, he, rfl⟩; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      rcases hu_mem with ⟨e, he, rfl⟩
      rcases (hiC e he).1 with ⟨c1, hyc1, hxc1⟩
      rcases (hiC e he).2 with ⟨c2, hyc2, hxc2⟩
      exact ⟨⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩,
             ⟨c2.succ, (hy1_sc e c2).mpr hyc2, hinc_q c2 hxc2⟩⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiP e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiQ e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_q c1 hxc1⟩

/-- Attach 1 black leaf onto `w :: bP` on the `p`-face. -/
private lemma HasC2Leaves.add_leaf_P {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC (w :: bP) bQ) :
    HasC2Leaves (d + 1) (p + 1) q s (r + 1) bC ((w + 1) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  cases uP with
  | nil => simp at hmP
  | cons u0 us =>
    simp only [List.map_cons, List.cons.injEq] at hmP
    rcases hiP u0 (List.mem_cons_self) with ⟨a, hya, hxa⟩
    rcases lift_leaf_at_core hxyz htr hfx hfz hd2 hfp hfq hne hxa with
      ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hfq1, hne1, hy1_oL, hy1_sc, hinc_p, hinc_q⟩
    have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
    have hfy1' : fullCycleType y1 = ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [hoLa, hfy] at hfy1
      have h2 : fullCycleType y1 + {w} = ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
        rw [hfy1]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hpw_rot : (u0 :: (uC ++ us ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
      have hperm : (uC ++ (u0 :: us) ++ uQ).Perm (u0 :: (uC ++ us ++ uQ)) := by
        rw [List.append_assoc]
        have h1 : (uC ++ u0 :: (us ++ uQ)).Perm (u0 :: (uC ++ (us ++ uQ))) := List.perm_middle
        simp only [List.append_assoc] at h1 ⊢; exact h1
      exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
    have hpw_head : ∀ v ∈ uC ++ us ++ uQ, ¬ y.SameCycle a v := fun v hv hsc =>
      (List.pairwise_cons.mp hpw_rot).1 v hv (hya.trans hsc)
    have hmap_C : (uC.map Fin.succ).map (oL y1) = bC := by
      rw [← hmC, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_left us hv)), ↓reduceIte]
    have hmap_us : (us.map Fin.succ).map (oL y1) = bP := by
      rw [← hmP.2, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_right uC hv)), ↓reduceIte]
    have hmap_Q : (uQ.map Fin.succ).map (oL y1) = bQ := by
      rw [← hmQ, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v, hpw_head v (List.mem_append_right (uC ++ us) hv), ↓reduceIte]
    refine ⟨x1, y1, z1, fp.succ, fq.succ, uC.map Fin.succ, u0.succ :: us.map Fin.succ, uQ.map Fin.succ,
      hxyz1, htr1, hfx1, hfy1', hfz1, by omega, hfp1, hfq1, hne1, hmap_C, ?_, hmap_Q, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hy1_oL u0, hya.symm, ↓reduceIte, hmP.1, hmap_us]
    · have hmap_all : uC.map Fin.succ ++ (u0.succ :: us.map Fin.succ) ++ uQ.map Fin.succ =
          (uC ++ (u0 :: us) ++ uQ).map Fin.succ := by simp [List.map_append]
      rw [hmap_all, List.pairwise_map]
      exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases (hiC e he).1 with ⟨c1, hyc1, hxc1⟩
      rcases (hiC e he).2 with ⟨c2, hyc2, hxc2⟩
      exact ⟨⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩,
             ⟨c2.succ, (hy1_sc e c2).mpr hyc2, hinc_q c2 hxc2⟩⟩
    · intro u hu
      have hu_mem : ∃ e ∈ (u0 :: us), e.succ = u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨u0, List.mem_cons_self, rfl⟩
        · rcases List.mem_map.mp hu' with ⟨e, he, rfl⟩; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      rcases hu_mem with ⟨e, he, rfl⟩
      rcases hiP e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiQ e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_q c1 hxc1⟩

/-- Iterated black-leaf attachment on `bC` along the `p`-face for any `bC ≤ bC'`. -/
private lemma HasC2Leaves.inc_C_p (k : ℕ) :
    ∀ {d p q s r : ℕ} {bC bC' bP bQ : List ℕ},
    List.Forall₂ (· ≤ ·) bC bC' → bC'.sum - bC.sum = k →
    HasC2Leaves d p q s r bC bP bQ →
    HasC2Leaves (d + k) (p + k) q s (r + k) bC' bP bQ := by
  induction k with
  | zero =>
    intro d p q s r bC bC' bP bQ hle hk h
    have heq : bC = bC' := forall₂_le_eq_of_sum_le hle (by omega)
    subst heq; simpa using h
  | succ k ih =>
    intro d p q s r bC bC' bP bQ hle hk h
    have hsum_le := forall₂_le_sum_le hle
    rcases forall₂_le_dec_one hle (by omega) with ⟨bMid, rest, w, hle_mid, hsum_mid, hp_mid, hp_end⟩
    have h1 := ih hle_mid (by omega) h
    have h2 := (h1.perm hp_mid (List.Perm.refl _) (List.Perm.refl _)).add_leaf_C_p
    exact (h2.perm hp_end.symm (List.Perm.refl _) (List.Perm.refl _))

/-- Iterated black-leaf attachment on `bC` along the `q`-face for any `bC ≤ bC'`. -/
private lemma HasC2Leaves.inc_C_q {d p q s r k : ℕ} {bC bC' bP bQ : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bC bC') (hk : bC'.sum - bC.sum = k)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    HasC2Leaves (d + k) p (q + k) s (r + k) bC' bP bQ :=
  (h.swap_pq.inc_C_p k hle hk).swap_pq

/-- Iterated black-leaf attachment on `bP` along the `p`-face for any `bP ≤ bP'`. -/
private lemma HasC2Leaves.inc_P (k : ℕ) :
    ∀ {d p q s r : ℕ} {bC bP bP' bQ : List ℕ},
    List.Forall₂ (· ≤ ·) bP bP' → bP'.sum - bP.sum = k →
    HasC2Leaves d p q s r bC bP bQ →
    HasC2Leaves (d + k) (p + k) q s (r + k) bC bP' bQ := by
  induction k with
  | zero =>
    intro d p q s r bC bP bP' bQ hle hk h
    have heq : bP = bP' := forall₂_le_eq_of_sum_le hle (by omega)
    subst heq; simpa using h
  | succ k ih =>
    intro d p q s r bC bP bP' bQ hle hk h
    have hsum_le := forall₂_le_sum_le hle
    rcases forall₂_le_dec_one hle (by omega) with ⟨bMid, rest, w, hle_mid, hsum_mid, hp_mid, hp_end⟩
    have h1 := ih hle_mid (by omega) h
    have h2 := (h1.perm (List.Perm.refl _) hp_mid (List.Perm.refl _)).add_leaf_P
    exact (h2.perm (List.Perm.refl _) hp_end.symm (List.Perm.refl _))

/-- Iterated black-leaf attachment on `bQ` along the `q`-face for any `bQ ≤ bQ'`. -/
private lemma HasC2Leaves.inc_Q {d p q s r k : ℕ} {bC bP bQ bQ' : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bQ bQ') (hk : bQ'.sum - bQ.sum = k)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    HasC2Leaves (d + k) p (q + k) s (r + k) bC bP bQ' :=
  (h.swap_pq.inc_P k hle hk).swap_pq

/-- Shrink an even list `L` (all even `≥ 2`) by an even amount `rem` while keeping every element even `≥ 2`. -/
private lemma list_shrink_even (L : List ℕ) (hev : ∀ x ∈ L, Even x ∧ 2 ≤ x) :
    ∀ (rem : ℕ), Even rem → rem ≤ L.sum - 2 * L.length →
    ∃ L' : List ℕ, List.Forall₂ (· ≤ ·) L' L ∧ (∀ x ∈ L', Even x ∧ 2 ≤ x) ∧
      L.sum - L'.sum = rem ∧ L'.length = L.length := by
  induction L with
  | nil =>
    intro rem _ hrem; simp at hrem; subst hrem
    exact ⟨[], List.Forall₂.nil, by simp, rfl, rfl⟩
  | cons a t ih =>
    intro rem hrem_ev hrem
    have ha := hev a (List.mem_cons_self)
    have ht_ev : ∀ x ∈ t, Even x ∧ 2 ≤ x := fun x hx => hev x (List.mem_cons_of_mem _ hx)
    have ht_sum_ge : 2 * t.length ≤ t.sum := by
      have := list_length_mul_le_sum (L := t) (a := 2) (fun x hx => (ht_ev x hx).2)
      omega
    set dec := min rem (a - 2)
    have hdec_ev : Even dec := by
      by_cases h : rem ≤ a - 2
      · simpa [dec, Nat.min_eq_left h] using hrem_ev
      · rw [show dec = a - 2 by omega]
        rcases ha.1 with ⟨k, rfl⟩; refine ⟨k - 1, ?_⟩; omega
    have hrem'_ev : Even (rem - dec) := by
      rcases hrem_ev with ⟨r1, hr1⟩; rcases hdec_ev with ⟨r2, hr2⟩
      refine ⟨r1 - r2, ?_⟩; omega
    have hrem' : rem - dec ≤ t.sum - 2 * t.length := by
      simp only [List.sum_cons, List.length_cons, Nat.mul_succ] at hrem; omega
    rcases ih ht_ev (rem - dec) hrem'_ev hrem' with ⟨t', hle', hge', hsub', hlen'⟩
    have ht'_le : t'.sum ≤ t.sum := forall₂_le_sum_le hle'
    refine ⟨(a - dec) :: t', List.Forall₂.cons (by omega) hle', ?_, ?_, by simp [hlen']⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · rcases ha.1 with ⟨r1, hr1⟩; rcases hdec_ev with ⟨r2, hr2⟩
        exact ⟨⟨r1 - r2, by omega⟩, by omega⟩
      · exact hge' x hx'
    · simp only [List.sum_cons]; omega

-- Write your proof section here (keep 'end <namespace>' at the bottom).

-- Section 4: `w = 2 ∧ v ≥ 3` via `HasC2Leaves` (`hasC2_caseA_exact` / `hasC2_of_CPQ_wt`)
-- ==============================================================================

/-- Interpolate `A ≤ M ≤ B` with `M.sum - A.sum = t` for any `t ≤ B.sum - A.sum`. -/
private lemma list_interp_le : ∀ {A B : List ℕ},
    List.Forall₂ (· ≤ ·) A B → ∀ t : ℕ, t ≤ B.sum - A.sum →
    ∃ M : List ℕ, List.Forall₂ (· ≤ ·) A M ∧ List.Forall₂ (· ≤ ·) M B ∧
      M.sum - A.sum = t ∧ A.sum ≤ M.sum ∧ M.sum ≤ B.sum
  | [], [], _, t, ht => ⟨[], List.Forall₂.nil, List.Forall₂.nil, by simp at ht ⊢; omega, le_rfl, le_rfl⟩
  | a :: as, b :: bs, List.Forall₂.cons hab htl, t, ht => by
    have hsum_le : as.sum ≤ bs.sum := by
      clear * - htl
      induction htl with
      | nil => exact le_rfl
      | cons h1 _ ih => simp only [List.sum_cons]; omega
    simp only [List.sum_cons] at ht
    set d0 := min t (b - a)
    rcases list_interp_le htl (t - d0) (by simp only [d0]; omega) with
      ⟨ms, h1, h2, h3, h4, h5⟩
    refine ⟨(a + d0) :: ms, List.Forall₂.cons (by omega) h1,
      List.Forall₂.cons (by simp only [d0]; omega) h2, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, d0]; omega
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons, d0]; omega

/-- Split a `HasC2Leaves` increment `C_shr ≤ C_orig` across `p`-face (`kCp`) and `q`-face (`kC - kCp`). -/
private lemma hasC2Leaves_inc_C_split {d p q s r kC kCp : ℕ} {C_shr C_orig bP bQ : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) C_shr C_orig) (hkC : C_orig.sum - C_shr.sum = kC)
    (hkCp : kCp ≤ kC) (h : HasC2Leaves d p q s r C_shr bP bQ) :
    HasC2Leaves (d + kC) (p + kCp) (q + (kC - kCp)) s (r + kC) C_orig bP bQ := by
  rcases list_interp_le hle kCp (by omega) with ⟨C_mid, h1, h2, h3, h4, h5⟩
  have hp1 := h.inc_C_p kCp h1 h3
  have hq1 := hp1.inc_C_q (k := kC - kCp) h2 (by omega)
  have hdim : d + kCp + (kC - kCp) = d + kC := by omega
  have hr_eq : r + kCp + (kC - kCp) = r + kC := by omega
  rwa [hdim, hr_eq] at hq1

/-- Helper: `L.sum = 2 * L.length + 2 * (L.map wt).sum` for lists of even numbers `≥ 2`. -/
private lemma list_sum_eq_wt_even {L : List ℕ} (h : ∀ x ∈ L, Even x ∧ 2 ≤ x) :
    L.sum = 2 * L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨⟨t, rfl⟩, h2⟩
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    omega

/-- Helper: `L.sum = L.length + 2 * (L.map wt).sum` for lists of odd numbers. -/
private lemma list_sum_eq_wt_odd {L : List ℕ} (h : ∀ x ∈ L, Odd x) :
    L.sum = L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨t, rfl⟩
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    omega

/-- Helper: `List.Forall₂ (· ≤ ·)` preserves `sum` monotonicity. -/
private lemma forall₂_sum_le {A B : List ℕ} (h : List.Forall₂ (· ≤ ·) A B) : A.sum ≤ B.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h1 _ ih => simp only [List.sum_cons]; omega

/-- Helper: subtracting `1` from every element `≥ 1` drops the list sum by `L.length`. -/
private lemma list_map_sub_one_sum {L : List ℕ} (h : ∀ x ∈ L, 1 ≤ x) :
    (L.map (fun x => x - 1)).sum + L.length = L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Helper: complementary boolean filters partition a list up to permutation. -/
private lemma list_perm_filter_split (p q : ℕ → Bool) (h : ∀ x, q x = !p x) :
    ∀ L : List ℕ, (L.filter p ++ L.filter q).Perm L
  | [] => List.Perm.refl []
  | a :: tl => by
    have ih := list_perm_filter_split p q h tl
    cases hp : p a
    · simp only [List.filter_cons, hp, h a, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, h a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

/-- Subcase 4a (`w = 2 ∧ v = 3`): closed-form proof for `B = {2^r, 1^k}`, `C = {3^a, 2^b, 1^c}`
    (`a = c + 2s + k`, `r = a + b + c + s`) via `hasC2_caseA_exact`, `hasC2_of_CPQ_wt`, and `HasC2Leaves`. -/
private lemma realizable_w2_v3 {d p q s r k a b c : ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hk1 : 1 ≤ k) (hc1 : 1 ≤ c)
    (hd_eq : p + q + s = d) (hr_eq : r = a + b + c + s)
    (hcard : (r + k) + (a + b + c) = p + q)
    (hCs : 3 * a + 2 * b + c = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate r 2 + Multiset.replicate k 1 ∧
      fullCycleType z = Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ha_eq : a = c + 2 * s + k := by omega
  have hpq_id : p + q = 4 * c + 5 * s + 2 * b + 3 * k := by omega
  have hrep_le : ∀ n : ℕ, List.Forall₂ (· ≤ ·) (List.replicate n 2) (List.replicate n 3) := by
    intro n; induction n with
    | zero => exact List.Forall₂.nil
    | succ m ih => exact List.Forall₂.cons (by omega) ih
  have hfinish_leaves : ∀ {C_orig P_orig Q_orig : List ℕ},
      ((C_orig ++ P_orig ++ Q_orig : List ℕ) : Multiset ℕ) =
        Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 →
      HasC2Leaves d p q s k C_orig P_orig Q_orig →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate r 2 + Multiset.replicate k 1 ∧
        fullCycleType z = Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro C_orig P_orig Q_orig hC_eq hL
    have hdr : (d - k) / 2 = r := by omega
    exact realizable_swap_bc (hL.toRealizable hC_eq (by rw [hdr]))
  have h3odd : decide (Odd 3) = true := by decide
  have h2odd : decide (Odd 2) = false := by decide
  have h1odd : decide (Odd 1) = true := by decide
  set Csz := c + s + b + k
  by_cases hR1 : p ≤ Csz
  · -- Rule 1: `C_l` takes `m3 = min p (c + s)` threes and `m2 = p - m3` twos; `P_l = []`; all `k` leaves on `q`.
    set m3 := min p (c + s)
    set m2 := p - m3
    set kC := m2 - b
    set kQ := k - kC
    have hm3_ge1 : 1 ≤ m3 := by simp only [m3]; omega
    have hm2_le : m2 ≤ b + k := by simp only [m3, m2]; omega
    have hkC_le : kC ≤ m2 ∧ kC ≤ k := by simp only [kC]; omega
    have hkQ_le : kQ ≤ b + k - m2 := by simp only [kQ, kC]; omega
    set C_shr := List.replicate m3 3 ++ List.replicate (m2 - kC) 2 ++ List.replicate kC 2
    set C_orig := List.replicate m3 3 ++ List.replicate (m2 - kC) 2 ++ List.replicate kC 3
    set Q_shr := List.replicate (c + 2 * s - m3) 3 ++ List.replicate (b + k - m2 - kQ) 2 ++
      List.replicate kQ 2 ++ List.replicate c 1
    set Q_orig := List.replicate (c + 2 * s - m3) 3 ++ List.replicate (b + k - m2 - kQ) 2 ++
      List.replicate kQ 3 ++ List.replicate c 1
    have hqodd : (Q_shr.filter (fun x => decide (Odd x))).length = (c + 2 * s - m3) + c := by
      simp only [Q_shr, List.filter_append, List.filter_replicate, h3odd, h2odd, h1odd,
        Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate, List.length_nil, add_zero]
    have hbase : HasC2List (p + (q - k) + s) p (q - k) s C_shr [] Q_shr := by
      apply hasC2_caseA_exact (by omega)
      · simp only [C_shr, List.length_append, List.length_replicate]; clear * - hm3_ge1 hm2_le hkC_le; omega
      · intro x hx; simp only [C_shr, List.mem_append, List.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
      · exact ⟨3, by simp only [C_shr, List.mem_append, List.mem_replicate]; left; left; exact ⟨by omega, trivial⟩, le_rfl⟩
      · intro x hx; simp only [Q_shr, List.mem_append, List.mem_replicate] at hx
        rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
      · omega
      · have hcodd : (C_shr.filter (fun x => decide (Odd x))).length = m3 := by
          simp only [C_shr, List.filter_append, List.filter_replicate, h3odd, h2odd,
            Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate, List.length_nil, add_zero]
        rw [hcodd, hqodd]; simp only [m3]; omega
      · simp only [C_shr, Q_shr, List.length_append, List.length_replicate]; clear * - hpq_id hm3_ge1 hm2_le hkC_le hkQ_le hpq hs3 hc1 hk1; omega
      · simp only [C_shr, Q_shr, List.sum_append, List.sum_replicate, smul_eq_mul]
        clear * - hpq_id hm3_ge1 hm2_le hkC_le hkQ_le hpq hs3 hc1 hk1; omega
    have hC_le : List.Forall₂ (· ≤ ·) C_shr C_orig := forall₂_append (forall₂_le_refl _) (hrep_le kC)
    have hQ_le : List.Forall₂ (· ≤ ·) Q_shr Q_orig :=
      forall₂_append (forall₂_append (forall₂_le_refl _) (hrep_le kQ)) (forall₂_le_refl _)
    have hL1 := hbase.toLeaves.inc_C_q (k := kC) hC_le
      (by simp only [C_orig, C_shr, List.sum_append, List.sum_replicate, smul_eq_mul]; omega)
    have hL2 := hL1.inc_Q (k := kQ) hQ_le
      (by simp only [Q_orig, Q_shr, List.sum_append, List.sum_replicate, smul_eq_mul]; omega)
    have hdim : p + (q - k) + s + kC + kQ = d := by clear * - hd_eq hpq hpq_id hkC_le hs3 hc1 hk1; omega
    have hq_fin : q - k + kC + kQ = q := by clear * - hpq hpq_id hkC_le hs3 hc1 hk1; omega
    have hk_fin : 0 + kC + kQ = k := by clear * - hkC_le; omega
    rw [hdim, hq_fin, hk_fin] at hL2
    refine hfinish_leaves ?_ hL2
    simp only [C_orig, Q_orig, List.append_nil, ← Multiset.coe_add, Multiset.coe_replicate]
    have ha_sum : m3 + kC + (c + 2 * s - m3) + kQ = a := by clear * - ha_eq hkC_le hm3_ge1 hs3 hc1; omega
    have hb_sum : (m2 - kC) + (b + k - m2 - kQ) = b := by clear * - hm2_le hkC_le hkQ_le; omega
    calc Multiset.replicate m3 3 + Multiset.replicate (m2 - kC) 2 + Multiset.replicate kC 3 +
          (Multiset.replicate (c + 2 * s - m3) 3 + Multiset.replicate (b + k - m2 - kQ) 2 +
            Multiset.replicate kQ 3 + Multiset.replicate c 1)
        = (Multiset.replicate m3 3 + Multiset.replicate kC 3 +
            Multiset.replicate (c + 2 * s - m3) 3 + Multiset.replicate kQ 3) +
          (Multiset.replicate (m2 - kC) 2 + Multiset.replicate (b + k - m2 - kQ) 2) +
          Multiset.replicate c 1 := by abel
      _ = Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
            ← Multiset.replicate_add, ha_sum, hb_sum]
  · -- `p > Csz`: put `C_shr = [3^(c+s), 2^b, 2^k]` (`C_orig = [3^(c+s), 2^b, 3^k]`, `kC = k`!).
    set C_shr := List.replicate (c + s) 3 ++ List.replicate b 2 ++ List.replicate k 2
    set C_orig := List.replicate (c + s) 3 ++ List.replicate b 2 ++ List.replicate k 3
    have hC_le : List.Forall₂ (· ≤ ·) C_shr C_orig := forall₂_append (forall₂_le_refl _) (hrep_le k)
    have hC_diff : C_orig.sum - C_shr.sum = k := by
      simp only [C_orig, C_shr, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
    have hC_odd : (C_shr.filter (fun x => decide (Odd x))).length = c + s := by
      simp only [C_shr, List.filter_append, List.filter_replicate, h3odd, h2odd,
        Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate, List.length_nil, add_zero]
    set T := p - Csz
    by_cases hR2 : T ≤ k
    · -- Rule 2: `P = []`, `Q = [3^s, 1^c]`, `kCp = T`, `kCq = k - T`.
      set Q_l := List.replicate s 3 ++ List.replicate c 1
      have hqodd : (Q_l.filter (fun x => decide (Odd x))).length = s + c := by
        simp only [Q_l, List.filter_append, List.filter_replicate, h3odd, h1odd,
          ↓reduceIte, List.length_append, List.length_replicate]
      have hbase : HasC2List (Csz + (q - (k - T)) + s) Csz (q - (k - T)) s C_shr [] Q_l := by
        apply hasC2_caseA_exact (by omega)
        · simp only [C_shr, List.length_append, List.length_replicate]; omega
        · intro x hx; simp only [C_shr, List.mem_append, List.mem_replicate] at hx
          rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
        · exact ⟨3, by simp only [C_shr, List.mem_append, List.mem_replicate]; left; left; exact ⟨by omega, trivial⟩, le_rfl⟩
        · intro x hx; simp only [Q_l, List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · omega
        · rw [hC_odd, hqodd]; omega
        · simp only [C_shr, Q_l, List.length_append, List.length_replicate]; clear * - hpq_id hR1 hR2 hpq hs3 hc1 hk1; omega
        · simp only [C_shr, Q_l, List.sum_append, List.sum_replicate, smul_eq_mul]; clear * - hpq_id hR1 hR2 hpq hs3 hc1 hk1; omega
      have hL := hasC2Leaves_inc_C_split hC_le hC_diff hR2 hbase.toLeaves
      have hdim : Csz + (q - (k - T)) + s + k = d := by clear * - hd_eq hR1 hR2 hpq hpq_id hs3 hc1 hk1; omega
      have hp_fin : Csz + T = p := by clear * - hR1; omega
      have hq_fin : q - (k - T) + (k - T) = q := by clear * - hR2 hpq hpq_id hs3 hc1 hk1; omega
      rw [hdim, hp_fin, hq_fin, zero_add] at hL
      refine hfinish_leaves ?_ hL
      simp only [C_orig, Q_l, List.append_nil, ← Multiset.coe_add, Multiset.coe_replicate]
      calc Multiset.replicate (c + s) 3 + Multiset.replicate b 2 + Multiset.replicate k 3 +
            (Multiset.replicate s 3 + Multiset.replicate c 1)
          = (Multiset.replicate (c + s) 3 + Multiset.replicate k 3 + Multiset.replicate s 3) +
            Multiset.replicate b 2 + Multiset.replicate c 1 := by abel
        _ = Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add, show c + s + k + s = a by omega]
    · -- Rule 3: `T > k`, closed-form `(x3, x1, dlt)` with `3*x3 + 2*x1 = (T - k) + dlt`, `dlt ∈ {0, 1}`!
      set R := T - k
      have hR_pos : 1 ≤ R := by omega
      have h2R : 2 * R ≤ 3 * s + 2 * c - 1 := by omega
      have hex_tok : ∃ x3 x1 dlt : ℕ, x3 ≤ s ∧ x1 ≤ c ∧ 1 ≤ x3 + x1 ∧ x3 + x1 + 1 ≤ s + c ∧
          dlt ≤ 1 ∧ 3 * x3 + 2 * x1 = R + dlt := by
        by_cases hRs : R < 3 * s
        · set x3 := R / 3
          by_cases hr0 : R % 3 = 0
          · exact ⟨x3, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · by_cases hr1 : R % 3 = 1
            · exact ⟨x3, 1, 1, by omega, hc1, by omega, by omega, le_rfl, by omega⟩
            · exact ⟨x3, 1, 0, by omega, hc1, by omega, by omega, by omega, by omega⟩
        · set rem := R - 3 * (s - 1)
          exact ⟨s - 1, (rem + 1) / 2, rem % 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases hex_tok with ⟨x3, x1, dlt, hx3, hx1, hpos1, hlt_tot, hdlt, htok_eq⟩
      set kCp := k - dlt
      set P_l := List.replicate x3 3 ++ List.replicate x1 1
      set Q_l := List.replicate (s - x3) 3 ++ List.replicate (c - x1) 1
      have hbase : HasC2List ((p - kCp) + (q - (k - kCp)) + s) (p - kCp) (q - (k - kCp)) s C_shr P_l Q_l := by
        apply hasC2_of_CPQ_wt
        · intro h0; have := congrArg List.length h0; simp only [C_shr, List.length_append, List.length_replicate, List.length_nil] at this; omega
        · intro x hx; simp only [C_shr, List.mem_append, List.mem_replicate] at hx
          rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
        · intro x hx; simp only [P_l, List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · intro x hx; simp only [Q_l, List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        · intro _; by_cases h : 1 ≤ x3
          · exact ⟨3, by simp only [P_l, List.mem_append, List.mem_replicate]; left; exact ⟨by omega, trivial⟩, ⟨1, rfl⟩⟩
          · exact ⟨1, by simp only [P_l, List.mem_append, List.mem_replicate]; right; exact ⟨by omega, trivial⟩, ⟨0, rfl⟩⟩
        · intro _; by_cases h : 1 ≤ s - x3
          · exact ⟨3, by simp only [Q_l, List.mem_append, List.mem_replicate]; left; exact ⟨by omega, trivial⟩, ⟨1, rfl⟩⟩
          · exact ⟨1, by simp only [Q_l, List.mem_append, List.mem_replicate]; right; exact ⟨by omega, trivial⟩, ⟨0, rfl⟩⟩
        · simp only [P_l, C_shr, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
            List.length_append, List.length_replicate, smul_eq_mul]
          clear * - hR1 hR2 htok_eq hdlt hk1; omega
        · simp only [Q_l, C_shr, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
            List.length_append, List.length_replicate, smul_eq_mul]
          clear * - hpq_id hR1 hR2 htok_eq hdlt hk1 hx3 hx1 hs3 hc1; omega
        · have hpodd : (P_l.filter (fun x => decide (Odd x))).length = x3 + x1 := by
            simp only [P_l, List.filter_append, List.filter_replicate, h3odd, h1odd,
              ↓reduceIte, List.length_append, List.length_replicate]
          have hqodd : (Q_l.filter (fun x => decide (Odd x))).length = (s - x3) + (c - x1) := by
            simp only [Q_l, List.filter_append, List.filter_replicate, h3odd, h1odd,
              ↓reduceIte, List.length_append, List.length_replicate]
          rw [hC_odd, hpodd, hqodd]; clear * - hx3 hx1; omega
        · simp only [C_shr, P_l, Q_l, List.length_append, List.length_replicate]
          clear * - hpq_id hR1 hR2 hpq hdlt hk1 hx3 hx1 hs3 hc1; omega
        · simp only [C_shr, P_l, Q_l, List.sum_append, List.sum_replicate, smul_eq_mul]
          clear * - hpq_id hR1 hR2 hpq hdlt hk1 hx3 hx1 hs3 hc1; omega
      have hL := hasC2Leaves_inc_C_split hC_le hC_diff (by omega : kCp ≤ k) hbase.toLeaves
      have hdim : (p - kCp) + (q - (k - kCp)) + s + k = d := by clear * - hd_eq hR1 hR2 hpq hpq_id hdlt hk1 hs3 hc1; omega
      have hp_fin : (p - kCp) + kCp = p := by clear * - hR1 hR2 hdlt hk1; omega
      have hq_fin : (q - (k - kCp)) + (k - kCp) = q := by clear * - hR2 hpq hpq_id hdlt hk1 hs3 hc1; omega
      rw [hdim, hp_fin, hq_fin, zero_add] at hL
      refine hfinish_leaves ?_ hL
      simp only [C_orig, P_l, Q_l, ← Multiset.coe_add, Multiset.coe_replicate]
      calc Multiset.replicate (c + s) 3 + Multiset.replicate b 2 + Multiset.replicate k 3 +
            (Multiset.replicate x3 3 + Multiset.replicate x1 1) +
            (Multiset.replicate (s - x3) 3 + Multiset.replicate (c - x1) 1)
          = (Multiset.replicate (c + s) 3 + Multiset.replicate k 3 +
              Multiset.replicate x3 3 + Multiset.replicate (s - x3) 3) +
            Multiset.replicate b 2 +
            (Multiset.replicate x1 1 + Multiset.replicate (c - x1) 1) := by abel
        _ = Multiset.replicate a 3 + Multiset.replicate b 2 + Multiset.replicate c 1 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
              ← Multiset.replicate_add, show c + s + k + x3 + (s - x3) = a by clear * - ha_eq hx3; omega,
              show x1 + (c - x1) = c by clear * - hx1; omega]

/-- Helper: shrink `Y2` (all `≥ 2`) by `k` down to `(E_orig, E_shr, O_orig, O_shr)` keeping all
    elements `≥ 2`, `Even (O_shr.length + n1)`, and EITHER `O_orig = O_shr` (with an element `≥ 4`
    in `E_shr` or `≥ 5` in `O_shr`) OR `O_shr.length ≤ 1`. -/
private lemma shrink_w2_ge4 {Y2 : List ℕ} {n1 k s : ℕ}
    (hY2 : ∀ x ∈ Y2, 2 ≤ x) (hn1 : 1 ≤ n1) (hk1 : 1 ≤ k) (hs3 : 3 ≤ s)
    (hsum : Y2.sum + n1 = 2 * (Y2.length + n1) + 2 * s + k)
    (hge4 : ∃ x ∈ Y2, 4 ≤ x) :
    ∃ E_orig E_shr O_orig O_shr : List ℕ,
      (E_orig ++ O_orig).Perm Y2 ∧
      List.Forall₂ (· ≤ ·) E_shr E_orig ∧
      List.Forall₂ (· ≤ ·) O_shr O_orig ∧
      (∀ x ∈ E_shr, Even x ∧ 2 ≤ x) ∧
      (∀ x ∈ O_shr, Odd x ∧ 3 ≤ x) ∧
      Even (O_shr.length + n1) ∧
      (E_orig.sum - E_shr.sum) + (O_orig.sum - O_shr.sum) = k ∧
      ((O_orig = O_shr ∧ ((∃ x ∈ E_shr, 4 ≤ x) ∨ (∃ x ∈ O_shr, 5 ≤ x))) ∨ O_shr.length ≤ 1) := by
  set O3 := Y2.filter (fun x => decide (Odd x))
  set E2 := Y2.filter (fun x => decide (Even x))
  have hperm_OE : (E2 ++ O3).Perm Y2 :=
    (List.perm_append_comm.trans (list_perm_partition_odd_even Y2).symm)
  have hO3_prop : ∀ x ∈ O3, Odd x ∧ 3 ≤ x := fun x hx => by
    have h1 := List.mem_filter.mp hx
    have hodd : Odd x := of_decide_eq_true h1.2
    have h2 := hY2 x h1.1
    rcases hodd with ⟨t, rfl⟩; exact ⟨⟨t, rfl⟩, by omega⟩
  have hE2_prop : ∀ x ∈ E2, Even x ∧ 2 ≤ x := fun x hx => by
    have h1 := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true h1.2, hY2 x h1.1⟩
  have hsum_OE : E2.sum + O3.sum = Y2.sum := by
    rw [← List.sum_append]; exact hperm_OE.sum_eq
  have hlen_OE : E2.length + O3.length = Y2.length := by
    rw [← List.length_append]; exact hperm_OE.length_eq
  have hpar_k : (O3.length + n1) % 2 = k % 2 := by
    have hev_E2 : Even E2.sum := by
      have := list_sum_eq_wt_even hE2_prop
      exact ⟨E2.length + (E2.map (fun x => (x - 1) / 2)).sum, by omega⟩
    have hodd_O3 : O3.sum % 2 = O3.length % 2 := by
      have := list_sum_eq_wt_odd (fun x hx => (hO3_prop x hx).1); omega
    rcases hev_E2 with ⟨t, ht⟩; omega
  by_cases hk_le : k ≤ O3.length
  · -- Case A (`k ≤ |O3|`): shrink the `k` elements of `O3.take k` by `1`!
    set O_sh := O3.take k
    set O_kp := O3.drop k
    have hO_sh_len : O_sh.length = k := by simp [O_sh, hk_le]
    set E_orig := E2 ++ O_sh
    set E_shr := E2 ++ O_sh.map (fun x => x - 1)
    have hperm : (E_orig ++ O_kp).Perm Y2 := by
      have : E_orig ++ O_kp = E2 ++ O3 := by simp [E_orig, O_sh, O_kp, List.append_assoc]
      rw [this]; exact hperm_OE
    have hE_le : List.Forall₂ (· ≤ ·) E_shr E_orig :=
      forall₂_append (forall₂_le_refl _) (forall₂_le_map_sub_one _)
    have hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hE2_prop x h1
      · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
        rcases hO3_prop y (List.mem_of_mem_take hy) with ⟨⟨t, rfl⟩, h3⟩
        exact ⟨⟨t, by omega⟩, by omega⟩
    have hO_kp_prop : ∀ x ∈ O_kp, Odd x ∧ 3 ≤ x := fun x hx => hO3_prop x (List.mem_of_mem_drop hx)
    have hO_sh_diff : O_sh.sum - (O_sh.map (fun x => x - 1)).sum = k := by
      have hmap := list_map_sub_one_sum (L := O_sh) (fun x hx => by have := (hO3_prop x (List.mem_of_mem_take hx)).2; omega)
      omega
    have hwitness : (∃ x ∈ E_shr, 4 ≤ x) ∨ (∃ x ∈ O_kp, 5 ≤ x) := by
      rcases hge4 with ⟨x, hxY, hx4⟩
      have hxEO : x ∈ E2 ++ O3 := hperm_OE.symm.subset hxY
      rcases List.mem_append.mp hxEO with hxE | hxO
      · exact Or.inl ⟨x, List.mem_append.mpr (Or.inl hxE), hx4⟩
      · have hx5 : 5 ≤ x := by rcases (hO3_prop x hxO).1 with ⟨t, rfl⟩; omega
        have hxO' : x ∈ O_sh ++ O_kp := by simpa [O_sh, O_kp] using hxO
        rcases List.mem_append.mp hxO' with h1 | h2
        · exact Or.inl ⟨x - 1, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x, h1, rfl⟩)), by omega⟩
        · exact Or.inr ⟨x, h2, hx5⟩
    refine ⟨E_orig, E_shr, O_kp, O_kp, hperm, hE_le, forall₂_le_refl _, hE_ev, hO_kp_prop, ?_, ?_,
      Or.inl ⟨rfl, hwitness⟩⟩
    · have hlen_kp : O_kp.length = O3.length - k := by simp [O_kp]
      rw [Nat.even_iff]; omega
    · simp only [E_orig, E_shr, List.sum_append, Nat.add_sub_add_left, Nat.sub_self, add_zero]
      exact hO_sh_diff
  · -- Case B (`O3.length < k`): make all `Y2` even (if `Even n1`), or keep 1 odd `≥ 3` (if `Odd n1`)!
    by_cases hn1_ev : Even n1
    · set rem := k - O3.length
      have hrem_ev : Even rem := by rcases hn1_ev with ⟨t, rfl⟩; rw [Nat.even_iff]; omega
      set E_orig := E2 ++ O3
      set E_mid := E2 ++ O3.map (fun x => x - 1)
      have hE_mid_ev : ∀ x ∈ E_mid, Even x ∧ 2 ≤ x := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hE2_prop x h1
        · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
          rcases hO3_prop y hy with ⟨⟨t, rfl⟩, h3⟩; exact ⟨⟨t, by omega⟩, by omega⟩
      have hO3_map : (O3.map (fun x => x - 1)).sum + O3.length = O3.sum :=
        list_map_sub_one_sum (fun x hx => by have := (hO3_prop x hx).2; omega)
      have hE_mid_sum : E_mid.sum = Y2.sum - O3.length := by
        simp only [E_mid, List.sum_append]; omega
      have hE_mid_len : E_mid.length = Y2.length := by
        simp only [E_mid, List.length_append, List.length_map]; omega
      rcases list_shrink_even E_mid hE_mid_ev rem hrem_ev (by omega) with
        ⟨E_shr, hshr_le, hshr_ev, hshr_diff, _⟩
      have hshr_sum_le : E_shr.sum ≤ E_mid.sum := forall₂_sum_le hshr_le
      refine ⟨E_orig, E_shr, [], [], by simpa [E_orig] using hperm_OE,
        forall₂_le_trans hshr_le (forall₂_append (forall₂_le_refl _) (forall₂_le_map_sub_one _)),
        List.Forall₂.nil, hshr_ev, fun _ hx => by simp at hx, by simpa using hn1_ev, ?_, Or.inr (by simp)⟩
      have hE_orig_sum : E_orig.sum = Y2.sum := by simp only [E_orig, List.sum_append]; exact hsum_OE
      simp only [List.sum_nil, Nat.sub_zero, add_zero]; omega
    · -- `Odd n1`: keep 1 odd `≥ 3` (`u_orig → u_shr`) and make all other elements of `Y2` even `≥ 2`!
      have hn1_odd : n1 % 2 = 1 := by rw [Nat.even_iff] at hn1_ev; omega
      by_cases hO3_ne : O3 ≠ []
      · rcases List.exists_cons_of_ne_nil hO3_ne with ⟨u0, O3_tl, hO3_eq⟩
        have hu0 : Odd u0 ∧ 3 ≤ u0 := hO3_prop u0 (by rw [hO3_eq]; exact List.mem_cons_self)
        have hO3tl : ∀ x ∈ O3_tl, Odd x ∧ 3 ≤ x := fun x hx =>
          hO3_prop x (by rw [hO3_eq]; exact List.mem_cons_of_mem _ hx)
        have hO3_len_eq : O3.length = O3_tl.length + 1 := by rw [hO3_eq]; simp
        have hO3_sum_eq : O3.sum = u0 + O3_tl.sum := by rw [hO3_eq]; simp
        set rem := k - O3_tl.length
        have hrem_ev : Even rem := by rw [Nat.even_iff]; omega
        set E_orig := E2 ++ O3_tl
        set E_mid := E2 ++ O3_tl.map (fun x => x - 1)
        have hE_mid_ev : ∀ x ∈ E_mid, Even x ∧ 2 ≤ x := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hE2_prop x h1
          · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
            rcases hO3tl y hy with ⟨⟨t, rfl⟩, h3⟩; exact ⟨⟨t, by omega⟩, by omega⟩
        have hO3tl_map : (O3_tl.map (fun x => x - 1)).sum + O3_tl.length = O3_tl.sum :=
          list_map_sub_one_sum (fun x hx => by have := (hO3tl x hx).2; omega)
        -- Shrink `(u0 - 1) :: E_mid` (all even `≥ 2`!) by `rem` (keeping `u0 - 1 ≥ 2`, so `(u0_shr + 1)` is odd `≥ 3`!)
        have hu0m1_ev : Even (u0 - 1) ∧ 2 ≤ u0 - 1 := by rcases hu0 with ⟨⟨t, rfl⟩, h3⟩; exact ⟨⟨t, by omega⟩, by omega⟩
        have hall_ev : ∀ x ∈ (u0 - 1) :: E_mid, Even x ∧ 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'; exact hu0m1_ev; exact hE_mid_ev x hx'
        have hsum_all : ((u0 - 1) :: E_mid).sum = Y2.sum - O3.length := by
          simp only [E_mid, List.sum_cons, List.sum_append]; omega
        have hlen_all : ((u0 - 1) :: E_mid).length = Y2.length := by
          simp only [E_mid, List.length_cons, List.length_append, List.length_map]; omega
        rcases list_shrink_even ((u0 - 1) :: E_mid) hall_ev rem hrem_ev
            (by clear * - hsum_all hlen_all hO3_len_eq hsum hn1 hs3 hk_le; omega) with
          ⟨S_all, hS_le, hS_ev, hS_diff, _⟩
        rcases S_all with _ | ⟨u_ev, E_shr⟩
        · cases hS_le
        · rcases List.forall₂_cons.mp hS_le with ⟨hu_le, hE_le⟩
          have hu_ev_p := hS_ev u_ev List.mem_cons_self
          have hE_shr_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x := fun x hx => hS_ev x (List.mem_cons_of_mem _ hx)
          have hE_sum_le : E_shr.sum ≤ E_mid.sum := forall₂_sum_le hE_le
          have hperm : (E_orig ++ [u0]).Perm Y2 := by
            have h1 : (E_orig ++ [u0]).Perm (E2 ++ (u0 :: O3_tl)) := by
              simp only [E_orig, List.append_assoc]
              exact List.Perm.append_left E2 (List.perm_append_singleton u0 O3_tl)
            rw [← hO3_eq] at h1; exact h1.trans hperm_OE
          refine ⟨E_orig, E_shr, [u0], [u_ev + 1], hperm,
            forall₂_le_trans hE_le (forall₂_append (forall₂_le_refl _) (forall₂_le_map_sub_one _)),
            List.Forall₂.cons (by omega) List.Forall₂.nil, hE_shr_ev,
            fun x hx => by simp at hx; subst hx; rcases hu_ev_p with ⟨⟨t, rfl⟩, h2⟩; exact ⟨⟨t, by omega⟩, by omega⟩,
            by rw [Nat.even_iff]; simp; omega, ?_, Or.inr (by simp)⟩
          have hE_mid_orig : E_mid.sum + O3_tl.length = E_orig.sum := by
            simp only [E_orig, E_mid, List.sum_append]; omega
          simp only [List.sum_cons, List.sum_nil, add_zero] at hS_diff ⊢
          clear * - hS_diff hE_mid_orig hE_sum_le hu_le hu0 hO3_len_eq hk_le; omega
      · -- `O3 = []`, so ALL of `Y2` is even `≥ 2`, and `hge4` gives `e0 ∈ E2` with `4 ≤ e0`!
        have hO3_nil : O3 = [] := by push Not at hO3_ne; exact hO3_ne
        rcases hge4 with ⟨e0, he0Y, he0_4⟩
        have he0E : e0 ∈ E2 := by
          have := hperm_OE.symm.subset he0Y; rw [hO3_nil, List.append_nil] at this; exact this
        rcases list_perm_cons_of_mem he0E with ⟨E2_tl, hE2_perm⟩
        have hE2_tl_ev : ∀ x ∈ E2_tl, Even x ∧ 2 ≤ x := fun x hx =>
          hE2_prop x (hE2_perm.symm.subset (List.mem_cons_of_mem _ hx))
        have he0_ev : Even e0 := (hE2_prop e0 he0E).1
        -- Shrink `(e0 - 2) :: E2_tl` (all even `≥ 2`!) by `k - 1` (even!), then add `+1` back to `e0_ev`!
        set rem := k - 1
        have hrem_ev : Even rem := by
          have : O3.length = 0 := by simp [hO3_nil]
          rw [Nat.even_iff]; omega
        have hall_ev : ∀ x ∈ (e0 - 2) :: E2_tl, Even x ∧ 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases he0_ev with ⟨t, rfl⟩; exact ⟨⟨t - 1, by omega⟩, by omega⟩
          · exact hE2_tl_ev x hx'
        have hY2_eq_E2 : E2.Perm Y2 := by simpa [hO3_nil] using hperm_OE
        have hE2_sum : e0 + E2_tl.sum = Y2.sum := by
          rw [← List.sum_cons]; exact (hE2_perm.symm.trans hY2_eq_E2).sum_eq
        have hE2_len : E2_tl.length + 1 = Y2.length := by
          have := (hE2_perm.symm.trans hY2_eq_E2).length_eq; simp at this; omega
        rcases list_shrink_even ((e0 - 2) :: E2_tl) hall_ev rem hrem_ev
            (by simp only [List.sum_cons, List.length_cons]; omega) with
          ⟨S_all, hS_le, hS_ev, hS_diff, _⟩
        rcases S_all with _ | ⟨e_ev, E_shr⟩
        · cases hS_le
        · rcases List.forall₂_cons.mp hS_le with ⟨he_le, hE_le⟩
          have he_ev_p := hS_ev e_ev List.mem_cons_self
          have hE_shr_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x := fun x hx => hS_ev x (List.mem_cons_of_mem _ hx)
          have hE_sum_le : E_shr.sum ≤ E2_tl.sum := forall₂_sum_le hE_le
          have hperm : (E2_tl ++ [e0]).Perm Y2 :=
            (List.perm_append_singleton e0 E2_tl).trans (hE2_perm.symm.trans hY2_eq_E2)
          refine ⟨E2_tl, E_shr, [e0], [e_ev + 1], hperm, hE_le,
            List.Forall₂.cons (by omega) List.Forall₂.nil, hE_shr_ev,
            fun x hx => by simp at hx; subst hx; rcases he_ev_p with ⟨⟨t, rfl⟩, h2⟩; exact ⟨⟨t, by omega⟩, by omega⟩,
            by rw [Nat.even_iff]; simp; omega, ?_, Or.inr (by simp)⟩
          simp only [List.sum_cons, List.sum_nil, add_zero] at hS_diff ⊢
          omega

/-- Build `(pool_orig, pool_shr, L)` for `realizable_w2_ge4` from `shrink_w2_ge4`. -/
private lemma decomp_w2_ge4 {d s k : ℕ} {C : Multiset ℕ}
    (hs3 : 3 ≤ s) (hk1 : 1 ≤ k) (hC_pos : ∀ x ∈ C, 1 ≤ x) (hC1 : 1 ∈ C)
    (hC_sum : C.sum = d) (hd_id : d = 2 * C.card + 2 * s + k)
    (hC_ge4 : ∃ x ∈ C, 4 ≤ x) :
    ∃ (pool_orig pool_shr L : List ℕ),
      ((pool_orig ++ L : List ℕ) : Multiset ℕ) = C ∧
      List.Forall₂ (· ≤ ·) pool_shr pool_orig ∧
      pool_orig.sum - pool_shr.sum = k ∧
      (∀ x ∈ pool_shr, 2 ≤ x) ∧
      (∃ x ∈ pool_shr, 3 ≤ x) ∧
      (∀ x ∈ L, Odd x ∧ 1 ≤ x) ∧
      L.Pairwise (· ≤ ·) ∧
      1 ∈ L ∧
      (pool_shr.filter (fun x => decide (Odd x))).length ≤ L.length ∧
      ((∀ x ∈ L, x = 1) ∨
       ((L.map (fun x => (x - 1) / 2)).sum + 1 ≤ s ∧
        ∀ x ∈ L, L.length * ((x - 1) / 2 - 1) ≤ s - (L.map (fun y => (y - 1) / 2)).sum)) := by
  set n1 := C.count 1
  have hn1 : 1 ≤ n1 := Multiset.count_pos.mpr hC1
  set C2m := C.filter (2 ≤ ·)
  have hC_split : C = Multiset.replicate n1 1 + C2m := by
    have h1 : C = C.filter (· < 2) + C.filter (2 ≤ ·) := (Multiset.filter_add_not (· < 2) C).symm.trans (by
      congr 1; exact Multiset.filter_congr fun x _ => by omega)
    have hlt2 : C.filter (· < 2) = Multiset.replicate n1 1 := by
      have hall1 : ∀ x ∈ C.filter (· < 2), x = 1 := fun x hx => by
        rcases Multiset.mem_filter.mp hx with ⟨hxC, hlt⟩; have := hC_pos x hxC; omega
      have hcnt : (C.filter (· < 2)).card = n1 := by
        simp only [n1, Multiset.count_eq_card_filter_eq]
        congr 1; exact Multiset.filter_congr fun x hx => by have := hC_pos x hx; omega
      rw [← hcnt]; exact multiset_eq_replicate_of_all_eq hall1
    rw [h1, hlt2]
  set Y2 := C2m.toList
  have hY2_coe : (Y2 : Multiset ℕ) = C2m := Multiset.coe_toList C2m
  have hY2_ge2 : ∀ x ∈ Y2, 2 ≤ x := fun x hx => by
    have : x ∈ C2m := by rw [← hY2_coe]; exact Multiset.mem_coe.mpr hx
    exact (Multiset.mem_filter.mp this).2
  have hY2_len : Y2.length + n1 = C.card := by
    have := congrArg Multiset.card hC_split; simp [← hY2_coe] at this; omega
  have hY2_sum : Y2.sum + n1 = 2 * (Y2.length + n1) + 2 * s + k := by
    have := congrArg Multiset.sum hC_split
    rw [hC_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, ← hY2_coe, Multiset.sum_coe] at this
    omega
  have hY2_ge4 : ∃ x ∈ Y2, 4 ≤ x := by
    rcases hC_ge4 with ⟨x, hxC, hx4⟩
    exact ⟨x, Multiset.mem_coe.mp (by rw [hY2_coe]; exact Multiset.mem_filter.mpr ⟨hxC, by omega⟩), hx4⟩
  rcases shrink_w2_ge4 hY2_ge2 hn1 hk1 hs3 hY2_sum hY2_ge4 with
    ⟨E_orig, E_shr, O_orig, O_shr, hEO_perm, hE_le, hO_le, hE_ev, hO_odd, hodd_ev, hdiff_k, hcaseAB⟩
  have hE_len : E_shr.length = E_orig.length := hE_le.length_eq
  have hO_len : O_shr.length = O_orig.length := hO_le.length_eq
  have hE_sum_le : E_shr.sum ≤ E_orig.sum := forall₂_sum_le hE_le
  have hO_sum_le : O_shr.sum ≤ O_orig.sum := forall₂_sum_le hO_le
  have htot_len : E_shr.length + O_shr.length + n1 = C.card := by
    have := hEO_perm.length_eq; rw [List.length_append] at this; omega
  have htot_sum : E_shr.sum + O_shr.sum + n1 = 2 * C.card + 2 * s := by
    have hEO_sum : E_orig.sum + O_orig.sum = Y2.sum := by rw [← List.sum_append]; exact hEO_perm.sum_eq
    clear * - hEO_sum hY2_sum hY2_len hdiff_k hE_sum_le hO_sum_le; omega
  rcases hcaseAB with ⟨hO_eq, hwit⟩ | hO_le1
  · -- Case A: `O_orig = O_shr`, sort `O_shr ++ replicate n1 1` ascending into `odd_s`!
    set odd_m : Multiset ℕ := (O_shr : Multiset ℕ) + Multiset.replicate n1 1
    set odd_s : List ℕ := odd_m.sort (· ≤ ·)
    have hodd_coe : (odd_s : Multiset ℕ) = odd_m := odd_m.sort_eq (· ≤ ·)
    have hodd_sort : odd_s.Pairwise (· ≤ ·) := Multiset.pairwise_sort odd_m (· ≤ ·)
    have hodd_len : odd_s.length = O_shr.length + n1 := by
      have := congrArg Multiset.card hodd_coe; simp [odd_m] at this; exact this
    have hodd_sum : odd_s.sum = O_shr.sum + n1 := by
      have := congrArg Multiset.sum hodd_coe; simp [odd_m] at this; exact this
    have hodd_prop : ∀ x ∈ odd_s, Odd x ∧ 1 ≤ x := fun x hx => by
      have hm : x ∈ odd_m := by rw [← hodd_coe]; exact Multiset.mem_coe.mpr hx
      rcases Multiset.mem_add.mp hm with h1 | h2
      · have := hO_odd x (Multiset.mem_coe.mp h1); exact ⟨this.1, by omega⟩
      · rcases Multiset.mem_replicate.mp h2 with ⟨_, rfl⟩; exact ⟨⟨0, rfl⟩, le_rfl⟩
    have h1_in_odds : 1 ∈ odd_s := Multiset.mem_coe.mp (by
      rw [hodd_coe]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    set M := odd_s.length / 2
    have h2M : 2 * M = odd_s.length := by rcases hodd_ev with ⟨t, ht⟩; omega
    have hM1 : 1 ≤ M := by omega
    set Os_lo := odd_s.take M
    set Os_hi := odd_s.drop M
    have hOs_lo_len : Os_lo.length = M := by simp [Os_lo]; omega
    have hOs_hi_len : Os_hi.length = M := by simp [Os_hi]; omega
    have hOs_append : Os_lo ++ Os_hi = odd_s := List.take_append_drop M odd_s
    have h1_in_lo : 1 ∈ Os_lo := by
      have h0_eq : odd_s[0]'(by omega) = 1 := by
        have hle := List.pairwise_iff_getElem.mp hodd_sort
        rcases List.getElem_of_mem h1_in_odds with ⟨i, hi, hi1⟩
        have h1 := (hodd_prop (odd_s[0]'(by omega)) (List.getElem_mem (by omega))).2
        by_cases hi0 : i = 0
        · subst hi0; exact hi1
        · have := hle 0 i (by omega) hi (by omega); omega
      have : Os_lo[0]'(by omega) = 1 := by simp [Os_lo, h0_eq]
      exact this ▸ List.getElem_mem (by omega)
    by_cases hhi1 : ∃ x ∈ Os_hi, x = 1
    · -- `1 ∈ Os_hi` ⇒ EVERY element of `Os_lo` is `1` (`L` = `Os_lo ++ (Os_hi.filter (= 1))` = ALL `1`s!!)!
      have hall1_lo : ∀ x ∈ Os_lo, x = 1 := fun x hx => by
        rcases hhi1 with ⟨y, hy, rfl⟩
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hy with ⟨j, hj, hj1⟩
        have hi' : i < odd_s.length := by simp [Os_lo] at hi; omega
        have hrel := List.pairwise_iff_getElem.mp hodd_sort i (M + j) hi' (by simp [Os_hi] at hj; omega) (by simp [Os_lo] at hi; omega)
        have hget_lo : Os_lo[i] = odd_s[i] := List.getElem_take
        have hget_hi : Os_hi[j] = odd_s[M + j] := List.getElem_drop
        have hpos := (hodd_prop odd_s[i] (List.getElem_mem hi')).2
        rw [hget_lo]; rw [hget_hi] at hj1; omega
      set big_o := Os_hi.filter (fun x => decide (3 ≤ x))
      set rem_o := Os_hi.filter (fun x => decide (x < 3))
      have hall1_rem : ∀ x ∈ rem_o, x = 1 := fun x hx => by
        rcases List.mem_filter.mp hx with ⟨hxH, hlt⟩
        have hlt' : x < 3 := of_decide_eq_true hlt
        rcases (hodd_prop x (List.mem_of_mem_drop hxH)).1 with ⟨t, rfl⟩; omega
      set pool_orig := E_orig ++ big_o
      set pool_shr := E_shr ++ big_o
      set L := Os_lo ++ rem_o
      have hL_all1 : ∀ x ∈ L, x = 1 := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; exact hall1_lo x h1; exact hall1_rem x h2
      have hperm_hi : (big_o ++ rem_o).Perm Os_hi :=
        list_perm_filter_split (fun x => decide (3 ≤ x)) (fun x => decide (x < 3))
          (fun x => by by_cases hx : 3 ≤ x <;> simp [hx, show x < 3 ↔ ¬ 3 ≤ x by omega]) Os_hi
      have hbigL_perm : (big_o ++ L).Perm odd_s := by
        have ha : (big_o ++ L).Perm (Os_lo ++ (big_o ++ rem_o)) := by
          rw [show big_o ++ L = (big_o ++ Os_lo) ++ rem_o by simp [L, List.append_assoc]]
          exact (List.Perm.append_right rem_o List.perm_append_comm).trans (by simp [List.append_assoc])
        exact ha.trans ((List.Perm.append_left Os_lo hperm_hi).trans (by rw [hOs_append]))
      have hpool_C : ((pool_orig ++ L : List ℕ) : Multiset ℕ) = C := by
        calc ((pool_orig ++ L : List ℕ) : Multiset ℕ)
            = (E_orig : Multiset ℕ) + ((big_o ++ L : List ℕ) : Multiset ℕ) := by
              simp only [pool_orig, List.append_assoc, ← Multiset.coe_add]
          _ = (E_orig : Multiset ℕ) + odd_m := by rw [Multiset.coe_eq_coe.mpr hbigL_perm, hodd_coe]
          _ = Multiset.replicate n1 1 + ((E_orig ++ O_orig : List ℕ) : Multiset ℕ) := by
              simp only [odd_m, hO_eq, ← Multiset.coe_add]; abel
          _ = Multiset.replicate n1 1 + C2m := by rw [Multiset.coe_eq_coe.mpr hEO_perm, hY2_coe]
          _ = C := hC_split.symm
      have hpool_ge3 : ∃ x ∈ pool_shr, 3 ≤ x := by
        by_contra hno; push Not at hno
        have hE_le2 : E_shr.sum ≤ 2 * E_shr.length := by
          have := list_sum_le_length_mul (L := E_shr) (a := 2) (fun x hx => by have := hno x (List.mem_append.mpr (Or.inl hx)); omega)
          omega
        have hbig_nil : big_o = [] := by
          by_contra hne; rcases List.exists_mem_of_ne_nil big_o hne with ⟨x, hx⟩
          have h3 : 3 ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
          have := hno x (List.mem_append.mpr (Or.inr hx)); omega
        have hL_sum : L.sum = L.length := by
          have h1 := list_sum_le_length_mul (L := L) (a := 1) (fun x hx => by rw [hL_all1 x hx])
          have h2 := list_length_mul_le_sum (L := L) (a := 1) (fun x hx => by rw [hL_all1 x hx])
          omega
        have hsum_eq : E_shr.sum + big_o.sum + L.sum = 2 * C.card + 2 * s := by
          have hs1 := hbigL_perm.sum_eq; rw [List.sum_append, hodd_sum] at hs1
          clear * - hs1 htot_sum; omega
        have hlen_eq : E_shr.length + big_o.length + L.length = C.card := by
          have hl1 := hbigL_perm.length_eq; rw [List.length_append, hodd_len] at hl1
          clear * - hl1 htot_len; omega
        rw [hbig_nil] at hsum_eq hlen_eq
        simp only [List.sum_nil, List.length_nil, add_zero] at hsum_eq hlen_eq
        clear * - hE_le2 hL_sum hsum_eq hlen_eq hs3; omega
      have hpool_odd : (pool_shr.filter (fun x => decide (Odd x))).length ≤ L.length := by
        have hE_f : E_shr.filter (fun x => decide (Odd x)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq]
          exact Nat.not_odd_iff_even.mpr (hE_ev x hx).1
        have hbig_le : big_o.length ≤ Os_hi.length := List.length_filter_le _ _
        have hL_ge : M ≤ L.length := by simp [L, hOs_lo_len]
        simp only [pool_shr, List.filter_append, hE_f, List.nil_append]
        exact le_trans (List.length_filter_le _ _) (le_trans hbig_le (by omega))
      refine ⟨pool_orig, pool_shr, L, hpool_C, forall₂_append hE_le (forall₂_le_refl _),
        by simp only [pool_orig, pool_shr, List.sum_append, Nat.add_sub_add_right]
           rw [hO_eq, Nat.sub_self, add_zero] at hdiff_k; exact hdiff_k,
        fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact (hE_ev x h1).2
          · have := of_decide_eq_true (List.mem_filter.mp h2).2; omega,
        hpool_ge3, fun x hx => by rw [hL_all1 x hx]; exact ⟨⟨0, rfl⟩, le_rfl⟩,
        List.pairwise_iff_getElem.mpr (fun i j _ hj _ => by
          rw [hL_all1 L[i] (List.getElem_mem _), hL_all1 L[j] (List.getElem_mem hj)]),
        List.mem_append.mpr (Or.inl h1_in_lo), hpool_odd, Or.inl hL_all1⟩
    · -- `∀ x ∈ Os_hi, 3 ≤ x`: `pool_shr = E_shr ++ Os_hi`, `L = Os_lo`!
      push Not at hhi1
      have hOs_hi_ge3 : ∀ x ∈ Os_hi, 3 ≤ x := fun x hx => by
        have h1 := hhi1 x hx
        rcases (hodd_prop x (List.mem_of_mem_drop hx)).1 with ⟨t, rfl⟩; omega
      set pool_orig := E_orig ++ Os_hi
      set pool_shr := E_shr ++ Os_hi
      set L := Os_lo
      have hpool_C : ((pool_orig ++ L : List ℕ) : Multiset ℕ) = C := by
        have h1 : (Os_hi ++ L).Perm odd_s := List.perm_append_comm.trans (by rw [hOs_append])
        calc ((pool_orig ++ L : List ℕ) : Multiset ℕ)
            = (E_orig : Multiset ℕ) + ((Os_hi ++ L : List ℕ) : Multiset ℕ) := by
              simp only [pool_orig, List.append_assoc, ← Multiset.coe_add]
          _ = (E_orig : Multiset ℕ) + odd_m := by rw [Multiset.coe_eq_coe.mpr h1, hodd_coe]
          _ = Multiset.replicate n1 1 + ((E_orig ++ O_orig : List ℕ) : Multiset ℕ) := by
              simp only [odd_m, hO_eq, ← Multiset.coe_add]; abel
          _ = Multiset.replicate n1 1 + C2m := by rw [Multiset.coe_eq_coe.mpr hEO_perm, hY2_coe]
          _ = C := hC_split.symm
      -- Exact identity `s - wt(L) = wt(E_shr) + (wt(Os_hi) - M)`:
      have hE_wt := list_sum_eq_wt_even hE_ev
      have hodd_wt := list_sum_eq_wt_odd (fun x hx => (hodd_prop x hx).1)
      have hwt_split : (L.map (fun x => (x - 1) / 2)).sum + (Os_hi.map (fun x => (x - 1) / 2)).sum =
          (odd_s.map (fun x => (x - 1) / 2)).sum := list_map_sum_take_drop odd_s _ M
      have hs_wt_id : (E_shr.map (fun x => (x - 1) / 2)).sum + (Os_hi.map (fun x => (x - 1) / 2)).sum +
          (L.map (fun x => (x - 1) / 2)).sum = s + M := by omega
      have hhi_wt_geM : M ≤ (Os_hi.map (fun x => (x - 1) / 2)).sum := by
        have := list_map_wt_sum_ge (L := Os_hi) (m := 1) (fun x hx => by have := hOs_hi_ge3 x hx; omega)
        rw [hOs_hi_len, mul_one] at this; exact this
      have hs_minus_pos : (L.map (fun x => (x - 1) / 2)).sum + 1 ≤ s := by
        rcases hwit with ⟨x, hxE, hx4⟩ | ⟨x, hxO, hx5⟩
        · have hE_wt1 : 1 ≤ (E_shr.map (fun y => (y - 1) / 2)).sum := by
            have : (x - 1) / 2 ≤ (E_shr.map (fun y => (y - 1) / 2)).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨x, hxE, rfl⟩)
            omega
          omega
        · have hx_in_odds : x ∈ odd_s := Multiset.mem_coe.mp (by
            rw [hodd_coe]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hxO)))
          have hlast5 : 5 ≤ Os_hi[M - 1]'(by omega) := by
            rcases List.getElem_of_mem hx_in_odds with ⟨i, hi, rfl⟩
            have hrel : odd_s[i] ≤ odd_s[odd_s.length - 1]'(by omega) :=
              list_getElem_mono_of_pairwise hodd_sort (by omega) (by omega)
            have hget : Os_hi[M - 1]'(by omega) = odd_s[odd_s.length - 1]'(by omega) := by
              simp only [Os_hi, List.getElem_drop]; congr 1; omega
            omega
          have hhi_wt_ge : M + 1 ≤ (Os_hi.map (fun y => (y - 1) / 2)).sum := by
            rcases list_perm_cons_of_mem (List.getElem_mem (show M - 1 < Os_hi.length by omega)) with ⟨rest, hpr⟩
            have hrest_ge : rest.length ≤ (rest.map (fun y => (y - 1) / 2)).sum := by
              have := list_map_wt_sum_ge (L := rest) (m := 1) (fun y hy => by
                have := hOs_hi_ge3 y (hpr.symm.subset (List.mem_cons_of_mem _ hy)); omega)
              omega
            have hsum_p := (hpr.map (fun y => (y - 1) / 2)).sum_eq
            have hlen_p := hpr.length_eq
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_p hlen_p
            omega
          omega
      have hM_bound : ∀ x ∈ L, L.length * ((x - 1) / 2 - 1) ≤ s - (L.map (fun y => (y - 1) / 2)).sum := by
        intro x hxL
        have hle_hi : ∀ y ∈ Os_hi, x ≤ y := fun y hy => by
          rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
          rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
          have h1 : Os_lo[i] = odd_s[i] := List.getElem_take
          have h2 : Os_hi[j] = odd_s[M + j] := List.getElem_drop
          rw [h1, h2]
          exact list_getElem_mono_of_pairwise hodd_sort
            (by simp only [L, hOs_lo_len] at hi; omega)
            (by rw [hOs_hi_len] at hj; omega)
        have hwt_hi : M * ((x - 1) / 2) ≤ (Os_hi.map (fun y => (y - 1) / 2)).sum := by
          have := list_map_wt_sum_ge (L := Os_hi) (m := (x - 1) / 2) (fun y hy => by have := hle_hi y hy; omega)
          rwa [hOs_hi_len] at this
        rw [hOs_lo_len]
        by_cases hx2 : (x - 1) / 2 ≤ 1
        · rw [show (x - 1) / 2 - 1 = 0 by omega, mul_zero]; exact Nat.zero_le _
        · have : M * ((x - 1) / 2 - 1) + M = M * ((x - 1) / 2) := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, show (x - 1) / 2 - 1 + 1 = (x - 1) / 2 by omega]
          omega
      have hpool_odd : (pool_shr.filter (fun x => decide (Odd x))).length ≤ L.length := by
        have hE_f : E_shr.filter (fun x => decide (Odd x)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq]
          exact Nat.not_odd_iff_even.mpr (hE_ev x hx).1
        simp only [pool_shr, List.filter_append, hE_f, List.nil_append]
        exact le_trans (List.length_filter_le _ _) (by rw [hOs_hi_len, hOs_lo_len])
      refine ⟨pool_orig, pool_shr, L, hpool_C, forall₂_append hE_le (forall₂_le_refl _),
        by simp only [pool_orig, pool_shr, List.sum_append, Nat.add_sub_add_right]
           rw [hO_eq, Nat.sub_self, add_zero] at hdiff_k; exact hdiff_k,
        fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact (hE_ev x h1).2
          · have := hOs_hi_ge3 x h2; omega,
        ⟨Os_hi[0]'(by omega), List.mem_append.mpr (Or.inr (List.getElem_mem (by omega))),
          hOs_hi_ge3 _ (List.getElem_mem (by omega))⟩,
        fun x hx => hodd_prop x (List.mem_of_mem_take hx),
        hodd_sort.sublist (List.take_sublist M odd_s),
        h1_in_lo, hpool_odd, Or.inr ⟨hs_minus_pos, hM_bound⟩⟩
  · -- Case B: `O_shr.length ≤ 1`: `pool_shr = E_shr ++ O_shr`, `L = List.replicate n1 1` (all `1`s)!
    set pool_orig := E_orig ++ O_orig
    set pool_shr := E_shr ++ O_shr
    set L := List.replicate n1 1
    have hpool_C : ((pool_orig ++ L : List ℕ) : Multiset ℕ) = C := by
      calc ((pool_orig ++ L : List ℕ) : Multiset ℕ)
          = ((E_orig ++ O_orig : List ℕ) : Multiset ℕ) + Multiset.replicate n1 1 := by
            simp only [pool_orig, L, ← Multiset.coe_add, Multiset.coe_replicate]
        _ = C2m + Multiset.replicate n1 1 := by rw [Multiset.coe_eq_coe.mpr hEO_perm, hY2_coe]
        _ = C := by rw [add_comm, ← hC_split]
    have hpool_ge3 : ∃ x ∈ pool_shr, 3 ≤ x := by
      by_contra hno; push Not at hno
      have hle2 := list_sum_le_length_mul (L := pool_shr) (a := 2) (fun x hx => by have := hno x hx; omega)
      simp only [pool_shr, List.sum_append, List.length_append] at hle2; omega
    have hpool_odd : (pool_shr.filter (fun x => decide (Odd x))).length ≤ L.length := by
      have hE_f : E_shr.filter (fun x => decide (Odd x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq]
        exact Nat.not_odd_iff_even.mpr (hE_ev x hx).1
      simp only [pool_shr, L, List.filter_append, hE_f, List.nil_append, List.length_replicate]
      exact le_trans (List.length_filter_le _ _) (by omega)
    refine ⟨pool_orig, pool_shr, L, hpool_C, forall₂_append hE_le hO_le,
      by simp only [pool_orig, pool_shr, List.sum_append]; clear * - hdiff_k hE_sum_le hO_sum_le; omega,
      fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact (hE_ev x h1).2; exact le_trans (by omega) (hO_odd x h2).2,
      hpool_ge3, fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; exact ⟨⟨0, rfl⟩, le_rfl⟩,
      List.pairwise_iff_getElem.mpr (fun i j _ hj _ => by simp only [L, List.getElem_replicate, le_refl]),
      List.mem_replicate.mpr ⟨by omega, rfl⟩, hpool_odd,
      Or.inl (fun x hx => (List.mem_replicate.mp hx).2)⟩

/-- Subcase 4b (`w = 2 ∧ v ≥ 4`): 4-rule `HasC2Leaves` proof using `decomp_w2_ge4`,
    `hasC2_caseA_exact`, `hasC2_of_CPQ_wt`, and `prefix_wt_greedy`. -/
private lemma realizable_w2_ge4 {d p q s r k : ℕ} {C : Multiset ℕ}
    (hp3 : 3 ≤ p) (_hq5 : 5 ≤ q) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hk1 : 1 ≤ k)
    (hd_eq : p + q + s = d) (hr_eq : r = C.card + s)
    (hcard : (r + k) + C.card = p + q)
    (hC_pos : ∀ x ∈ C, 1 ≤ x) (hC1 : 1 ∈ C) (hC_sum : C.sum = d)
    (hC_ge4 : ∃ x ∈ C, 4 ≤ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate r 2 + Multiset.replicate k 1 ∧
      fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfinish : ∀ {C_orig P_l Q_orig : List ℕ},
      ((C_orig ++ P_l ++ Q_orig : List ℕ) : Multiset ℕ) = C →
      HasC2Leaves d p q s k C_orig P_l Q_orig →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate r 2 + Multiset.replicate k 1 ∧
        fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro C_orig P_l Q_orig hC_eq hL
    have hdr : (d - k) / 2 = r := by omega
    exact realizable_swap_bc (hL.toRealizable hC_eq (by rw [hdr]))
  rcases decomp_w2_ge4 hs3 hk1 hC_pos hC1 hC_sum (by omega) hC_ge4 with
    ⟨pool_orig, pool_shr, L, hpool_C, hpool_le, hpool_diff, hpool_ge2, hpool_ge3,
      hL_odd, hL_sort, h1_in_L, hpool_odd_le, hL_struct⟩
  have hpool_len_eq : pool_shr.length = pool_orig.length := hpool_le.length_eq
  have hpool_sum_le : pool_shr.sum ≤ pool_orig.sum := forall₂_sum_le hpool_le
  have hCL_len : pool_shr.length + L.length = C.card := by
    have := congrArg Multiset.card hpool_C; simp at this; omega
  have hCL_sum : pool_shr.sum + L.sum = 2 * C.card + 2 * s := by
    have := congrArg Multiset.sum hpool_C; simp [hC_sum] at this; omega
  have hL_odd_len : (L.filter (fun x => decide (Odd x))).length = L.length := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hL_odd x hx).1)]
  have hL_pos : 1 ≤ L.length := List.length_pos_of_mem h1_in_L
  -- Now run the 4 rules!
  by_cases hR1 : p ≤ pool_shr.length
  · -- Rule 1 (`p ≤ |pool_shr|`): move a `≥ 3` element to the head so `C_shr = pool_shr'.take p` has an element `≥ 3`!
    rcases hpool_ge3 with ⟨x3, hx3_mem, hx3_ge3⟩
    rcases List.getElem_of_mem hx3_mem with ⟨i0, hi0, hi0_eq⟩
    have hi0_orig : i0 < pool_orig.length := by omega
    set C_shr_all := pool_shr[i0] :: pool_shr.eraseIdx i0
    set C_orig_all := pool_orig[i0] :: pool_orig.eraseIdx i0
    have hperm_shr : C_shr_all.Perm pool_shr := list_perm_cons_eraseIdx hi0
    have hperm_orig : C_orig_all.Perm pool_orig := list_perm_cons_eraseIdx hi0_orig
    have hall_le : List.Forall₂ (· ≤ ·) C_shr_all C_orig_all :=
      List.Forall₂.cons (forall₂_getElem hpool_le hi0 hi0_orig) (forall₂_eraseIdx hpool_le i0)
    set C_shr := C_shr_all.take p
    set C_orig := C_orig_all.take p
    set Q_shr := C_shr_all.drop p ++ L
    set Q_orig := C_orig_all.drop p ++ L
    have hC_le : List.Forall₂ (· ≤ ·) C_shr C_orig := forall₂_take hall_le p
    have hQ_le : List.Forall₂ (· ≤ ·) Q_shr Q_orig := forall₂_append (forall₂_drop hall_le p) (forall₂_le_refl L)
    set kC := C_orig.sum - C_shr.sum
    set kQ := Q_orig.sum - Q_shr.sum
    have hkCQ : kC + kQ = k := by
      have h1 : C_shr.sum + (C_shr_all.drop p).sum = pool_shr.sum := by
        rw [← List.sum_append, List.take_append_drop]; exact hperm_shr.sum_eq
      have h2 : C_orig.sum + (C_orig_all.drop p).sum = pool_orig.sum := by
        rw [← List.sum_append, List.take_append_drop]; exact hperm_orig.sum_eq
      have h3 := forall₂_sum_le hC_le
      have h4 := forall₂_sum_le (forall₂_drop hall_le p)
      simp only [kC, kQ, Q_orig, Q_shr, List.sum_append]; omega
    have hbase : HasC2List (p + (q - k) + s) p (q - k) s C_shr [] Q_shr := by
      apply hasC2_caseA_exact (by omega)
      · have := hperm_shr.length_eq; simp only [C_shr, List.length_take]; omega
      · intro x hx; exact hpool_ge2 x (hperm_shr.subset (List.mem_of_mem_take hx))
      · refine ⟨pool_shr[i0], ?_, by rw [hi0_eq]; exact hx3_ge3⟩
        have : C_shr[0]'(by have := hperm_shr.length_eq; simp [C_shr]; omega) = pool_shr[i0] := by
          simp [C_shr, C_shr_all]
        exact this ▸ List.getElem_mem _
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · have := hpool_ge2 x (hperm_shr.subset (List.mem_of_mem_drop h1)); omega
        · exact (hL_odd x h2).2
      · have : L.length ≤ (Q_shr.filter (fun x => decide (Odd x))).length := by
          simp only [Q_shr, List.filter_append, List.length_append, hL_odd_len]; omega
        omega
      · have h1 : (C_shr.filter (fun x => decide (Odd x))).length ≤
            (pool_shr.filter (fun x => decide (Odd x))).length := by
          have hp := (hperm_shr.filter (fun x => decide (Odd x))).length_eq
          rw [← hp, ← List.take_append_drop p C_shr_all, List.filter_append, List.length_append]
          simp only [C_shr]; omega
        have h2 : L.length ≤ (Q_shr.filter (fun x => decide (Odd x))).length := by
          simp only [Q_shr, List.filter_append, List.length_append, hL_odd_len]; omega
        omega
      · have := hperm_shr.length_eq
        simp only [C_shr, Q_shr, List.length_append, List.length_take, List.length_drop]; omega
      · have h1 : C_shr.sum + (C_shr_all.drop p).sum = pool_shr.sum := by
          rw [← List.sum_append, List.take_append_drop]; exact hperm_shr.sum_eq
        simp only [Q_shr, List.sum_append]; omega
    have hL1 := hbase.toLeaves.inc_C_q hC_le rfl
    have hL2 := hL1.inc_Q hQ_le rfl
    have hdim : p + (q - k) + s + kC + kQ = d := by omega
    have hq_fin : q - k + kC + kQ = q := by omega
    have hk_fin : 0 + kC + kQ = k := by omega
    rw [hdim, hq_fin, hk_fin] at hL2
    refine hfinish ?_ hL2
    have hperm_fin : (C_orig ++ [] ++ Q_orig).Perm (pool_orig ++ L) := by
      simp only [C_orig, Q_orig, List.append_nil, ← List.append_assoc, List.take_append_drop]
      exact List.Perm.append_right L hperm_orig
    rw [Multiset.coe_eq_coe.mpr hperm_fin, hpool_C]
  · by_cases hR2 : p ≤ pool_shr.length + k
    · -- Rule 2 (`|pool_shr| < p ≤ |pool_shr| + k`): `C = pool_shr`, `P = []`, `Q = L`, `kCp = p - |pool_shr|`.
      set kCp := p - pool_shr.length
      have hbase : HasC2List (pool_shr.length + (q - (k - kCp)) + s) pool_shr.length (q - (k - kCp)) s pool_shr [] L := by
        apply hasC2_caseA_exact (by
          by_contra h0; have : pool_shr = [] := List.eq_nil_of_length_eq_zero (by omega)
          rcases hpool_ge3 with ⟨x, hx, _⟩; simp [this] at hx)
          rfl hpool_ge2 hpool_ge3 (fun x hx => (hL_odd x hx).2) (by omega) (by omega) (by omega) (by omega)
      have hL := hasC2Leaves_inc_C_split hpool_le hpool_diff (by omega : kCp ≤ k) hbase.toLeaves
      have hdim : pool_shr.length + (q - (k - kCp)) + s + k = d := by omega
      have hp_fin : pool_shr.length + kCp = p := by omega
      have hq_fin : q - (k - kCp) + (k - kCp) = q := by omega
      rw [hdim, hp_fin, hq_fin, zero_add] at hL
      refine hfinish (by simpa using hpool_C) hL
    · -- `pool_shr.length + k < p`!
      set wtL := (L.map (fun x => (x - 1) / 2)).sum
      by_cases hR2b : wtL + pool_shr.length + 2 * L.length ≤ q
      · -- Rule 2b: `C = pool_shr`, `P = []`, `Q = L`, `kCp = k` via `hasC2_of_CPQ_wt`!
        have hbase : HasC2List ((p - k) + q + s) (p - k) q s pool_shr [] L := by
          apply hasC2_of_CPQ_wt
          · intro h0; rcases hpool_ge3 with ⟨x, hx, _⟩; simp [h0] at hx
          · exact hpool_ge2
          · intro _ hx; simp at hx
          · exact fun x hx => (hL_odd x hx).2
          · intro hne; exact absurd rfl hne
          · intro _; exact ⟨1, h1_in_L, ⟨0, rfl⟩⟩
          · simp; omega
          · exact hR2b
          · simp only [List.filter_nil, List.length_nil, zero_add, hL_odd_len]; exact hpool_odd_le
          · simp only [List.length_nil, add_zero]; omega
          · simp only [List.sum_nil, add_zero]; omega
        have hL := hbase.toLeaves.inc_C_p k hpool_le hpool_diff
        have hdim : p - k + q + s + k = d := by omega
        have hp_fin : p - k + k = p := by omega
        rw [hdim, hp_fin, zero_add] at hL
        refine hfinish (by simpa using hpool_C) hL
      · -- Rule 3 (`q < wtL + pool_shr.length + 2 * L.length`): split `L = L.take ep ++ L.drop ep`!
        have hL_ge2 : 2 ≤ L.length := by
          by_contra h1
          have hL1 : L.length = 1 := by omega
          have hL_eq : L = [1] := by
            rcases List.length_eq_one_iff.mp hL1 with ⟨a, rfl⟩
            simp at h1_in_L; subst h1_in_L; rfl
          simp only [wtL, hL_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.length_cons, List.length_nil] at hR2b
          omega
        have hfinish_R3 : ∀ (ep kCp : ℕ), 1 ≤ ep → ep < L.length → kCp ≤ k →
            ((L.take ep).map (fun x => (x - 1) / 2)).sum + pool_shr.length + 2 * ep ≤ p - kCp →
            ((L.drop ep).map (fun x => (x - 1) / 2)).sum + pool_shr.length + 2 * (L.length - ep) ≤ q - (k - kCp) →
            ∃ x y z : Perm (Fin d),
              fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
              fullCycleType y = Multiset.replicate r 2 + Multiset.replicate k 1 ∧
              fullCycleType z = C ∧ x * y * z = 1 ∧ Transitive x y z := by
          intro ep kCp hep1 hep_lt hkCp hPwt hQwt
          set P_l := L.take ep
          set Q_l := L.drop ep
          have hPlen : P_l.length = ep := by simp [P_l]; omega
          have hQlen : Q_l.length = L.length - ep := by simp [Q_l]
          have hbase : HasC2List ((p - kCp) + (q - (k - kCp)) + s) (p - kCp) (q - (k - kCp)) s pool_shr P_l Q_l := by
            apply hasC2_of_CPQ_wt
            · intro h0; rcases hpool_ge3 with ⟨x, hx, _⟩; simp [h0] at hx
            · exact hpool_ge2
            · exact fun x hx => (hL_odd x (List.mem_of_mem_take hx)).2
            · exact fun x hx => (hL_odd x (List.mem_of_mem_drop hx)).2
            · intro _; exact ⟨P_l[0]'(by omega), List.getElem_mem _, (hL_odd _ (List.mem_of_mem_take (List.getElem_mem _))).1⟩
            · intro _; exact ⟨Q_l[0]'(by omega), List.getElem_mem _, (hL_odd _ (List.mem_of_mem_drop (List.getElem_mem _))).1⟩
            · rwa [hPlen]
            · rwa [hQlen]
            · have hp_f : (P_l.filter (fun x => decide (Odd x))).length = P_l.length :=
                congrArg List.length (List.filter_eq_self.mpr (fun x hx => decide_eq_true (hL_odd x (List.mem_of_mem_take hx)).1))
              have hq_f : (Q_l.filter (fun x => decide (Odd x))).length = Q_l.length :=
                congrArg List.length (List.filter_eq_self.mpr (fun x hx => decide_eq_true (hL_odd x (List.mem_of_mem_drop hx)).1))
              rw [hp_f, hq_f, hPlen, hQlen]; omega
            · rw [hPlen, hQlen]; omega
            · have : P_l.sum + Q_l.sum = L.sum := by rw [← List.sum_append, List.take_append_drop]
              omega
          have hL_res := hasC2Leaves_inc_C_split hpool_le hpool_diff hkCp hbase.toLeaves
          have hdim : (p - kCp) + (q - (k - kCp)) + s + k = d := by omega
          have hp_fin : (p - kCp) + kCp = p := by omega
          have hq_fin : (q - (k - kCp)) + (k - kCp) = q := by omega
          rw [hdim, hp_fin, hq_fin, zero_add] at hL_res
          refine hfinish ?_ hL_res
          simp only [P_l, Q_l, List.append_assoc, List.take_append_drop]; exact hpool_C
        rcases hL_struct with hall1 | ⟨hwt_lt_s, hM_bnd⟩
        · -- Subcase Case B: ALL elements of `L` are `1` (`wt = 0`); pick `kCp ∈ {k, k - 1}` matching parity!
          have hwt_take : ∀ m : ℕ, ((L.take m).map (fun x => (x - 1) / 2)).sum = 0 := fun m => by
            apply List.sum_eq_zero; intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            rw [hall1 x (List.mem_of_mem_take hx)]; rfl
          have hwt_drop : ∀ m : ℕ, ((L.drop m).map (fun x => (x - 1) / 2)).sum = 0 := fun m => by
            apply List.sum_eq_zero; intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            rw [hall1 x (List.mem_of_mem_drop hx)]; rfl
          have hwtL0 : wtL = 0 := by simpa using hwt_take L.length
          set rem := p - pool_shr.length - k
          by_cases hrem_ev : rem % 2 = 0
          · exact hfinish_R3 (rem / 2) k (by omega) (by omega) le_rfl
              (by rw [hwt_take]; omega) (by rw [hwt_drop]; omega)
          · exact hfinish_R3 ((rem + 1) / 2) (k - 1) (by omega) (by omega) (by omega)
              (by rw [hwt_take]; omega) (by rw [hwt_drop]; omega)
        · -- Subcase Case A: run `prefix_wt_greedy` on `L` with `base = pool_shr.length + k`!
          have hL0_eq1 : L[0]'(by omega) = 1 := by
            rcases List.getElem_of_mem h1_in_L with ⟨i, hi, hi1⟩
            have h1 := (hL_odd L[0] (List.getElem_mem _)).2
            have hle := list_getElem_mono_of_pairwise hL_sort (Nat.zero_le i) hi
            omega
          by_cases hp_eq1 : p = pool_shr.length + k + 1
          · -- `p = |pool_shr| + k + 1`: pick `ep = 1, kCp = k - 1` (`L[0] = 1` has `wt = 0`)!
            have ht1 : ((L.take 1).map (fun x => (x - 1) / 2)).sum = 0 := by
              have htake1 : L.take 1 = [L[0]'(by omega)] := by
                rw [List.take_succ_eq_append_getElem (by omega : 0 < L.length)]; simp
              rw [htake1, hL0_eq1]; simp
            have htd1 := list_map_sum_take_drop L (fun x => (x - 1) / 2) 1
            exact hfinish_R3 1 (k - 1) le_rfl (by omega) (by omega)
              (by rw [ht1]; omega) (by omega)
          · rcases prefix_wt_greedy L (pool_shr.length + k) p (by omega) with ⟨ep, hep_le, hep_ok, hep_max⟩
            have hep_lt : ep < L.length := by
              by_contra hge; have heq : ep = L.length := by omega
              rw [heq, List.take_length] at hep_ok; omega
            have hep1 : 1 ≤ ep := by
              by_contra h0; have heq0 : ep = 0 := by omega
              rw [heq0] at hep_max
              rcases hep_max with hnil | hgt
              · omega
              · have htake1 : L.take 1 = [L[0]'(by omega)] := by
                  rw [List.take_succ_eq_append_getElem (by omega : 0 < L.length)]; simp
                rw [htake1, hL0_eq1] at hgt; simp at hgt; omega
            have hstop : p < pool_shr.length + k + ((L.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1) :=
              hep_max.resolve_left (by omega)
            have htake_succ : ((L.take (ep + 1)).map (fun x => (x - 1) / 2)).sum =
                ((L.take ep).map (fun x => (x - 1) / 2)).sum + (L[ep] - 1) / 2 := by
              rw [List.take_succ_eq_append_getElem hep_lt, List.map_append, List.sum_append]
              simp
            have htd := list_map_sum_take_drop L (fun x => (x - 1) / 2) ep
            set LHS_P := ((L.take ep).map (fun x => (x - 1) / 2)).sum + pool_shr.length + 2 * ep
            by_cases hfit : p - (LHS_P + k) ≤ s - wtL
            · exact hfinish_R3 ep k hep1 hep_lt le_rfl (by omega) (by omega)
            · -- `p - (LHS_P + k) > s - wtL`: forces exact hit `LHS_P(ep + 1) + (k - 1) = p`!
              have hM_x := hM_bnd L[ep] (List.getElem_mem hep_lt)
              have hx_wt_le2 : (L[ep] - 1) / 2 ≤ 2 := by
                by_contra hge3
                have hge3' : 3 ≤ (L[ep] - 1) / 2 := by omega
                have h2x : 2 * ((L[ep] - 1) / 2 - 1) ≤ L.length * ((L[ep] - 1) / 2 - 1) :=
                  Nat.mul_le_mul_right _ hL_ge2
                omega
              have hexact_gap : p - (LHS_P + k) = 1 + (L[ep] - 1) / 2 := by
                have hgap_le : p - (LHS_P + k) ≤ 1 + (L[ep] - 1) / 2 := by rw [htake_succ] at hstop; omega
                by_cases hwx1 : (L[ep] - 1) / 2 ≤ 1
                · omega
                · have hwx2 : (L[ep] - 1) / 2 = 2 := by omega
                  have h2x : 2 * ((L[ep] - 1) / 2 - 1) ≤ L.length * ((L[ep] - 1) / 2 - 1) :=
                    Nat.mul_le_mul_right _ hL_ge2
                  omega
              have hep1_lt : ep + 1 < L.length := by
                by_contra hge; have heq : ep + 1 = L.length := by omega
                have htot_eq : ((L.take (ep + 1)).map (fun x => (x - 1) / 2)).sum = wtL := by
                  rw [heq, List.take_length]
                rw [htake_succ] at htot_eq
                omega
              have htd1 := list_map_sum_take_drop L (fun x => (x - 1) / 2) (ep + 1)
              exact hfinish_R3 (ep + 1) (k - 1) (by omega) hep1_lt (by omega)
                (by rw [htake_succ]; omega) (by rw [htake_succ] at htd1; omega)

/-- Regime 4 master theorem (`w = 2 ∧ v ≥ 3`): dispatches `v = 3` (`realizable_w2_v3`) vs `4 ≤ v` (`realizable_w2_ge4`). -/
private lemma realizable_w2 {d p q s : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd_eq : p + q + s = d)
    (hB_pos : ∀ x ∈ B, 1 ≤ x) (hC_pos : ∀ y ∈ C, 1 ≤ y)
    (hB_le2 : ∀ x ∈ B, x ≤ 2) (hB1 : 1 ∈ B) (hC1 : 1 ∈ C)
    (hBC_card : B.card + C.card = p + q) (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hC_max3 : ∃ y ∈ C, 3 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hBcs := multiset_card_sum_12 (fun x hx => by have := hB_pos x hx; omega) hB_le2
  set r := B.count 2
  set k := B.count 1
  have hk1 : 1 ≤ k := Multiset.count_pos.mpr hB1
  have hB_eq : B = Multiset.replicate r 2 + Multiset.replicate k 1 := by
    have h1 : B = Multiset.replicate k 1 + Multiset.replicate r 2 := by
      have h123 := multiset_eq_123 (fun x hx => by have := hB_pos x hx; omega) (fun x hx => le_trans (hB_le2 x hx) (by omega))
      have h30 : B.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hB_le2 3 h; omega)
      rw [h30, Multiset.replicate_zero, add_zero] at h123; exact h123
    rw [h1, add_comm]
  have hr_eq : r = C.card + s := by omega
  by_cases hC4 : ∃ y ∈ C, 4 ≤ y
  · rw [hB_eq]
    exact realizable_w2_ge4 hp3 hq5 hpq hs3 hk1 hd_eq hr_eq (by omega) hC_pos hC1 hC_sum hC4
  · push Not at hC4
    have hC_le3 : ∀ y ∈ C, y ≤ 3 := fun y hy => by have := hC4 y hy; omega
    have hCcs := multiset_card_sum_123 (fun y hy => by have := hC_pos y hy; omega) hC_le3
    have hC_eq := multiset_eq_123 (fun y hy => by have := hC_pos y hy; omega) hC_le3
    have hC_eq' : C = Multiset.replicate (C.count 3) 3 + Multiset.replicate (C.count 2) 2 +
        Multiset.replicate (C.count 1) 1 := by
      conv_lhs => rw [hC_eq]
      abel
    rw [hB_eq, hC_eq']
    exact realizable_w2_v3 hp3 hq5 hpq hs3 hk1 (Multiset.count_pos.mpr hC1) hd_eq (by omega) (by omega) (by omega)

private lemma realizable_w2_both1_main {d p q s : ℕ} {B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd_eq : p + q + s = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBC_card : B.card + C.card = p + q) (hB1 : 1 ∈ B) (hC1 : 1 ∈ C)
    (hle2 : (∀ x ∈ B, x ≤ 2) ∨ (∀ y ∈ C, y ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_pos : ∀ x ∈ B, 1 ≤ x := fun x hx => by have := hB.1 x hx; omega
  have hC_pos : ∀ y ∈ C, 1 ≤ y := fun y hy => by have := hC.1 y hy; omega
  have hnot22 : ¬ ((∀ x ∈ B, x ≤ 2) ∧ (∀ y ∈ C, y ≤ 2)) := by
    rintro ⟨hB2, hC2⟩
    have hBs := multiset_card_sum_12 hB.1 hB2
    have hCs := multiset_card_sum_12 hC.1 hC2
    have h1B : 1 ≤ B.count 1 := Multiset.count_pos.mpr hB1
    have h1C : 1 ≤ C.count 1 := Multiset.count_pos.mpr hC1
    have := hB.2.1; have := hC.2.1; omega
  rcases hle2 with hB2 | hC2
  · have hC3 : ∃ y ∈ C, 3 ≤ y := by
      by_contra hno; push Not at hno
      exact hnot22 ⟨hB2, fun y hy => by have := hno y hy; omega⟩
    exact realizable_w2 hp3 hq5 hpq hs3 hd_eq hB_pos hC_pos hB2 hB1 hC1 hBC_card hB.2.1 hC.2.1 hC3
  · have hB3 : ∃ x ∈ B, 3 ≤ x := by
      by_contra hno; push Not at hno
      exact hnot22 ⟨fun x hx => by have := hno x hx; omega, hC2⟩
    exact realizable_swap_bc
      (realizable_w2 hp3 hq5 hpq hs3 hd_eq hC_pos hB_pos hC2 hC1 hB1 (by omega) hC.2.1 hB.2.1 hB3)

private lemma solution_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro d _hd10 a b c ha hb hc _ha4 hab hbc hcard _hcd hra4 _hrb2 _hrc2 hror h2nb h2nc
    h1a h1b h1c hle2 _ _ _ _
  have ha5 : 5 ≤ a.card := by
    have hsplit := Multiset.filter_add_not (2 ≤ ·) a
    have h1mem : 1 ∈ a.filter (fun x => ¬ 2 ≤ x) := Multiset.mem_filter.mpr ⟨h1a, by omega⟩
    have h1card : 1 ≤ (a.filter (fun x => ¬ 2 ≤ x)).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1mem)
    have := congrArg Multiset.card hsplit; rw [Multiset.card_add] at this; omega
  have hb5 : 5 ≤ b.card := le_trans ha5 hab
  have hc5 : 5 ≤ c.card := le_trans hb5 hbc
  rcases hror with hrb_eq | hrc_eq
  · have h2nb' : 2 ∉ b := h2nb hrb_eq
    rcases a_split_r2 hb hrb_eq with ⟨p, q, hp2, hpq, hb_eq⟩
    have hp_mem : p ∈ b := by rw [hb_eq]; exact Multiset.mem_cons_self _ _
    have hp3 : 3 ≤ p := by
      by_contra hlt; have hp_eq2 : p = 2 := by omega
      subst hp_eq2; exact h2nb' hp_mem
    have hnb_le2 : ¬ (∀ x ∈ b, x ≤ 2) := fun h => by have := h p hp_mem; omega
    have hle2_ca : (∀ x ∈ c, x ≤ 2) ∨ (∀ x ∈ a, x ≤ 2) := by
      rcases hle2 with ha2 | hb2 | hc2
      · exact Or.inr ha2
      · exact absurd hb2 hnb_le2
      · exact Or.inl hc2
    set s := b.count 1
    have hb_card : b.card = s + 2 := by
      have := congrArg Multiset.card hb_eq
      simp only [Multiset.card_cons, Multiset.card_replicate] at this; omega
    have hs3 : 3 ≤ s := by omega
    have hd_eq : p + q + s = d := by
      have := congrArg Multiset.sum hb_eq
      rw [hb.2.1] at this
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
    have hac_card : c.card + a.card = p + q := by omega
    have hq5 : 5 ≤ q := by omega
    have hres := realizable_w2_both1_main hp3 hq5 hpq hs3 hd_eq hc ha hac_card h1c h1a hle2_ca
    rw [← hb_eq] at hres
    exact realizable_rot_abc (realizable_rot_abc hres)
  · have h2nc' : 2 ∉ c := h2nc hrc_eq
    rcases a_split_r2 hc hrc_eq with ⟨p, q, hp2, hpq, hc_eq⟩
    have hp_mem : p ∈ c := by rw [hc_eq]; exact Multiset.mem_cons_self _ _
    have hp3 : 3 ≤ p := by
      by_contra hlt; have hp_eq2 : p = 2 := by omega
      subst hp_eq2; exact h2nc' hp_mem
    have hnc_le2 : ¬ (∀ x ∈ c, x ≤ 2) := fun h => by have := h p hp_mem; omega
    have hle2_ab : (∀ x ∈ a, x ≤ 2) ∨ (∀ x ∈ b, x ≤ 2) := by
      rcases hle2 with ha2 | hb2 | hc2
      · exact Or.inl ha2
      · exact Or.inr hb2
      · exact absurd hc2 hnc_le2
    set s := c.count 1
    have hc_card : c.card = s + 2 := by
      have := congrArg Multiset.card hc_eq
      simp only [Multiset.card_cons, Multiset.card_replicate] at this; omega
    have hs3 : 3 ≤ s := by omega
    have hd_eq : p + q + s = d := by
      have := congrArg Multiset.sum hc_eq
      rw [hc.2.1] at this
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
    have hab_card : a.card + b.card = p + q := by omega
    have hq5 : 5 ≤ q := by omega
    have hres := realizable_w2_both1_main hp3 hq5 hpq hs3 hd_eq ha hb hab_card h1a h1b hle2_ab
    rw [← hc_eq] at hres
    exact realizable_rot_abc hres

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1.solution_main
