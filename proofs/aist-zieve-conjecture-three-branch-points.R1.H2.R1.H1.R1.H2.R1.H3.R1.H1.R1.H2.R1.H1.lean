import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Leaf H1 of H3.R1.H1.R1.H2.R1 (w = 2, one-sided r = 2)
-- Credit: @pokemonlover1234
--
-- Proves H1 of H3.R1.H1.R1.H2.R1: genus-0 one-sided r = 2 triples (A = {p, q, 1^s}
-- with 3 <= p <= q, s >= 2, 1 in B, 1 notin C) where some branch has all parts <= 2.
-- 1. Orientation & gcd elimination: A has parts p, q >= 3, and C has 1 notin C with
-- C.gcd = 1 (from Branch d C), so C cannot be supported on {1, 2}. Thus B <= 2.
-- 2. Single-leaf subcase (B.count 1 = 1): B = {1, 2^k}, solved directly by the
-- unicyclic odd-degree engine realizable_c2_odd (swapping B and C).
-- 3. Multi-leaf subcase (B.count 1 >= 2): B = {2^{b2}, 1^{b1}}, solved for all
-- 3 <= p <= q via HasC2Leaves (h3_subcase2_b_le2: even-shrinking Case 2A/2C and
-- odd-reduction + greedy prefix Case 2B).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1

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

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- Parity of a multiset sum equals parity of its odd-element count. -/
private lemma multiset_sum_mod2_eq_odd_card (M : Multiset ℕ) :
    M.sum % 2 = (M.filter Odd).card % 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.filter_cons]
    by_cases ha : Odd a
    · simp only [ha, ite_true, Multiset.card_add, Multiset.card_singleton]
      rcases ha with ⟨k, rfl⟩; omega
    · simp only [ha, ite_false, zero_add]
      have hev : a % 2 = 0 := by
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
        · omega
        · exact absurd ho ha
      omega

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

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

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

/-- Attach a single black leaf (`lift_opW`) onto the head vertex of `bC` (inside the `p`-face),
    turning `c = 2^k` into `1 ::ₘ 2^k`, `p` into `p + 1`, and `w` into `w + 1`. -/
private lemma HasC2List.finish_black_leaf_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    ∃ x y z : Perm (Fin (d + 1)),
      fullCycleType x = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate (d / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _,
    hfp, _, _, hmC, _, _, _, hiC, _, _⟩
  rcases uC with _ | ⟨u0, uC'⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hmC.1
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _, _⟩
  refine ⟨ext0 x * swap (y a).succ 0, ext0 y * swap a.succ 0, ext0 z, ?_, ?_, ?_, hxyz1, htr1⟩
  · have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType (ext0 x * swap (y a).succ 0) + {p} =
        ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  · have h1 := hfy1; rw [hoLa, hfy] at h1
    have h2 : fullCycleType (ext0 y * swap a.succ 0) + {w} =
        ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [h1]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  · rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel

/-- Attach a single black leaf (`lift_opW`) onto the head vertex of `bP` (inside the `p`-face). -/
private lemma HasC2List.finish_black_leaf_inP {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    ∃ x y z : Perm (Fin (d + 1)),
      fullCycleType x = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate (d / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _,
    hfp, _, _, _, hmP, _, _, _, hiP, _⟩
  rcases uP with _ | ⟨u0, uP'⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hmP.1
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _, _⟩
  refine ⟨ext0 x * swap (y a).succ 0, ext0 y * swap a.succ 0, ext0 z, ?_, ?_, ?_, hxyz1, htr1⟩
  · have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType (ext0 x * swap (y a).succ 0) + {p} =
        ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  · have h1 := hfy1; rw [hoLa, hfy] at h1
    have h2 : fullCycleType (ext0 y * swap a.succ 0) + {w} =
        ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [h1]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  · rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel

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

/-- Given an even-length list `O` of odd integers with `O_big = O.drop (O.length/2)`
    all `≥ 3` and `E` all even `≥ 2`, construct a `HasC2List` when `p₂ ≤ O.length / 2 + E.length` (Case A). -/
private lemma hasC2_midpoint_caseA {p₂ q₂ s : ℕ} {O E : List ℕ}
    (hO_odd : ∀ x ∈ O, Odd x) (hO_even : Even O.length)
    (hO_pos : 2 ≤ O.length)
    (hObig3 : ∀ x ∈ O.drop (O.length / 2), 3 ≤ x)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x)
    (hr_le : p₂ ≤ O.length / 2 + E.length) (hp_pos : 1 ≤ p₂)
    (hcard : 2 * (O.length + E.length) + s = p₂ + q₂)
    (hsum : O.sum + E.sum = p₂ + q₂ + s) :
    ∃ (C Q : List ℕ), (C ++ Q).Perm (O ++ E) ∧
      HasC2List (p₂ + q₂ + s) p₂ q₂ s C [] Q := by
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  have hO_pos1 : ∀ x ∈ O, 1 ≤ x := fun x hx => by rcases hO_odd x hx with ⟨k, rfl⟩; omega
  have hE_pos1 : ∀ x ∈ E, 1 ≤ x := fun x hx => by have := (hE_ev x hx).2; omega
  have hO_wt := list_wt_identity hO_pos1
  have hE_wt := list_wt_identity hE_pos1
  have hO_fe : (O.filter (fun x => decide (Even x))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp [Nat.not_even_iff_odd.mpr (hO_odd x hx)]
  have hE_fe : (E.filter (fun x => decide (Even x))).length = E.length := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev x hx).1)]
  have hwt_tot : (O.map (fun x => (x - 1) / 2)).sum + (E.map (fun x => (x - 1) / 2)).sum = s + h := by
    omega
  by_cases hp_ge_h : h ≤ p₂
  · set O_small := O.take h
    set O_big := O.drop h
    set e_small := O.length + E.length - p₂ - h
    set E_small := E.take e_small
    set E_big := E.drop e_small
    set C := O_big ++ E_big
    set Q := O_small ++ E_small
    have hO_eq : O_small ++ O_big = O := List.take_append_drop h O
    have hE_eq : E_small ++ E_big = E := List.take_append_drop e_small E
    have hOs_len : O_small.length = h := by simp [O_small]; omega
    have hOb_len : O_big.length = h := by simp [O_big]; omega
    have hEs_len : E_small.length = e_small := by simp [E_small, e_small]; omega
    have hEb_len : E_big.length = E.length - e_small := by simp [E_big]
    have hC_len : C.length = p₂ := by simp [C, hOb_len, hEb_len, e_small]; omega
    have hQ_len : Q.length = O.length + E.length - p₂ := by simp [Q, hOs_len, hEs_len, e_small]; omega
    have hperm : (C ++ Q).Perm (O ++ E) := by
      have p1 : ((O_big ++ E_big) ++ (O_small ++ E_small)).Perm ((O_big ++ O_small) ++ (E_big ++ E_small)) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left O_big (List.perm_append_comm_assoc E_big O_small E_small)
      have p2 : ((O_big ++ O_small) ++ (E_big ++ E_small)).Perm ((O_small ++ O_big) ++ (E_small ++ E_big)) :=
        List.Perm.append List.perm_append_comm List.perm_append_comm
      rw [hO_eq, hE_eq] at p2
      exact p1.trans p2
    have hC2 : ∀ x ∈ C, 2 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · have := hObig3 x h1; omega
      · exact (hE_ev x (List.mem_of_mem_drop h2)).2
    have hQ1 : ∀ x ∈ Q, 1 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hO_pos1 x (List.mem_of_mem_take h1)
      · exact hE_pos1 x (List.mem_of_mem_take h2)
    have hOb_wt : h ≤ (O_big.map (fun x => (x - 1) / 2)).sum := by
      have h1 := list_map_wt_sum_ge (L := O_big) (m := 1) (fun x hx => by have := hObig3 x hx; omega)
      rw [hOb_len, mul_one] at h1; exact h1
    have hO_wt_split : (O_small.map (fun x => (x - 1) / 2)).sum +
        (O_big.map (fun x => (x - 1) / 2)).sum = (O.map (fun x => (x - 1) / 2)).sum := by
      rw [← List.sum_append, ← List.map_append, hO_eq]
    have hE_wt_split : (E_small.map (fun x => (x - 1) / 2)).sum +
        (E_big.map (fun x => (x - 1) / 2)).sum = (E.map (fun x => (x - 1) / 2)).sum := by
      rw [← List.sum_append, ← List.map_append, hE_eq]
    have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum ≤ s := by
      simp only [Q, List.map_append, List.sum_append]; omega
    have hC_odd : (C.filter (fun x => decide (Odd x))).length = h := by
      have h1 : (O_big.filter (fun x => decide (Odd x))).length = h := by
        rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_drop hx))), hOb_len]
      have h2 : (E_big.filter (fun x => decide (Odd x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev x (List.mem_of_mem_drop hx)).1]
      simp [C, List.filter_append, h1, h2]
    have hQ_odd_cnt : (Q.filter (fun x => decide (Odd x))).length = h := by
      have h1 : (O_small.filter (fun x => decide (Odd x))).length = h := by
        rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_take hx))), hOs_len]
      have h2 : (E_small.filter (fun x => decide (Odd x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev x (List.mem_of_mem_take hx)).1]
      simp [Q, List.filter_append, h1, h2]
    have hsum_CQ : C.sum + ([] : List ℕ).sum + Q.sum = p₂ + q₂ + s := by
      have := hperm.sum_eq; simp only [List.sum_append, List.sum_nil] at this ⊢; omega
    have hcard_CQ : 2 * (C.length + ([] : List ℕ).length + Q.length) + s = p₂ + q₂ := by
      simp only [List.length_nil]; omega
    refine ⟨C, Q, hperm, ?_⟩
    exact hasC2_of_CPQ_wt (by intro hc; rw [hc] at hC_len; simp at hC_len; omega)
      hC2 (by simp) hQ1 (fun h => absurd rfl h)
      (fun _ => by
        have hpos : 0 < (Q.filter (fun x => decide (Odd x))).length := by omega
        rcases List.exists_mem_of_length_pos hpos with ⟨x, hx⟩
        exact ⟨x, (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
      (by simp [hC_len]) (by omega) (by simp [hC_odd, hQ_odd_cnt]) hcard_CQ hsum_CQ
  · -- `p₂ < h`: put the top `p₂` odd elements in `C` and absorb `h - p₂` excess odds into `dpQ`
    set O_pref := O.take (O.length - p₂)
    set C := O.drop (O.length - p₂)
    set Q := O_pref ++ E
    have hO_eq : O_pref ++ C = O := List.take_append_drop (O.length - p₂) O
    have hOp_len : O_pref.length = O.length - p₂ := by simp [O_pref]
    have hC_len : C.length = p₂ := by simp [C]; omega
    have hQ_len : Q.length = O.length - p₂ + E.length := by simp [Q, hOp_len]
    have hperm : (C ++ Q).Perm (O ++ E) := by
      have p1 : (C ++ (O_pref ++ E)).Perm ((C ++ O_pref) ++ E) := by rw [List.append_assoc]
      have p2 : ((C ++ O_pref) ++ E).Perm ((O_pref ++ C) ++ E) :=
        List.Perm.append_right E List.perm_append_comm
      rw [hO_eq] at p2
      exact p1.trans p2
    have hC_sub_big : ∀ x ∈ C, x ∈ O.drop h := by
      intro x hx
      have hdrop : C = (O.drop h).drop (h - p₂) := by
        simp only [C, List.drop_drop]; congr 1; omega
      rw [hdrop] at hx
      exact List.mem_of_mem_drop hx
    have hC2 : ∀ x ∈ C, 2 ≤ x := fun x hx => by have := hObig3 x (hC_sub_big x hx); omega
    have hQ1 : ∀ x ∈ Q, 1 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hO_pos1 x (List.mem_of_mem_take h1)
      · exact hE_pos1 x h2
    have hC_wt : p₂ ≤ (C.map (fun x => (x - 1) / 2)).sum := by
      have h1 := list_map_wt_sum_ge (L := C) (m := 1)
        (fun x hx => by have := hObig3 x (hC_sub_big x hx); omega)
      rw [hC_len, mul_one] at h1; exact h1
    have hO_wt_split : (O_pref.map (fun x => (x - 1) / 2)).sum +
        (C.map (fun x => (x - 1) / 2)).sum = (O.map (fun x => (x - 1) / 2)).sum := by
      rw [← List.sum_append, ← List.map_append, hO_eq]
    have hQ_wt_ge : h - p₂ ≤ (Q.map (fun x => (x - 1) / 2)).sum := by
      have hsplit : O_pref = O.take h ++ (O.drop h).take (h - p₂) := by
        have h1 := List.take_append_drop h O_pref
        have h2 : O_pref.take h = O.take h := by
          simp only [O_pref, List.take_take]; congr 1; omega
        have h3 : O_pref.drop h = (O.drop h).take (h - p₂) := by
          simp only [O_pref, List.drop_take]; congr 1; omega
        rw [← h1, h2, h3]
      have hmid_len : ((O.drop h).take (h - p₂)).length = h - p₂ := by simp; omega
      have hmid_wt : h - p₂ ≤ (((O.drop h).take (h - p₂)).map (fun x => (x - 1) / 2)).sum := by
        have h1 := list_map_wt_sum_ge (L := (O.drop h).take (h - p₂)) (m := 1)
          (fun x hx => by have := hObig3 x (List.mem_of_mem_take hx); omega)
        rw [hmid_len, mul_one] at h1; exact h1
      simp only [Q, hsplit, List.map_append, List.sum_append]; omega
    have hQ_wt_id := list_wt_identity hQ1
    have hQ_fe : (Q.filter (fun x => decide (Even x))).length = E.length := by
      have h1 : (O_pref.filter (fun x => decide (Even x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_even_iff_odd.mpr (hO_odd x (List.mem_of_mem_take hx))]
      simp [Q, List.filter_append, h1, hE_fe]
    have hC_odd : (C.filter (fun x => decide (Odd x))).length = p₂ := by
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_drop hx))), hC_len]
    have hQ_wt_sum : (Q.map (fun x => (x - 1) / 2)).sum =
        (O_pref.map (fun x => (x - 1) / 2)).sum + (E.map (fun x => (x - 1) / 2)).sum := by
      simp [Q, List.map_append, List.sum_append]
    have hsum_CQ : C.sum + ([] : List ℕ).sum + Q.sum = p₂ + q₂ + s := by
      have := hperm.sum_eq; simp only [List.sum_append, List.sum_nil] at this ⊢; omega
    set dpQ := E.length + 2 * (h - p₂)
    refine ⟨C, Q, hperm, ?_⟩
    exact hasC2_of_CPQ (lp := 0) (lq := s) (dpP := 0) (dpQ := dpQ)
      (by intro hc; rw [hc] at hC_len; simp at hC_len; omega)
      hC2 (by simp) hQ1 (by omega) (by simp [hC_len]) (by omega)
      (fun _ => rfl) (fun h => absurd rfl h)
      (fun h => by rw [h] at hQ_len; simp at hQ_len; omega) (fun _ => by omega)
      (by simp) (by simp) ⟨0, by simp⟩ (by simp)
      (by omega) (by omega)
      ⟨(Q.map (fun x => (x - 1) / 2)).sum - (h - p₂), by omega⟩
      (by omega) (by simp [hC_odd]; omega) hsum_CQ

/-- Helper: move a target element `t ∈ L` to the head of `L`. -/
private lemma list_perm_cons_of_mem {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
    ∃ L', L.Perm (t :: L') :=
  ⟨L.erase t, List.perm_cons_erase ht⟩

/-- Given `HasC2List` on `C, P, Q` with `w - 1 ∈ C ∪ Q` (where `2 ≤ w`), attach a black leaf onto
    the `q₂`-face (`q₂ → q₂ + 1`) to recover `c = 1 ::ₘ 2^k` and `b` with `w - 1 → w`. -/
private lemma finish_black_leaf_from_CQ {d₂ p₂ q₂ s w : ℕ} {C P Q : List ℕ} {b : Multiset ℕ}
    (hw : 2 ≤ w)
    (hmem : w - 1 ∈ C ∨ w - 1 ∈ Q)
    (hb_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hw_mem : w ∈ b)
    (h : HasC2List d₂ p₂ q₂ s C P Q) :
    ∃ x y z : Perm (Fin (d₂ + 1)),
      fullCycleType x = p₂ ::ₘ (q₂ + 1) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate (d₂ / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hmem with hC | hQ
  · rcases list_perm_cons_of_mem hC with ⟨C', hCperm⟩
    have h1 := (h.perm hCperm (List.Perm.refl _) (List.Perm.refl _)).swap_pq
    rcases h1.finish_black_leaf_P with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, hz, hxyz, htr⟩
    · rw [hx, Multiset.cons_swap]
    · rw [hy]
      have hperm_all : ((w - 1) :: (C' ++ Q ++ P)).Perm (C ++ P ++ Q) := by
        have p1 : ((w - 1) :: (C' ++ Q ++ P)).Perm ((w - 1) :: (C' ++ P ++ Q)) := by
          apply List.Perm.cons
          simp only [List.append_assoc]
          exact List.Perm.append_left C' List.perm_append_comm
        exact p1.trans (by simpa [List.cons_append] using (hCperm.symm.append_right P).append_right Q)
      have hm : ((((w - 1) :: (C' ++ Q ++ P) : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w := by
        rw [Multiset.coe_eq_coe.mpr hperm_all]; exact hb_eq
      simp only [List.cons_append, multiset_coe_cons_eq] at hm ⊢
      have htail : (((C' ++ Q ++ P : List ℕ) : Multiset ℕ)) = b.erase w := by
        have := congrArg (·.erase (w - 1)) hm
        simpa only [Multiset.erase_cons_head] using this
      rw [htail, show w - 1 + 1 = w by omega, Multiset.cons_erase hw_mem]
  · rcases list_perm_cons_of_mem hQ with ⟨Q', hQperm⟩
    have h1 := (h.perm (List.Perm.refl _) (List.Perm.refl _) hQperm).swap_pq
    rcases h1.finish_black_leaf_inP with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, hz, hxyz, htr⟩
    · rw [hx, Multiset.cons_swap]
    · rw [hy]
      have hperm_all : (C ++ ((w - 1) :: Q') ++ P).Perm (C ++ P ++ Q) := by
        have p1 : (C ++ ((w - 1) :: Q') ++ P).Perm (C ++ P ++ ((w - 1) :: Q')) := by
          simp only [List.append_assoc]; exact List.Perm.append_left C List.perm_append_comm
        exact p1.trans (List.Perm.append_left (C ++ P) hQperm.symm)
      have hm : ((C ++ ((w - 1) :: Q') ++ P : List ℕ) : Multiset ℕ) = (w - 1) ::ₘ b.erase w := by
        rw [Multiset.coe_eq_coe.mpr hperm_all]; exact hb_eq
      simp only [← Multiset.coe_add, multiset_coe_cons_eq] at hm ⊢
      have htail : (C : Multiset ℕ) + (Q' : Multiset ℕ) + (P : Multiset ℕ) = b.erase w := by
        have hm' : (w - 1) ::ₘ ((C : Multiset ℕ) + (Q' : Multiset ℕ) + (P : Multiset ℕ)) =
            (w - 1) ::ₘ b.erase w := by
          rw [← hm]; simp only [← Multiset.singleton_add]; abel
        have := congrArg (·.erase (w - 1)) hm'
        simpa only [Multiset.erase_cons_head] using this
      have hgoal : (C : Multiset ℕ) + ((w - 1 + 1) ::ₘ (Q' : Multiset ℕ)) + (P : Multiset ℕ) =
          w ::ₘ ((C : Multiset ℕ) + (Q' : Multiset ℕ) + (P : Multiset ℕ)) := by
        rw [show w - 1 + 1 = w by omega]; simp only [← Multiset.singleton_add]; abel
      rw [hgoal, htail, Multiset.cons_erase hw_mem]

/-- Symmetric version attaching the black leaf onto `p₂` (`p₂ → p₂ + 1`) when `w - 1 ∈ C`. -/
private lemma finish_black_leaf_from_C_on_P {d₂ p₂ q₂ s w : ℕ} {C P Q : List ℕ} {b : Multiset ℕ}
    (hw : 2 ≤ w) (hC : w - 1 ∈ C)
    (hb_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hw_mem : w ∈ b)
    (h : HasC2List d₂ p₂ q₂ s C P Q) :
    ∃ x y z : Perm (Fin (d₂ + 1)),
      fullCycleType x = (p₂ + 1) ::ₘ q₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate (d₂ / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases list_perm_cons_of_mem hC with ⟨C', hCperm⟩
  have h1 := h.perm hCperm (List.Perm.refl _) (List.Perm.refl _)
  rcases h1.finish_black_leaf_P with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, hx, ?_, hz, hxyz, htr⟩
  rw [hy]
  have hperm_all : ((w - 1) :: (C' ++ P ++ Q)).Perm (C ++ P ++ Q) := by
    simpa [List.cons_append] using (hCperm.symm.append_right P).append_right Q
  have hm : ((((w - 1) :: (C' ++ P ++ Q) : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w := by
    rw [Multiset.coe_eq_coe.mpr hperm_all]; exact hb_eq
  simp only [List.cons_append, multiset_coe_cons_eq] at hm ⊢
  have htail : (((C' ++ P ++ Q : List ℕ) : Multiset ℕ)) = b.erase w := by
    have := congrArg (·.erase (w - 1)) hm
    simpa only [Multiset.erase_cons_head] using this
  rw [htail, show w - 1 + 1 = w by omega, Multiset.cons_erase hw_mem]

/-- Prefix-step lemma for Case B (`r = nb - o/2 < min(p₂, q₂)`): finds `ep` in `[0, m]` such that
    `g(ep) = (O_small.take ep).map wt + 2 * ep` lands in `[A, B]` OR `[A - 1, B - 1]`. -/
private lemma prefix_hit_two_windows {L : List ℕ} {A B : ℕ}
    (hAB : A ≤ B) (hA1 : 1 ≤ A) (hhi : A ≤ (L.map (fun x => (x - 1) / 2)).sum + 2 * L.length)
    (hstep : ∀ i (hi : i < L.length), (L[i] - 1) / 2 ≤ B - A) :
    ∃ ep ≤ L.length,
      (A ≤ ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ∧
        ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ≤ B) ∨
      (A - 1 ≤ ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ∧
        ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ≤ B - 1) := by
  let g : ℕ → ℕ := fun k => ((L.take k).map (fun x => (x - 1) / 2)).sum + 2 * k
  have hg_step : ∀ k (hk : k < L.length), g (k + 1) = g k + (L[k] - 1) / 2 + 2 := by
    intro k hk
    simp only [g, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    omega
  by_cases h0 : A - 1 ≤ 0
  · refine ⟨0, Nat.zero_le _, Or.inr ⟨h0, by simp⟩⟩
  · have hg0 : g 0 < A - 1 := by simp [g]; omega
    rcases exists_max_below (P := fun k => g k < A - 1) (Nat.zero_le L.length) hg0 with
      ⟨k, _, hk_le, hgk, hk_max⟩
    have hkl : k < L.length := by
      by_contra hge
      have hkeq : k = L.length := by omega
      subst hkeq
      have : g L.length = (L.map (fun x => (x - 1) / 2)).sum + 2 * L.length := by
        simp only [g, List.take_length]
      omega
    have hnext_ge : A - 1 ≤ g (k + 1) := by
      have := hk_max hkl; omega
    have hnext_le : g (k + 1) ≤ B := by
      rw [hg_step k hkl]
      have hs := hstep k hkl
      omega
    refine ⟨k + 1, by omega, ?_⟩
    by_cases hle : g (k + 1) ≤ B - 1
    · exact Or.inr ⟨hnext_ge, hle⟩
    · exact Or.inl ⟨by change A ≤ g (k + 1); omega, hnext_le⟩

private lemma multiset_23_props {b : Multiset ℕ} (hb23 : ∀ x ∈ b, x = 2 ∨ x = 3) :
    b.sum = 2 * b.card + b.count 3 ∧
    b.count 2 + b.count 3 = b.card ∧
    (b.filter Odd).card = b.count 3 := by
  induction b using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rcases ih (fun x hx => hb23 x (Multiset.mem_cons_of_mem hx)) with ⟨h1, h2, h3⟩
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons, Multiset.count_cons]
    rcases hb23 a (Multiset.mem_cons_self a t) with rfl | rfl
    · rw [Multiset.filter_cons_of_neg t (by decide)]; simp; omega
    · rw [Multiset.filter_cons_of_pos t ⟨1, rfl⟩, Multiset.card_cons]; simp; omega

private lemma hasC2_caseB_split {p₂ q₂ s ep : ℕ} {O E : List ℕ}
    (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x)
    (hep : ep ≤ O.length / 2)
    (hcard : 2 * (O.length + E.length) + s = p₂ + q₂)
    (hsum : O.sum + E.sum = p₂ + q₂ + s)
    (hP_wt : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * ep ≤ p₂)
    (hQ_wt : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * (O.length / 2 - ep) ≤ q₂) :
    HasC2List (p₂ + q₂ + s) p₂ q₂ s (O.drop (O.length / 2) ++ E)
      ((O.take (O.length / 2)).take ep) ((O.take (O.length / 2)).drop ep) := by
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  set O_small := O.take h
  set O_big := O.drop h
  set C := O_big ++ E
  set P := O_small.take ep
  set Q := O_small.drop ep
  have hOs_len : O_small.length = h := by simp [O_small]; omega
  have hOb_len : O_big.length = h := by simp [O_big]; omega
  have hC_len : C.length = h + E.length := by simp [C, hOb_len]
  have hP_len : P.length = ep := by simp [P, hOs_len]; omega
  have hQ_len : Q.length = h - ep := by simp [Q, hOs_len]
  have hO_eq : O_small ++ O_big = O := List.take_append_drop h O
  have hperm : (C ++ P ++ Q).Perm (O ++ E) := by
    have h1 : C ++ P ++ Q = (O_big ++ E) ++ O_small := by
      simp only [C, P, Q, List.append_assoc, List.take_append_drop]
    rw [h1]
    have p1 : ((O_big ++ E) ++ O_small).Perm ((O_big ++ O_small) ++ E) := by
      simp only [List.append_assoc]; exact List.Perm.append_left O_big List.perm_append_comm
    have p2 : ((O_big ++ O_small) ++ E).Perm ((O_small ++ O_big) ++ E) :=
      List.Perm.append_right E List.perm_append_comm
    rw [hO_eq] at p2
    exact p1.trans p2
  have hC_odd : (C.filter (fun x => decide (Odd x))).length = h := by
    have h1 : (O_big.filter (fun x => decide (Odd x))).length = h := by
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_drop hx))), hOb_len]
    have h2 : (E.filter (fun x => decide (Odd x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
    simp [C, List.filter_append, h1, h2]
  have hPo : (P.filter (fun x => decide (Odd x))).length = ep := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx)))), hP_len]
  have hQo : (Q.filter (fun x => decide (Odd x))).length = h - ep := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))), hQ_len]
  exact hasC2_of_CPQ_wt (by intro hc; rw [hc] at hC_len; simp at hC_len; omega)
    (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · have := hO_ge3 x (List.mem_of_mem_drop h1); omega
      · exact (hE_ev x h2).2)
    (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_take hx)); omega)
    (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_drop hx)); omega)
    (fun hne => by
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxeq⟩
      have hx : x ∈ P := by simp [hxeq]
      exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx))⟩)
    (fun hne => by
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxeq⟩
      have hx : x ∈ Q := by simp [hxeq]
      exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx))⟩)
    (by rw [hC_len, hP_len]; exact hP_wt)
    (by rw [hC_len, hQ_len]; exact hQ_wt)
    (by omega)
    (by rw [hC_len, hP_len, hQ_len]; omega)
    (by have := hperm.sum_eq; simp only [List.sum_append] at this ⊢; omega)

private lemma caseB_finish_q {d p q s k w ep : ℕ} {b : Multiset ℕ} {O E : List ℕ}
    (hd : d = 2 * k + 1) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1)
    (hw_mem : w ∈ b) (hw3 : 3 ≤ w)
    (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x) (hOE_len : O.length + E.length = b.card)
    (hOE_sum : O.sum + E.sum = p + (q - 1) + s)
    (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hwm1_in_E : w - 1 ∈ E) (hep : ep ≤ O.length / 2)
    (hP : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * ep ≤ p)
    (hQ : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * (O.length / 2 - ep) ≤ q - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hO_eq : O.take (O.length / 2) ++ O.drop (O.length / 2) = O := List.take_append_drop _ O
  have hperm : ((O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
      (O.take (O.length / 2)).drop ep).Perm (O ++ E) := by
    have h1 : (O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
        (O.take (O.length / 2)).drop ep = (O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2) := by
      simp only [List.append_assoc, List.take_append_drop]
    rw [h1]
    have p1 : ((O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2)).Perm
        ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E) := by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    have p2 : ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E).Perm
        ((O.take (O.length / 2) ++ O.drop (O.length / 2)) ++ E) :=
      List.Perm.append_right E List.perm_append_comm
    rw [hO_eq] at p2
    exact p1.trans p2
  have hC2 := hasC2_caseB_split (s := s) hO_odd hO_ge3 hO_even hO_pos hE_ev hep
    (by omega) hOE_sum hP hQ
  have hres := finish_black_leaf_from_CQ (by omega)
    (Or.inl (List.mem_append_right _ hwm1_in_E))
    (by rw [Multiset.coe_eq_coe.mpr hperm]; exact hOE_coe) hw_mem hC2
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
  · rw [hx, show q - 1 + 1 = q by omega]
  · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]

private lemma caseB_finish_p {d p q s k w ep : ℕ} {b : Multiset ℕ} {O E : List ℕ}
    (hd : d = 2 * k + 1) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1)
    (hw_mem : w ∈ b) (hw3 : 3 ≤ w)
    (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x) (hOE_len : O.length + E.length = b.card)
    (hOE_sum : O.sum + E.sum = p + (q - 1) + s)
    (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hwm1_in_E : w - 1 ∈ E) (hep : ep ≤ O.length / 2)
    (hP : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * ep ≤ p - 1)
    (hQ : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * (O.length / 2 - ep) ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hO_eq : O.take (O.length / 2) ++ O.drop (O.length / 2) = O := List.take_append_drop _ O
  have hperm : ((O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
      (O.take (O.length / 2)).drop ep).Perm (O ++ E) := by
    have h1 : (O.drop (O.length / 2) ++ E) ++ (O.take (O.length / 2)).take ep ++
        (O.take (O.length / 2)).drop ep = (O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2) := by
      simp only [List.append_assoc, List.take_append_drop]
    rw [h1]
    have p1 : ((O.drop (O.length / 2) ++ E) ++ O.take (O.length / 2)).Perm
        ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E) := by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    have p2 : ((O.drop (O.length / 2) ++ O.take (O.length / 2)) ++ E).Perm
        ((O.take (O.length / 2) ++ O.drop (O.length / 2)) ++ E) :=
      List.Perm.append_right E List.perm_append_comm
    rw [hO_eq] at p2
    exact p1.trans p2
  have hC2 := hasC2_caseB_split (s := s) hO_odd hO_ge3 hO_even hO_pos hE_ev hep
    (by omega) (by omega) hP hQ
  have hres := finish_black_leaf_from_C_on_P (by omega)
    (List.mem_append_right _ hwm1_in_E)
    (by rw [Multiset.coe_eq_coe.mpr hperm]; exact hOE_coe) hw_mem hC2
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
  · rw [hx, show p - 1 + 1 = p by omega]
  · rw [hz, show ((p - 1) + q + s) / 2 = k by omega]

private lemma realizable_c2_odd_caseB_zero {d p q s k w : ℕ} {b : Multiset ℕ} {O E : List ℕ}
    (hd : d = 2 * k + 1) (hb : Branch d b)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1) (hb2 : ∀ x ∈ b, 2 ≤ x)
    (hspec : ¬ ((∀ x ∈ b, x = 2 ∨ x = 3) ∧ (b.card - (s + 1) < p) ∧
      (p - (b.card - (s + 1))) % 3 = 0))
    (hw_mem : w ∈ b) (hw3 : 3 ≤ w)
    (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hO_len : O.length = (b.filter Odd).card - 1)
    (hO_le_w : ∀ x ∈ O, x ≤ w)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x) (hOE_len : O.length + E.length = b.card)
    (hOE_sum : O.sum + E.sum = p + (q - 1) + s)
    (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2 + E.length < p)
    (htot_eq : ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum = s)
    (hE_wt0 : (E.map (fun y => (y - 1) / 2)).sum = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  set O_small := O.take h
  set r := h + E.length
  have hOs_len : O_small.length = h := by simp [O_small]; omega
  have hw_eq3 : w = 3 := by
    have hmem_m : ((w - 1) - 1) / 2 ∈ E.map (fun y => (y - 1) / 2) :=
      List.mem_map.mpr ⟨w - 1, hwm1_in_E, rfl⟩
    have hle0 := List.le_sum_of_mem hmem_m
    omega
  have hall23 : ∀ x ∈ b, x = 2 ∨ x = 3 := by
    intro x hx
    by_cases hxw : x = w
    · omega
    · have hx_coe : x ∈ (w - 1) ::ₘ b.erase w :=
        Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hxw).mpr hx)
      rw [← hOE_coe, Multiset.mem_coe] at hx_coe
      rcases List.mem_append.mp hx_coe with hxO | hxE
      · have hx3 := hO_ge3 x hxO
        have hxle := hO_le_w x hxO
        omega
      · have hmem_m : (x - 1) / 2 ∈ E.map (fun y => (y - 1) / 2) :=
          List.mem_map.mpr ⟨x, hxE, rfl⟩
        have hle0 := List.le_sum_of_mem hmem_m
        have h2 := hb2 x hx
        omega
  rcases multiset_23_props hall23 with ⟨hsum_23, _, hodd_23⟩
  have hcnt3 : b.count 3 = 2 * s + 1 := by rw [hb.2.1] at hsum_23; omega
  have hho_eq : h = s := by omega
  have hmod_ne : (p - (b.card - (s + 1))) % 3 ≠ 0 := by
    intro hm; exact hspec ⟨hall23, by omega, hm⟩
  have hOs_all3 : ∀ x ∈ O_small, x = 3 := by
    intro x hx
    have hxO : x ∈ O := List.mem_of_mem_take hx
    have hx3 := hO_ge3 x hxO
    have hxle := hO_le_w x hxO
    omega
  have hwt_take : ∀ ep ≤ h, ((O_small.take ep).map (fun x => (x - 1) / 2)).sum = ep := by
    intro ep hep
    have hlen : (O_small.take ep).length = ep := by simp [hOs_len]; omega
    have hmap : (O_small.take ep).map (fun x => (x - 1) / 2) = List.replicate ep 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by rw [List.length_map, hlen], fun y hy => ?_⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [hOs_all3 x (List.mem_of_mem_take hx)]
    rw [hmap]; simp
  have hPQ_wt : ∀ ep, ((O_small.take ep).map (fun x => (x - 1) / 2)).sum +
      ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum = s := by
    intro ep; rw [← List.sum_append, ← List.map_append, List.take_append_drop]; exact htot_eq
  have hpr_le : p - r ≤ 3 * h := by omega
  by_cases hpm : (p - r) % 3 = 0
  · set ep := (p - r) / 3
    have hep_le : ep ≤ h := Nat.div_le_of_le_mul (by omega)
    have hP := hwt_take ep hep_le
    have hQ : ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum = s - ep := by
      have := hPQ_wt ep; rw [hP] at this; exact Nat.eq_sub_of_add_eq' this
    have h3ep : 3 * ep = p - r := by
      have hdiv_arith : ∀ m : ℕ, m % 3 = 0 → 3 * (m / 3) = m := fun _ _ => by omega
      exact hdiv_arith (p - r) hpm
    have hP_le : ep + r + 2 * ep ≤ p := by
      clear hpm hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ; omega
    have hQ_le : (s - ep) + r + 2 * (h - ep) ≤ q - 1 := by
      clear hpm hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ; omega
    exact caseB_finish_q hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
      hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep_le
      (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum + r + 2 * ep ≤ p; rw [hP]; exact hP_le)
      (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum + r + 2 * (h - ep) ≤ q - 1; rw [hQ]; exact hQ_le)
  · have hrb : b.card - (s + 1) = r - 1 := by omega
    rw [hrb] at hmod_ne
    have hpm1 : (p - 1 - r) % 3 = 0 := by
      have hmod_arith : ∀ a c : ℕ, 1 ≤ c → c < a →
          (a - (c - 1)) % 3 ≠ 0 → (a - c) % 3 ≠ 0 → (a - 1 - c) % 3 = 0 := by
        intro a c _ _ _ _; omega
      exact hmod_arith p r (by omega) hr_lt hmod_ne hpm
    set ep := (p - 1 - r) / 3
    have hep_le : ep ≤ h := Nat.div_le_of_le_mul (by omega)
    have hP := hwt_take ep hep_le
    have hQ : ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum = s - ep := by
      have := hPQ_wt ep; rw [hP] at this; exact Nat.eq_sub_of_add_eq' this
    have h3ep : 3 * ep = p - 1 - r := by
      have hdiv_arith : ∀ m : ℕ, m % 3 = 0 → 3 * (m / 3) = m := fun _ _ => by omega
      exact hdiv_arith (p - 1 - r) hpm1
    have hP_le : ep + r + 2 * ep ≤ p - 1 := by
      clear hpm hpm1 hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ; omega
    have hQ_le : (s - ep) + r + 2 * (h - ep) ≤ q := by
      clear hpm hpm1 hmod_ne hspec hOE_coe hwt_take hPQ_wt hP hQ; omega
    exact caseB_finish_p hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
      hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep_le
      (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum + r + 2 * ep ≤ p - 1; rw [hP]; exact hP_le)
      (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum + r + 2 * (h - ep) ≤ q; rw [hQ]; exact hQ_le)

private lemma realizable_c2_odd_caseB_pos {d p q s k w Δ : ℕ} {b : Multiset ℕ} {O E : List ℕ}
    (hd : d = 2 * k + 1) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1)
    (hw_mem : w ∈ b) (hw3 : 3 ≤ w)
    (hO_sort : O.Pairwise (· ≤ ·)) (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hO_le_w : ∀ x ∈ O, x ≤ w)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x) (hOE_len : O.length + E.length = b.card)
    (hOE_sum : O.sum + E.sum = p + (q - 1) + s)
    (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2 + E.length < p)
    (htot_le : ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum ≤ s)
    (hΔ_def : Δ = s - ((O.take (O.length / 2)).map (fun x => (x - 1) / 2)).sum)
    (hΔ_eq : Δ = (((O.drop (O.length / 2)).map (fun x => (x - 1) / 2)).sum - O.length / 2) +
      (E.map (fun x => (x - 1) / 2)).sum)
    (hΔ1 : 1 ≤ Δ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  set O_small := O.take h
  set O_big := O.drop h
  set r := h + E.length
  set tot_wt := (O_small.map (fun x => (x - 1) / 2)).sum
  have hOs_len : O_small.length = h := by simp [O_small]; omega
  have hOb_len : O_big.length = h := by simp [O_big]; omega
  have hPQ_wt : ∀ ep, ((O_small.take ep).map (fun x => (x - 1) / 2)).sum +
      ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum = tot_wt := by
    intro ep; rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hstep_wt : ∀ i (hi : i < O_small.length), (O_small[i] - 1) / 2 ≤ Δ := by
    intro i hi
    set u := (O_small[i] - 1) / 2
    have hOsi_mem : O_small[i] ∈ O := List.mem_of_mem_take (List.getElem_mem hi)
    have hOsi_le_w : O_small[i] ≤ w := hO_le_w _ hOsi_mem
    have hE_wt_ge : u - 1 ≤ (E.map (fun x => (x - 1) / 2)).sum := by
      have hmem_m : ((w - 1) - 1) / 2 ∈ E.map (fun x => (x - 1) / 2) :=
        List.mem_map.mpr ⟨w - 1, hwm1_in_E, rfl⟩
      have hle_sum := List.le_sum_of_mem hmem_m
      have : u - 1 ≤ ((w - 1) - 1) / 2 := by omega
      omega
    have hOb_ge_u : ∀ x ∈ O_big, u ≤ (x - 1) / 2 := by
      intro x hx
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      have hj_len : h + j < O.length := by simp [O_big] at hj; omega
      have hi_lt : i < h + j := by omega
      have hle := list_getElem_mono_of_pairwise hO_sort (Nat.le_of_lt hi_lt) hj_len
      have hu_eq : u = (O[i]'(by omega) - 1) / 2 := by simp [u, O_small]
      have hdrop : O_big[j] = O[h + j]'hj_len := List.getElem_drop
      rw [hdrop, hu_eq]; omega
    have hOb_sum_ge : h * u ≤ (O_big.map (fun x => (x - 1) / 2)).sum := by
      have := list_map_wt_sum_ge hOb_ge_u; rwa [hOb_len] at this
    have h1 : h * (u - 1) ≤ (O_big.map (fun x => (x - 1) / 2)).sum - h := by
      have hmul : h * (u - 1) + h = h * u := by
        have hu1 : 1 ≤ u := by have := hO_ge3 _ hOsi_mem; omega
        rw [← Nat.mul_succ, show (u - 1).succ = u by omega]
      omega
    have hpos_h : 1 ≤ h := by omega
    have h2 : u - 1 ≤ (O_big.map (fun x => (x - 1) / 2)).sum - h := by
      have : 1 * (u - 1) ≤ h * (u - 1) := Nat.mul_le_mul_right _ hpos_h
      omega
    omega
  set B := p - r
  by_cases hB_le_Δ : B ≤ Δ
  · exact caseB_finish_q hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
      hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E (Nat.zero_le _)
      (by simp only [List.take_zero, List.map_nil, List.sum_nil]; change 0 + r + 2 * 0 ≤ p; omega)
      (by simp only [List.drop_zero]; change tot_wt + r + 2 * (h - 0) ≤ q - 1; omega)
  · set A := B - Δ
    have hhi : A ≤ tot_wt + 2 * O_small.length := by rw [hOs_len]; omega
    rcases prefix_hit_two_windows (L := O_small) (A := A) (B := B)
        (by omega) (by omega) hhi (fun i hi => by have := hstep_wt i hi; omega) with
      ⟨ep, hep_le, hwin1 | hwin2⟩
    · have hep : ep ≤ h := by omega
      have hPQ := hPQ_wt ep
      exact caseB_finish_q hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
        hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep
        (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum + r + 2 * ep ≤ p; omega)
        (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum + r + 2 * (h - ep) ≤ q - 1; omega)
    · have hep : ep ≤ h := by omega
      have hPQ := hPQ_wt ep
      exact caseB_finish_p hd hp3 hpq hd_eq hnb_eq hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos
        hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hep
        (by change ((O_small.take ep).map (fun x => (x - 1) / 2)).sum + r + 2 * ep ≤ p - 1; omega)
        (by change ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum + r + 2 * (h - ep) ≤ q; omega)

private lemma realizable_c2_odd_caseB {d p q s k w : ℕ} {b : Multiset ℕ} {O E : List ℕ}
    (hd : d = 2 * k + 1) (hb : Branch d b)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1) (hb2 : ∀ x ∈ b, 2 ≤ x)
    (hspec : ¬ ((∀ x ∈ b, x = 2 ∨ x = 3) ∧ (b.card - (s + 1) < p) ∧
      (p - (b.card - (s + 1))) % 3 = 0))
    (hw_mem : w ∈ b) (hw_odd : Odd w) (hw3 : 3 ≤ w)
    (hw_max : ∀ y ∈ b.filter Odd, y ≤ w)
    (hO_sort : O.Pairwise (· ≤ ·)) (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hO_len : O.length = (b.filter Odd).card - 1)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x) (hOE_len : O.length + E.length = b.card)
    (hOE_sum : O.sum + E.sum = p + (q - 1) + s)
    (hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = (w - 1) ::ₘ b.erase w)
    (hwm1_in_E : w - 1 ∈ E) (hr_lt : O.length / 2 + E.length < p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwm1_ev : Even (w - 1) := by rcases hw_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  have hOb_len : (O.drop h).length = h := by simp; omega
  have hO_eq : O.take h ++ O.drop h = O := List.take_append_drop h O
  have hO_pos1 : ∀ x ∈ O, 1 ≤ x := fun x hx => by have := hO_ge3 x hx; omega
  have hE_pos1 : ∀ x ∈ E, 1 ≤ x := fun x hx => by have := (hE_ev x hx).2; omega
  have hO_wt := list_wt_identity hO_pos1
  have hE_wt := list_wt_identity hE_pos1
  have hO_fe : (O.filter (fun x => decide (Even x))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp [Nat.not_even_iff_odd.mpr (hO_odd x hx)]
  have hE_fe : (E.filter (fun x => decide (Even x))).length = E.length := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev x hx).1)]
  have hwt_tot : (O.map (fun x => (x - 1) / 2)).sum +
      (E.map (fun x => (x - 1) / 2)).sum = s + h := by omega
  have hO_wt_split : ((O.take h).map (fun x => (x - 1) / 2)).sum +
      ((O.drop h).map (fun x => (x - 1) / 2)).sum = (O.map (fun x => (x - 1) / 2)).sum := by
    rw [← List.sum_append, ← List.map_append, hO_eq]
  have hOb_wt_ge : h ≤ ((O.drop h).map (fun x => (x - 1) / 2)).sum := by
    have h1 := list_map_wt_sum_ge (L := O.drop h) (m := 1)
      (fun x hx => by have := hO_ge3 x (List.mem_of_mem_drop hx); omega)
    rw [hOb_len, mul_one] at h1; exact h1
  have htot_le_s : ((O.take h).map (fun x => (x - 1) / 2)).sum ≤ s := by omega
  set Δ := s - ((O.take h).map (fun x => (x - 1) / 2)).sum
  have hΔ_eq : Δ = (((O.drop h).map (fun x => (x - 1) / 2)).sum - h) +
      (E.map (fun x => (x - 1) / 2)).sum := by omega
  have hO_le_w : ∀ x ∈ O, x ≤ w := by
    intro x hx
    have hx_coe : x ∈ (((O ++ E : List ℕ) : Multiset ℕ)) :=
      Multiset.mem_coe.mpr (List.mem_append_left E hx)
    rw [hOE_coe] at hx_coe
    rcases Multiset.mem_cons.mp hx_coe with rfl | hxer
    · exact absurd (hO_odd _ hx) (Nat.not_odd_iff_even.mpr hwm1_ev)
    · exact hw_max x (Multiset.mem_filter.mpr ⟨Multiset.mem_of_mem_erase hxer, hO_odd x hx⟩)
  by_cases hΔ0 : Δ = 0
  · exact realizable_c2_odd_caseB_zero hd hb hp3 hpq hs2 hd_eq hnb_eq hb2 hspec
      hw_mem hw3 hO_odd hO_ge3 hO_even hO_pos hO_len hO_le_w
      hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hr_lt
      (by change ((O.take h).map (fun x => (x - 1) / 2)).sum = s; omega) (by omega)
  · exact realizable_c2_odd_caseB_pos (Δ := Δ) hd hp3 hpq hs2 hd_eq hnb_eq
      hw_mem hw3 hO_sort hO_odd hO_ge3 hO_even hO_pos hO_le_w
      hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E hr_lt htot_le_s rfl hΔ_eq (by omega)

private lemma realizable_c2_odd_case1 {d p q s k : ℕ} {b : Multiset ℕ}
    (hd : d = 2 * k + 1) (hb : Branch d b)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1) (hb4 : 4 ≤ b.card)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (ho1 : (b.filter Odd).card = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hev_ne : b.filter Even ≠ 0 := by
    intro h0
    have htot : (b.filter Odd).card + (b.filter Even).card = b.card := by
      have := Multiset.filter_add_not Odd b
      have hnot : b.filter (fun x => ¬ Odd x) = b.filter Even := by
        congr 1; funext x; exact propext Nat.not_odd_iff_even
      rw [hnot] at this
      have hc := congrArg Multiset.card this
      simpa [Multiset.card_add] using hc
    rw [h0, Multiset.card_zero] at htot; omega
  rcases multiset_min_exists hev_ne with ⟨w, hw_ev_mem, hw_min⟩
  have hw_mem : w ∈ b := (Multiset.mem_filter.mp hw_ev_mem).1
  have hw_ev : Even w := (Multiset.mem_filter.mp hw_ev_mem).2
  have hw2 : 2 ≤ w := hb2 w hw_mem
  have hodd_ne : b.filter Odd ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at ho1; omega
  rcases Multiset.exists_mem_of_ne_zero hodd_ne with ⟨v, hv_odd_mem⟩
  have hv_mem : v ∈ b := (Multiset.mem_filter.mp hv_odd_mem).1
  have hv_odd : Odd v := (Multiset.mem_filter.mp hv_odd_mem).2
  have hv3 : 3 ≤ v := by have := hb2 v hv_mem; rcases hv_odd with ⟨m, rfl⟩; omega
  have hw_ne_v : w ≠ v := fun h => by subst h; exact Nat.not_odd_iff_even.mpr hw_ev hv_odd
  have hv_mem_er : v ∈ b.erase w := (Multiset.mem_erase_of_ne hw_ne_v.symm).mpr hv_mem
  set E_m := (b.erase w).erase v
  set E := E_m.sort (· ≤ ·)
  have hE_ev : ∀ x ∈ E, Even x ∧ w ≤ x := by
    intro x hx
    have hx' : x ∈ E_m := (Multiset.mem_sort _).mp hx
    have hx_er : x ∈ b.erase w := Multiset.mem_of_mem_erase hx'
    have hxb : x ∈ b := Multiset.mem_of_mem_erase hx_er
    have hx_ne_v : x ≠ v := by
      intro hxv; subst hxv
      have hcnt1 : b.count x = 1 := by
        have h1 : (b.filter Odd).card = 1 := ho1
        have hsub : Multiset.replicate (b.count x) x ≤ b.filter Odd := by
          rw [Multiset.le_iff_count]; intro y
          by_cases hy : y = x
          · subst hy; simp [hv_odd]
          · simp [Multiset.count_replicate, Ne.symm hy]
        have hle := Multiset.card_le_card hsub
        simp at hle
        have hpos := Multiset.count_pos.mpr hv_mem
        omega
      have hcnt_er : (b.erase w).count x = 1 := by
        rw [Multiset.count_erase_of_ne hw_ne_v.symm]; exact hcnt1
      have hcnt_e : E_m.count x = 0 := by
        simp [E_m, Multiset.count_erase_self, hcnt_er]
      have := Multiset.count_pos.mpr hx'; omega
    have hxe : Even x := by
      by_contra hno
      have hxo := Nat.not_even_iff_odd.mp hno
      have hx_in : x ∈ b.filter Odd := Multiset.mem_filter.mpr ⟨hxb, hxo⟩
      have hle2 : 2 ≤ (b.filter Odd).card := by
        have hmem2 : v ∈ (b.filter Odd).erase x :=
          (Multiset.mem_erase_of_ne hx_ne_v.symm).mpr hv_odd_mem
        have h1 := Multiset.card_erase_add_one hx_in
        have h2 : 1 ≤ ((b.filter Odd).erase x).card :=
          Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
        omega
      omega
    exact ⟨hxe, hw_min x (Multiset.mem_filter.mpr ⟨hxb, hxe⟩)⟩
  have hE_ev2 : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => ⟨(hE_ev x hx).1, by have := (hE_ev x hx).2; omega⟩
  have hE_len : E.length = b.card - 2 := by
    have h1 : E.length = E_m.card := Multiset.length_sort _
    have h2 : E_m.card + 1 = (b.erase w).card := Multiset.card_erase_add_one hv_mem_er
    have h3 := Multiset.card_erase_add_one hw_mem
    omega
  have hb2_eq : ((([min (w - 1) v, max (w - 1) v] ++ E : List ℕ) : Multiset ℕ)) =
      (w - 1) ::ₘ b.erase w := by
    have hEm_coe : (E : Multiset ℕ) = E_m := E_m.sort_eq (· ≤ ·)
    have hpair : ([min (w - 1) v, max (w - 1) v] : Multiset ℕ) = (w - 1) ::ₘ {v} := by
      by_cases hle : w - 1 ≤ v
      · rw [min_eq_left hle, max_eq_right hle]; rfl
      · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
        exact Multiset.cons_swap v (w - 1) 0
    rw [← Multiset.coe_add, hEm_coe]
    change ([min (w - 1) v, max (w - 1) v] : Multiset ℕ) + E_m = (w - 1) ::ₘ b.erase w
    rw [hpair]
    have hve : v ::ₘ E_m = b.erase w := Multiset.cons_erase hv_mem_er
    rw [← hve]; simp only [← Multiset.singleton_add]; abel
  have hO_odd : ∀ x ∈ ([min (w - 1) v, max (w - 1) v] : List ℕ), Odd x := by
    have hwm1 : Odd (w - 1) := by rcases hw_ev with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · by_cases hle : w - 1 ≤ v
      · rw [min_eq_left hle]; exact hwm1
      · rw [min_eq_right (le_of_not_ge hle)]; exact hv_odd
    · by_cases hle : w - 1 ≤ v
      · rw [max_eq_right hle]; exact hv_odd
      · rw [max_eq_left (le_of_not_ge hle)]; exact hwm1
  have hObig3 : ∀ x ∈ ([min (w - 1) v, max (w - 1) v] : List ℕ).drop 1, 3 ≤ x := by
    intro x hx; simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton] at hx
    subst hx; exact le_trans hv3 (le_max_right _ _)
  have hsum_OE : ([min (w - 1) v, max (w - 1) v] : List ℕ).sum + E.sum = p + (q - 1) + s := by
    have h1 := congrArg Multiset.sum hb2_eq
    rw [← Multiset.coe_add, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe] at h1
    have h2 := Multiset.sum_erase hw_mem
    rw [hb.2.1] at h2
    rw [Multiset.sum_cons] at h1; omega
  by_cases hp_le : p ≤ b.card - 1
  · rcases hasC2_midpoint_caseA (p₂ := p) (q₂ := q - 1) (s := s)
        (O := [min (w - 1) v, max (w - 1) v]) (E := E)
        hO_odd ⟨1, rfl⟩ (by simp) (by simpa using hObig3) hE_ev2 (by simp [hE_len]; omega) (by omega)
        (by simp [hE_len]; omega) hsum_OE with ⟨C, Q, hperm, hC2⟩
    have hmem : w - 1 ∈ C ∨ w - 1 ∈ Q := by
      have hm : w - 1 ∈ [min (w - 1) v, max (w - 1) v] ++ E := by
        by_cases hle : w - 1 ≤ v
        · simp [min_eq_left hle]
        · simp [max_eq_left (le_of_not_ge hle)]
      exact List.mem_append.mp (hperm.mem_iff.mpr hm)
    have hres := finish_black_leaf_from_CQ hw2 hmem
      (by rw [List.append_nil, Multiset.coe_eq_coe.mpr hperm]; exact hb2_eq) hw_mem hC2
    rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
    · rw [hx, show q - 1 + 1 = q by omega]
    · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]
  · set m_lo := min (w - 1) v
    set m_hi := max (w - 1) v
    set C := m_hi :: E
    set Q := [m_lo]
    have hC_len : C.length = b.card - 1 := by simp [C, hE_len]; omega
    have hC2 : ∀ x ∈ C, 2 ≤ x := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hxe
      · exact le_trans (by omega : 2 ≤ 3) (le_trans hv3 (le_max_right _ _))
      · exact (hE_ev2 x hxe).2
    have hQ1 : ∀ x ∈ Q, 1 ≤ x := by
      intro x hx; simp only [Q, List.mem_singleton] at hx; subst hx
      have := hO_odd m_lo (by simp [m_lo]); rcases this with ⟨t, ht⟩; omega
    have hC_odd : (C.filter (fun x => decide (Odd x))).length = 1 := by
      have h1 : (E.filter (fun x => decide (Odd x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev2 x hx).1]
      have hm : Odd m_hi := hO_odd m_hi (by simp [m_hi])
      simp [C, decide_eq_true hm, h1]
    have hQ_odd : (Q.filter (fun x => decide (Odd x))).length = 1 := by
      have hm : Odd m_lo := hO_odd m_lo (by simp [m_lo])
      simp [Q, decide_eq_true hm]
    have hperm : (C ++ [] ++ Q).Perm ([m_lo, m_hi] ++ E) := by
      simp only [C, Q, List.append_nil]
      simpa using List.perm_append_singleton m_lo (m_hi :: E)
    have hs_bound : 4 * ((m_lo - 1) / 2) ≤ s + 1 ∧ (v ≠ w - 1 → 4 * ((m_lo - 1) / 2) ≤ s) := by
      by_cases hw2_eq : w = 2
      · have : m_lo = 1 := by simp [m_lo, hw2_eq]; omega
        rw [this]; exact ⟨by omega, fun _ => by omega⟩
      · have hw4 : 4 ≤ w := by rcases hw_ev with ⟨m, rfl⟩; omega
        have hwt_E : E.length * ((w - 2) / 2) ≤ (E.map (fun x => (x - 1) / 2)).sum :=
          list_map_wt_sum_ge (fun x hx => by have := (hE_ev x hx).2; omega)
        have hE_wt_id := list_wt_identity (L := E) (fun x hx => by have := (hE_ev2 x hx).2; omega)
        have hE_fe : (E.filter (fun x => decide (Even x))).length = E.length := by
          rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hE_ev2 x hx).1)]
        have hE_wteq : 2 * (E.map (fun x => (x - 1) / 2)).sum + 2 * E.length = E.sum := by omega
        have hsum_m : m_lo + m_hi + E.sum = p + (q - 1) + s := by
          simpa [List.sum_cons, List.sum_nil, add_assoc] using hsum_OE
        have h2 : 2 * ((m_lo - 1) / 2) + 1 = m_lo := by
          rcases hO_odd m_lo (by simp [m_lo]) with ⟨t, ht⟩; omega
        have h3 : 2 * ((m_hi - 1) / 2) + 1 = m_hi := by
          rcases hO_odd m_hi (by simp [m_hi]) with ⟨t, ht⟩; omega
        have hE2 : 2 ≤ E.length := by omega
        have h4 : 2 * ((w - 2) / 2) ≤ (E.map (fun x => (x - 1) / 2)).sum :=
          le_trans (Nat.mul_le_mul_right _ hE2) hwt_E
        by_cases hle : w - 1 ≤ v
        · have hmlo : m_lo = w - 1 := min_eq_left hle
          have hmhi : m_hi = v := max_eq_right hle
          have h6 : (m_lo - 1) / 2 ≤ (m_hi - 1) / 2 := by rw [hmlo, hmhi]; omega
          have h7 : (m_lo - 1) / 2 = (w - 2) / 2 := by rw [hmlo]; omega
          refine ⟨by omega, fun hne => ?_⟩
          have h8 : (m_lo - 1) / 2 + 1 ≤ (m_hi - 1) / 2 := by
            rw [hmlo, hmhi]; rcases hw_ev with ⟨a, ha⟩; rcases hv_odd with ⟨b0, hb0⟩; omega
          omega
        · have hmlo : m_lo = v := min_eq_right (le_of_not_ge hle)
          have hmhi : m_hi = w - 1 := max_eq_left (le_of_not_ge hle)
          have h6 : (m_lo - 1) / 2 + 1 ≤ (w - 2) / 2 := by
            rw [hmlo]; rcases hw_ev with ⟨a, ha⟩; rcases hv_odd with ⟨b0, hb0⟩; omega
          have h7 : (m_hi - 1) / 2 = (w - 2) / 2 := by rw [hmhi]; omega
          exact ⟨by omega, fun _ => by omega⟩
    by_cases hq_ok : (m_lo - 1) / 2 + C.length + 2 ≤ q - 1
    · have hC2_res : HasC2List (p + (q - 1) + s) p (q - 1) s C [] Q :=
        hasC2_of_CPQ_wt (by simp [C]) hC2 (by simp) hQ1 (fun h => absurd rfl h)
          (fun _ => ⟨m_lo, by simp [Q], hO_odd m_lo (by simp [m_lo])⟩)
          (by simp [hC_len]; omega) (by simp [Q]; omega)
          (by simp [hC_odd, hQ_odd]) (by simp [Q, hC_len]; omega)
          (by have := hperm.sum_eq; simp only [List.sum_append, List.sum_nil] at this ⊢; omega)
      have hmem : w - 1 ∈ C ∨ w - 1 ∈ Q := by
        by_cases hle : w - 1 ≤ v
        · exact Or.inr (by simp [Q, m_lo, min_eq_left hle])
        · exact Or.inl (by simp [C, m_hi, max_eq_left (le_of_not_ge hle)])
      have hres := finish_black_leaf_from_CQ hw2 hmem
        (by rw [Multiset.coe_eq_coe.mpr hperm]; exact hb2_eq) hw_mem hC2_res
      rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
      · rw [hx, show q - 1 + 1 = q by omega]
      · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]
    · have hv_eq : v = w - 1 := by by_contra hne; have := hs_bound.2 hne; omega
      have hC2_res : HasC2List (p + (q - 1) + s) p (q - 1) s C Q [] :=
        hasC2_of_CPQ_wt (by simp [C]) hC2 hQ1 (by simp)
          (fun _ => ⟨m_lo, by simp [Q], hO_odd m_lo (by simp [m_lo])⟩)
          (fun h => absurd rfl h)
          (by simp [Q, hC_len]; omega) (by simp [hC_len]; omega)
          (by simp [hC_odd, hQ_odd]) (by simp [Q, hC_len]; omega)
          (by have := hperm.sum_eq; simp only [List.sum_append, List.sum_nil] at this ⊢; omega)
      have hperm_P : (C ++ Q ++ []).Perm ([m_lo, m_hi] ++ E) := by
        simpa [List.append_nil] using hperm
      have hmem : w - 1 ∈ C ∨ w - 1 ∈ ([] : List ℕ) :=
        Or.inl (by simp [C, m_hi, hv_eq])
      have hres := finish_black_leaf_from_CQ hw2 hmem
        (by rw [Multiset.coe_eq_coe.mpr hperm_P]; exact hb2_eq) hw_mem hC2_res
      rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
      · rw [hx, show q - 1 + 1 = q by omega]
      · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]

private lemma realizable_c2_odd_case2a {d p q s k : ℕ} {b : Multiset ℕ}
    (hd : d = 2 * k + 1) (hb : Branch d b)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hnb_eq : 2 * b.card + s = p + q - 1)
    (hb23 : ∀ x ∈ b, x = 2 ∨ x = 3)
    (hr_lt : b.card - (s + 1) < p) (hmod3 : (p - (b.card - (s + 1))) % 3 = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases multiset_23_props hb23 with ⟨hsum_23, hcard_23, _⟩
  have hcnt3 : b.count 3 = 2 * s + 1 := by rw [hb.2.1] at hsum_23; omega
  have h2mem : 2 ∈ b := by
    by_contra h2n
    have hall3 : ∀ x ∈ b, 3 ∣ x := by
      intro x hx; rcases hb23 x hx with rfl | rfl
      · exact absurd hx h2n
      · exact dvd_refl 3
    have hg3 : 3 ∣ b.gcd := Multiset.dvd_gcd.mpr hall3
    rw [hb.2.2.2] at hg3
    have := Nat.le_of_dvd (by omega) hg3; omega
  set m2 := b.count 2
  have hm2_pos : 1 ≤ m2 := Multiset.count_pos.mpr h2mem
  have hm2_eq : m2 + (2 * s + 1) = b.card := by omega
  set r := b.card - (s + 1)
  set ep := (p - r) / 3
  set eq := (s + 1) - ep
  have hep_le : ep ≤ s := by omega
  have heq_pos : 1 ≤ eq := by omega
  set C := List.replicate (s + 1) 3 ++ List.replicate (m2 - 1) 2
  set P := List.replicate ep 3
  set Q := 1 :: List.replicate (eq - 1) 3
  have hC_len : C.length = r := by simp [C, r]; omega
  have hP_len : P.length = ep := by simp [P]
  have hQ_len : Q.length = eq := by simp [Q]; omega
  have hP_wt : (P.map (fun x => (x - 1) / 2)).sum = ep := by simp [P]
  have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum = eq - 1 := by simp [Q]
  have hb_rep : b = Multiset.replicate (2 * s + 1) 3 + Multiset.replicate m2 2 := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx3 : x = 3
    · subst hx3; simp [hcnt3]
    · by_cases hx2 : x = 2
      · subst hx2; simp [m2]
      · simp [Ne.symm hx3, Ne.symm hx2]
        intro hxm; rcases hb23 x hxm with h | h <;> contradiction
  have hb2_eq : (((C ++ P ++ Q : List ℕ) : Multiset ℕ)) = 1 ::ₘ b.erase 2 := by
    have hber : b.erase 2 = Multiset.replicate (2 * s + 1) 3 + Multiset.replicate (m2 - 1) 2 := by
      rw [hb_rep, Multiset.erase_add_right_pos _ (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)]
      congr 1
      conv_lhs => rw [show m2 = (m2 - 1) + 1 by omega, Multiset.replicate_succ]
      exact Multiset.erase_cons_head 2 _
    rw [hber]
    simp only [C, P, Q, ← Multiset.coe_add]
    have hcoe : ∀ n a : ℕ, ((List.replicate n a : List ℕ) : Multiset ℕ) = Multiset.replicate n a :=
      fun n a => rfl
    simp only [hcoe]
    have h3sum : Multiset.replicate (s + 1) 3 + Multiset.replicate ep 3 +
        Multiset.replicate (eq - 1) 3 = Multiset.replicate (2 * s + 1) 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    rw [← h3sum]; simp only [← Multiset.singleton_add]; abel
  have hC2_res : HasC2List (p + (q - 1) + s) p (q - 1) s C P Q :=
    hasC2_of_CPQ_wt (by simp [C])
      (fun x hx => by simp [C] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (fun x hx => by simp [P] at hx; omega)
      (fun x hx => by simp [Q] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
      (fun hne => by
        have hep_pos : 0 < ep := by
          by_contra h0
          apply hne; simp [P]; omega
        exact ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, ⟨1, rfl⟩⟩)
      (fun _ => ⟨1, by simp [Q], ⟨0, rfl⟩⟩)
      (by rw [hP_wt, hC_len, hP_len]; omega)
      (by rw [hQ_wt, hC_len, hQ_len]; omega)
      (by
        have hd2 : decide (Odd 2) = false := by decide
        have hd3 : decide (Odd 3) = true := by decide
        have hC_o : (C.filter (fun x => decide (Odd x))).length = s + 1 := by
          simp [C, List.filter_append, hd2, hd3]
        have hP_o : (P.filter (fun x => decide (Odd x))).length = ep := by
          simp [P, hd3]
        have hQ_o : (Q.filter (fun x => decide (Odd x))).length = eq := by
          simp [Q, hd3]; omega
        omega)
      (by rw [hC_len, hP_len, hQ_len]; omega)
      (by simp [C, P, Q]; omega)
  have hres := finish_black_leaf_from_CQ (w := 2) (by omega)
    (Or.inr (by simp [Q])) hb2_eq h2mem hC2_res
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
  · rw [hx, show q - 1 + 1 = q by omega]
  · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]

/-- Main theorem for Section 1B (`c = 1 ::ₘ 2^k`, `1 ∉ b`, `d = 2k + 1`). -/
private lemma realizable_c2_odd {d p q s k : ℕ} {b : Multiset ℕ}
    (hd : d = 2 * k + 1) (hb : Branch d b)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hb_card : b.card + (k + 1) = p + q) (hb4 : 4 ≤ b.card)
    (hb2 : ∀ x ∈ b, 2 ≤ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hnb_eq : 2 * b.card + s = p + q - 1 := by omega
  have hodd_b_odd : Odd (b.filter Odd).card := by
    have hsum_mod : b.sum % 2 = (b.filter Odd).card % 2 := by
      clear hb hd_eq hb_card hb4 hb2 hnb_eq
      induction b using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.sum_cons]
        by_cases ho : Odd a
        · rw [Multiset.filter_cons_of_pos t ho, Multiset.card_cons]; rcases ho with ⟨m, rfl⟩; omega
        · rw [Multiset.filter_cons_of_neg t ho]; have he := Nat.not_odd_iff_even.mp ho; rcases he with ⟨m, rfl⟩; omega
    rw [hb.2.1, hd] at hsum_mod
    exact Nat.odd_iff.mpr (by omega)
  by_cases ho1 : (b.filter Odd).card = 1
  · exact realizable_c2_odd_case1 hd hb hp3 hpq hs2 hd_eq hnb_eq hb4 hb2 ho1
  · have ho3 : 3 ≤ (b.filter Odd).card := by rcases hodd_b_odd with ⟨m, hm⟩; omega
    by_cases hspec : (∀ x ∈ b, x = 2 ∨ x = 3) ∧ (b.card - (s + 1) < p) ∧
        (p - (b.card - (s + 1))) % 3 = 0
    · exact realizable_c2_odd_case2a hd hb hp3 hpq hs2 hd_eq hnb_eq hspec.1 hspec.2.1 hspec.2.2
    · have hodd_ne : b.filter Odd ≠ 0 := by
        intro h0; rw [h0, Multiset.card_zero] at ho3; omega
      rcases multiset_max_exists hodd_ne with ⟨w, hw_odd_mem, hw_max⟩
      have hw_mem : w ∈ b := (Multiset.mem_filter.mp hw_odd_mem).1
      have hw_odd : Odd w := (Multiset.mem_filter.mp hw_odd_mem).2
      have hw3 : 3 ≤ w := by have := hb2 w hw_mem; rcases hw_odd with ⟨m, rfl⟩; omega
      have hwm1_ev : Even (w - 1) ∧ 2 ≤ w - 1 := by rcases hw_odd with ⟨m, rfl⟩; exact ⟨⟨m, by omega⟩, by omega⟩
      set b₂_m := (w - 1) ::ₘ b.erase w
      set L₂ := b₂_m.sort (· ≤ ·)
      set O := L₂.filter (fun x => decide (Odd x))
      set E := L₂.filter (fun x => decide (Even x))
      have hL₂_sort : L₂.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hO_sort : O.Pairwise (· ≤ ·) := hL₂_sort.filter _
      have hOE_perm : (O ++ E).Perm L₂ := (list_perm_partition_odd_even L₂).symm
      have hL₂_coe : (L₂ : Multiset ℕ) = b₂_m := b₂_m.sort_eq (· ≤ ·)
      have hOE_coe : (((O ++ E : List ℕ) : Multiset ℕ)) = b₂_m := by
        rw [Multiset.coe_eq_coe.mpr hOE_perm, hL₂_coe]
      have hO_odd : ∀ x ∈ O, Odd x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hO_ge3 : ∀ x ∈ O, 3 ≤ x := by
        intro x hx
        have hxL : x ∈ b₂_m := by rw [← hL₂_coe]; exact (List.mem_filter.mp hx).1
        rcases Multiset.mem_cons.mp hxL with rfl | hxer
        · exact absurd (hO_odd _ hx) (Nat.not_odd_iff_even.mpr hwm1_ev.1)
        · have h2 := hb2 x (Multiset.mem_of_mem_erase hxer)
          rcases hO_odd x hx with ⟨m, rfl⟩; omega
      have hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x := by
        intro x hx
        have hxe := of_decide_eq_true (List.mem_filter.mp hx).2
        have hxL : x ∈ b₂_m := by rw [← hL₂_coe]; exact (List.mem_filter.mp hx).1
        rcases Multiset.mem_cons.mp hxL with rfl | hxer
        · exact hwm1_ev
        · exact ⟨hxe, hb2 x (Multiset.mem_of_mem_erase hxer)⟩
      have hO_len : O.length = (b.filter Odd).card - 1 := by
        have hcoe_f : ∀ L : List ℕ,
            (L.filter (fun x => decide (Odd x))).length = ((L : Multiset ℕ).filter Odd).card := by
          intro L; induction L with
          | nil => simp
          | cons a t ih =>
            simp only [List.filter_cons]
            by_cases ho : Odd a
            · rw [decide_eq_true ho, if_pos rfl, List.length_cons, multiset_coe_cons_eq,
                Multiset.filter_cons_of_pos (t : Multiset ℕ) ho, Multiset.card_cons, ih]
            · rw [decide_eq_false ho, if_neg Bool.false_ne_true, multiset_coe_cons_eq,
                Multiset.filter_cons_of_neg (t : Multiset ℕ) ho, ih]
        have h1 := hcoe_f L₂
        rw [hL₂_coe] at h1
        change O.length = (b₂_m.filter Odd).card at h1
        rw [h1, Multiset.filter_cons_of_neg _ (Nat.not_odd_iff_even.mpr hwm1_ev.1)]
        have her : (b.erase w).filter Odd = (b.filter Odd).erase w := by
          ext x
          by_cases hx : x = w
          · subst hx; simp [hw_odd, Multiset.count_erase_self]
          · simp [Multiset.count_filter, Multiset.count_erase_of_ne hx]
        rw [her]
        have hce := Multiset.card_erase_add_one hw_odd_mem
        omega
      have hO_even : Even O.length := by rcases hodd_b_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hO_pos : 2 ≤ O.length := by omega
      have hOE_len : O.length + E.length = b.card := by
        have := hOE_perm.length_eq
        rw [List.length_append] at this
        have hce := Multiset.card_erase_add_one hw_mem
        rw [this, Multiset.length_sort, Multiset.card_cons]; omega
      have hOE_sum : O.sum + E.sum = p + (q - 1) + s := by
        have := congrArg Multiset.sum hOE_coe
        rw [← Multiset.coe_add, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe] at this
        have h2 := Multiset.sum_erase hw_mem
        rw [hb.2.1] at h2
        rw [Multiset.sum_cons] at this; omega
      have hwm1_in_E : w - 1 ∈ E := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hwm1_ev.1⟩
        have : w - 1 ∈ b₂_m := Multiset.mem_cons_self _ _
        rwa [← hL₂_coe] at this
      by_cases hp_le : p ≤ O.length / 2 + E.length
      · rcases hasC2_midpoint_caseA (p₂ := p) (q₂ := q - 1) (s := s) (O := O) (E := E)
            hO_odd hO_even hO_pos (fun x hx => hO_ge3 x (List.mem_of_mem_drop hx)) hE_ev
            hp_le (by omega) (by omega) hOE_sum with ⟨C, Q, hperm, hC2⟩
        have hmem : w - 1 ∈ C ∨ w - 1 ∈ Q :=
          List.mem_append.mp (hperm.mem_iff.mpr (List.mem_append_right O hwm1_in_E))
        have hres := finish_black_leaf_from_CQ (by omega) hmem
          (by rw [List.append_nil, Multiset.coe_eq_coe.mpr hperm]; exact hOE_coe) hw_mem hC2
        rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
        refine realizable_cast (by omega) ⟨x, y, z, ?_, hy, ?_, hxyz, htr⟩
        · rw [hx, show q - 1 + 1 = q by omega]
        · rw [hz, show (p + (q - 1) + s) / 2 = k by omega]
      · exact realizable_c2_odd_caseB hd hb hp3 hpq hs2 hd_eq hnb_eq hb2 hspec
          hw_mem hw_odd hw3 hw_max hO_sort hO_odd hO_ge3 hO_even hO_pos hO_len
          hE_ev hOE_len hOE_sum hOE_coe hwm1_in_E (by omega)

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

/-- Shrink a list `L` (all `≥ lo`) down to `L' ≤ L` (all `≥ lo`) by total amount `rem ≤ L.sum - lo * L.length`. -/
private lemma list_shrink_ge (lo : ℕ) (L : List ℕ) (hge : ∀ x ∈ L, lo ≤ x) :
    ∀ (rem : ℕ), rem ≤ L.sum - lo * L.length →
    ∃ L' : List ℕ, List.Forall₂ (· ≤ ·) L' L ∧ (∀ x ∈ L', lo ≤ x) ∧
      L.sum - L'.sum = rem ∧ L'.length = L.length := by
  induction L with
  | nil =>
    intro rem hrem; simp at hrem; subst hrem
    exact ⟨[], List.Forall₂.nil, by simp, rfl, rfl⟩
  | cons a t ih =>
    intro rem hrem
    have ha := hge a (List.mem_cons_self)
    have ht_ge : ∀ x ∈ t, lo ≤ x := fun x hx => hge x (List.mem_cons_of_mem _ hx)
    have ht_sum_ge : lo * t.length ≤ t.sum := by
      rw [Nat.mul_comm]
      exact list_length_mul_le_sum (L := t) (a := lo) ht_ge
    set dec := min rem (a - lo)
    have hrem' : rem - dec ≤ t.sum - lo * t.length := by
      simp only [List.sum_cons, List.length_cons, Nat.mul_succ] at hrem; omega
    rcases ih ht_ge (rem - dec) hrem' with ⟨t', hle', hge', hsub', hlen'⟩
    have ht'_le : t'.sum ≤ t.sum := forall₂_le_sum_le hle'
    refine ⟨(a - dec) :: t', List.Forall₂.cons (by omega) hle', ?_, ?_, by simp [hlen']⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hge' x hx'
    · simp only [List.sum_cons]; omega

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

/-- Make every odd element of `C` even by subtracting `1` from each odd entry (`≥ 2`). -/
private lemma list_make_even (C : List ℕ) (hge2 : ∀ x ∈ C, 2 ≤ x) :
    ∃ C' : List ℕ, List.Forall₂ (· ≤ ·) C' C ∧ (∀ x ∈ C', Even x ∧ 2 ≤ x) ∧
      C.sum - C'.sum = (C.filter (fun x => decide (Odd x))).length ∧ C'.length = C.length := by
  induction C with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, rfl, rfl⟩
  | cons a t ih =>
    have ha := hge2 a (List.mem_cons_self)
    rcases ih (fun x hx => hge2 x (List.mem_cons_of_mem _ hx)) with ⟨t', hle', hev', hsub', hlen'⟩
    have ht'_le : t'.sum ≤ t.sum := forall₂_le_sum_le hle'
    by_cases hao : Odd a
    · rcases hao with ⟨k, rfl⟩
      refine ⟨(2 * k) :: t', List.Forall₂.cons (by omega) hle', ?_, ?_, by simp [hlen']⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨⟨k, by omega⟩, by omega⟩
        · exact hev' x hx'
      · simp [show Odd (2 * k + 1) from ⟨k, rfl⟩]; omega
    · have haev : Even a := Nat.not_odd_iff_even.mp hao
      refine ⟨a :: t', List.Forall₂.cons le_rfl hle', ?_, ?_, by simp [hlen']⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨haev, ha⟩
        · exact hev' x hx'
      · simp [hao]; omega

private lemma shape_a_ge3 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) (h2na : 2 ∉ a) :
    ∃ p q s : ℕ, 3 ≤ p ∧ p ≤ q ∧ 2 ≤ s ∧ a = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      p + q + s = d ∧ a.card = s + 2 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, huf⟩
  have her_card : ((a.filter (2 ≤ ·)).erase u).card = 1 := by
    rw [Multiset.card_erase_of_mem huf, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨v, hv_eq⟩
  have hvf : v ∈ a.filter (2 ≤ ·) :=
    Multiset.mem_of_mem_erase (hv_eq ▸ Multiset.mem_singleton_self v)
  have hu3 : 3 ≤ u := by
    have hua := (Multiset.mem_filter.mp huf).1
    have hu2 := (Multiset.mem_filter.mp huf).2
    have h2 : u ≠ 2 := fun h => h2na (h ▸ hua)
    omega
  have hv3 : 3 ≤ v := by
    have hva := (Multiset.mem_filter.mp hvf).1
    have hv2 := (Multiset.mem_filter.mp hvf).2
    have h2 : v ≠ 2 := fun h => h2na (h ▸ hva)
    omega
  have hf_eq : a.filter (2 ≤ ·) = u ::ₘ {v} := by rw [← Multiset.cons_erase huf, hv_eq]
  have h1_eq : a.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (a.filter (fun x => ¬ 2 ≤ x)).card 1 := by
    rw [Multiset.eq_replicate_card]
    intro x hx
    have hxa := (Multiset.mem_filter.mp hx).1
    have hxn := (Multiset.mem_filter.mp hx).2
    have := ha.1 x hxa; omega
  set s := (a.filter (fun x => ¬ 2 ≤ x)).card
  have ha_uv : a = u ::ₘ v ::ₘ Multiset.replicate s 1 := by
    have hpart := (Multiset.filter_add_not (2 ≤ ·) a).symm
    rw [hf_eq, h1_eq] at hpart
    simpa [Multiset.cons_add] using hpart
  by_cases huv : u ≤ v
  · refine ⟨u, v, s, hu3, huv, ?_, ha_uv, ?_, ?_⟩
    · have := congrArg Multiset.card ha_uv; simp at this; omega
    · have := congrArg Multiset.sum ha_uv; rw [ha.2.1] at this; simp at this; omega
    · have := congrArg Multiset.card ha_uv; simp at this; omega
  · have ha_vu : a = v ::ₘ u ::ₘ Multiset.replicate s 1 := by
      rw [ha_uv, Multiset.cons_swap]
    refine ⟨v, u, s, hv3, by omega, ?_, ha_vu, ?_, ?_⟩
    · have := congrArg Multiset.card ha_vu; simp at this; omega
    · have := congrArg Multiset.sum ha_vu; rw [ha.2.1] at this; simp at this; omega
    · have := congrArg Multiset.card ha_vu; simp at this; omega

private lemma mem_one_of_r2 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card) (hr2 : (a.filter (2 ≤ ·)).card = 2) : 1 ∈ a := by
  have hcard : (a.filter (fun x => ¬ 2 ≤ x)).card = a.card - 2 := by
    have h := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) a)
    rw [Multiset.card_add, hr2] at h; omega
  have hne : a.filter (fun x => ¬ 2 ≤ x) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
  have hxa := (Multiset.mem_filter.mp hx).1
  have hxn := (Multiset.mem_filter.mp hx).2
  have hpos := ha.1 x hxa
  have hx1 : x = 1 := by omega
  rwa [← hx1]

private lemma h3_s2_dp_Q_bound {p q s b1 m cLen W vp dp : ℕ}
    (hcard : 2 * (2 * m + (cLen - m)) + s = p + q - b1)
    (hcLen : m ≤ cLen) (hval_ge : p - b1 - (s - W) ≤ vp) (hPw : vp ≤ p)
    (hW_le_s : W ≤ s) (hdp_le : dp ≤ b1) (hdp_ge : dp = b1 ∨ dp = p - vp) :
    2 * cLen + W + 2 * m - vp ≤ q - (b1 - dp) := by
  rcases hdp_ge with rfl | rfl <;> omega


/-! ### Part 0: Core `a`-shape and `HasC2List` utilities -/

private lemma h3_s2_ocgt_val_ge {p q s b1 m ep : ℕ} {O_rem E_dec : List ℕ}
    (hb1 : 2 ≤ b1) (hpq : p ≤ q) (hm1 : 1 ≤ m) (hOlen : O_rem.length = 2 * m)
    (hO_odd : ∀ x ∈ O_rem, Odd x) (hO_ge3 : ∀ x ∈ O_rem, 3 ≤ x)
    (hO_sort : O_rem.Pairwise (· ≤ ·))
    (hE_b1_ge : ∀ x ∈ O_rem.take m, b1 * (x - 3) ≤ E_dec.sum - 2 * E_dec.length)
    (hcard : 2 * (O_rem.length + E_dec.length) + s = p + q - b1)
    (hOb_sum_ge : 3 * m ≤ (O_rem.drop m).sum)
    (hW_le_s : ((O_rem.take m).map (fun x => (x - 1) / 2)).sum ≤ s)
    (hslack_eq : ((O_rem.drop m).sum - 3 * m) + (E_dec.sum - 2 * E_dec.length) =
      2 * (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum))
    (hep_le : ep ≤ (O_rem.take m).length)
    (hPmax : ep = (O_rem.take m).length ∨
      p < (O_rem.drop m ++ E_dec).length +
        (((O_rem.take m).take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1)) :
    p - b1 - (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum) ≤
      (O_rem.drop m ++ E_dec).length +
        (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep := by
  set O_small := O_rem.take m
  set O_big := O_rem.drop m
  set W := (O_small.map (fun x => (x - 1) / 2)).sum
  set C := O_big ++ E_dec
  have hOs_len : O_small.length = m := by simp [O_small, hOlen]; omega
  have hOb_len : O_big.length = m := by simp [O_big, hOlen]; omega
  have hClen : C.length = m + E_dec.length := by simp [C, hOb_len]
  by_cases hep_eq : ep = m
  · have htake : O_small.take ep = O_small := List.take_of_length_le (by clear * - hep_eq hOs_len; omega)
    rw [htake, hep_eq]
    clear * - hcard hClen hOlen hpq hW_le_s; omega
  · have hep_lt : ep < m := by clear * - hep_eq hep_le hOs_len; omega
    have hPgt : p < C.length + ((O_small.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1) :=
      hPmax.resolve_left (by clear * - hep_eq hOs_len; omega)
    set x := O_small[ep]'(by clear * - hep_lt hOs_len; omega)
    have htake_succ : ((O_small.take (ep + 1)).map (fun y => (y - 1) / 2)).sum =
        ((O_small.take ep).map (fun y => (y - 1) / 2)).sum + (x - 1) / 2 := by
      rw [List.take_succ_eq_append_getElem (by clear * - hep_lt hOs_len; omega), List.map_append, List.sum_append]; simp [x]
    have hxo : Odd x := hO_odd x (List.mem_of_mem_take (List.getElem_mem _))
    have hx3 : 3 ≤ x := hO_ge3 x (List.mem_of_mem_take (List.getElem_mem _))
    have hOb_ge_x : ∀ y ∈ O_big, x ≤ y := by
      intro y hy
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      have hle := List.pairwise_iff_getElem.mp hO_sort ep (m + j)
        (by clear * - hep_lt hOlen; omega) (by clear * - hj hOb_len hOlen; omega) (by clear * - hep_lt; omega)
      have h1 : O_small[ep]'(by clear * - hep_lt hOs_len; omega) = O_rem[ep]'(by clear * - hep_lt hOlen; omega) := List.getElem_take
      have h2 : O_big[j] = O_rem[m + j]'(by clear * - hj hOb_len hOlen; omega) := List.getElem_drop
      rw [← h1, ← h2] at hle; exact hle
    have hOb_x_sum : m * x ≤ O_big.sum := by
      have := list_length_mul_le_sum (L := O_big) (a := x) hOb_ge_x
      rw [hOb_len] at this; exact this
    have hOb_diff : x - 3 ≤ O_big.sum - 3 * m := by
      have h1 : 1 * (x - 3) ≤ m * (x - 3) := Nat.mul_le_mul_right (x - 3) hm1
      simp only [Nat.mul_sub_left_distrib, one_mul, Nat.mul_comm m 3] at h1
      clear * - h1 hOb_x_sum hOb_sum_ge; omega
    have hE_diff := hE_b1_ge x (List.getElem_mem _)
    have h2x : 2 * (x - 3) ≤ b1 * (x - 3) := Nat.mul_le_mul_right (x - 3) hb1
    have hstep : 2 + (x - 1) / 2 ≤ b1 + (s - W) + 1 := by
      rcases hxo with ⟨k, hk⟩
      clear * - hk hx3 hOb_diff hE_diff h2x hslack_eq hb1; omega
    rw [htake_succ] at hPgt
    clear * - hPgt hstep; omega

/-- Helper assembly for `h3_s2_ocgt_B_pref`: build `HasC2List` from greedy prefix `ep`. -/
private lemma h3_s2_ocgt_build {p q s b1 m ep : ℕ} {O_rem E_orig E_dec : List ℕ}
    (_hb1 : 2 ≤ b1) (hpq : p ≤ q) (hm1 : 1 ≤ m) (hOlen : O_rem.length = 2 * m)
    (hO_odd : ∀ x ∈ O_rem, Odd x) (hO_ge3 : ∀ x ∈ O_rem, 3 ≤ x)
    (hE_ev : ∀ x ∈ E_dec, Even x ∧ 2 ≤ x)
    (hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig) (hE_sub : E_orig.sum - E_dec.sum = b1)
    (hp_gt : m + E_dec.length + b1 < p)
    (hcard : 2 * (O_rem.length + E_dec.length) + s = p + q - b1)
    (hsum : O_rem.sum + E_dec.sum = p + q - b1 + s)
    (hW_le_s : ((O_rem.take m).map (fun x => (x - 1) / 2)).sum ≤ s)
    (hep_le : ep ≤ (O_rem.take m).length)
    (hPw : (O_rem.drop m ++ E_dec).length +
      (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ≤ p)
    (hval_ge : p - b1 - (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum) ≤
      (O_rem.drop m ++ E_dec).length +
        (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep) :
    ∃ (P Q : List ℕ) (dp : ℕ),
      dp ≤ b1 ∧
      (P ++ Q).Perm (O_rem.take m) ∧
      List.Forall₂ (· ≤ ·) (O_rem.drop m ++ E_dec) (O_rem.drop m ++ E_orig) ∧
      (O_rem.drop m ++ E_orig).sum - (O_rem.drop m ++ E_dec).sum = b1 ∧
      HasC2List (p + q - b1 + s) (p - dp) (q - (b1 - dp)) s (O_rem.drop m ++ E_dec) P Q := by
  set O_small := O_rem.take m
  set O_big := O_rem.drop m
  set W := (O_small.map (fun x => (x - 1) / 2)).sum
  set C := O_big ++ E_dec
  set val_ep := C.length + ((O_small.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep
  have hOs_len : O_small.length = m := by simp [O_small, hOlen]; omega
  have hOb_len : O_big.length = m := by simp [O_big, hOlen]; omega
  have hClen : C.length = m + E_dec.length := by simp [C, hOb_len]
  have hCne : C ≠ [] := by intro h0; rw [h0] at hClen; simp at hClen; clear * - hClen hm1; omega
  have hO_sum_eq : O_small.sum + O_big.sum = O_rem.sum := by rw [← List.sum_append, List.take_append_drop]
  obtain ⟨dp, hdp_le, hdp_sub, hdp_ge⟩ :
      ∃ dp : ℕ, dp ≤ b1 ∧ dp ≤ p - val_ep ∧ (dp = b1 ∨ dp = p - val_ep) :=
    ⟨min b1 (p - val_ep), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  set P := O_small.take ep
  set Q := O_small.drop ep
  have hP_len : P.length = ep := by simp [P, hOs_len]; clear * - hep_le hOs_len; omega
  have hQ_len : Q.length = m - ep := by simp [Q, hOs_len]
  have hsplit_W := list_map_sum_take_drop O_small (fun y => (y - 1) / 2) ep
  have hCodd : (C.filter (fun x => decide (Odd x))).length = m := by
    rw [List.filter_append, List.length_append]
    have h1 : (O_big.filter (fun x => decide (Odd x))).length = m := by
      rw [List.filter_eq_self.mpr (fun x hx => by simp [hO_odd x (List.mem_of_mem_drop hx)]), hOb_len]
    have h2 : (E_dec.filter (fun x => decide (Odd x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
    clear * - h1 h2; omega
  have hPodd : (P.filter (fun x => decide (Odd x))).length = ep := by
    rw [List.filter_eq_self.mpr (fun x hx => by simp [hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx))]), hP_len]
  have hQodd : (Q.filter (fun x => decide (Odd x))).length = m - ep := by
    rw [List.filter_eq_self.mpr (fun x hx => by simp [hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx))]), hQ_len]
  have hPQ_sum : P.sum + Q.sum = O_small.sum := by rw [← List.sum_append, List.take_append_drop]
  have hval_eq : val_ep = C.length + (P.map (fun x => (x - 1) / 2)).sum + 2 * P.length := by
    simp only [val_ep, P, hP_len]
  have hdim_eq : (p - dp) + (q - (b1 - dp)) + s = p + q - b1 + s := by
    have h1 : dp ≤ p := le_trans hdp_sub (Nat.sub_le _ _)
    have h2 : b1 ≤ q := by clear * - hp_gt hpq; omega
    clear * - h1 h2 hdp_le; omega
  have hPw_dp : (P.map (fun x => (x - 1) / 2)).sum + C.length + 2 * P.length ≤ p - dp := by
    clear * - hval_eq hdp_sub hPw; omega
  have hQw_dp : (Q.map (fun x => (x - 1) / 2)).sum + C.length + 2 * Q.length ≤ q - (b1 - dp) := by
    have hW_eq : (P.map (fun x => (x - 1) / 2)).sum + (Q.map (fun x => (x - 1) / 2)).sum = W := hsplit_W
    have hq_lhs : (Q.map (fun x => (x - 1) / 2)).sum + C.length + 2 * Q.length =
        2 * C.length + W + 2 * m - val_ep := by
      clear * - hW_eq hval_eq hP_len hQ_len hep_le hOs_len; omega
    rw [hq_lhs]
    exact h3_s2_dp_Q_bound (by clear * - hcard hOlen hClen; omega) (by clear * - hClen; omega)
      hval_ge hPw hW_le_s hdp_le hdp_ge
  have hC2_raw : HasC2List ((p - dp) + (q - (b1 - dp)) + s) (p - dp) (q - (b1 - dp)) s C P Q :=
    hasC2_of_CPQ_wt hCne
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · have := hO_ge3 x (List.mem_of_mem_drop h); omega
        · exact (hE_ev x h).2)
      (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_take hx)); omega)
      (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_drop hx)); omega)
      (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩; exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx))⟩)
      (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩; exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx))⟩)
      hPw_dp hQw_dp
      (by clear * - hCodd hPodd hQodd hep_le hOs_len; omega)
      (by clear * - hClen hP_len hQ_len hcard hOlen hdim_eq hep_le hOs_len; omega)
      (by
        have hCsum : C.sum = O_big.sum + E_dec.sum := List.sum_append
        clear * - hCsum hPQ_sum hO_sum_eq hsum hdim_eq; omega)
  rw [hdim_eq] at hC2_raw
  have hC_le : List.Forall₂ (· ≤ ·) C (O_big ++ E_orig) :=
    forall₂_append (forall₂_le_refl _) hE_le
  refine ⟨P, Q, dp, hdp_le, by simp [P, Q, List.take_append_drop], hC_le, ?_, hC2_raw⟩
  simp only [C, List.sum_append]
  have hEle := forall₂_le_sum_le hE_le
  clear * - hEle hE_sub; omega

/-- Helper for Subcase 2 (`b ⊆ {1, 2}`): `oc > b1` and `p - b1 > m + |E_new|`. -/
private lemma h3_s2_ocgt_B_pref {p q s b1 : ℕ} {O_rem E_orig E_dec : List ℕ}
    (hb1 : 2 ≤ b1) (_hs2 : 2 ≤ s) (hpq : p ≤ q)
    (hO_odd : ∀ x ∈ O_rem, Odd x) (hO_ge3 : ∀ x ∈ O_rem, 3 ≤ x)
    (hO_sort : O_rem.Pairwise (· ≤ ·)) (hO_even : Even O_rem.length) (hO_pos : 2 ≤ O_rem.length)
    (hE_ev : ∀ x ∈ E_dec, Even x ∧ 2 ≤ x)
    (hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig) (hE_sub : E_orig.sum - E_dec.sum = b1)
    (hE_b1_ge : ∀ x ∈ O_rem.take (O_rem.length / 2),
      b1 * (x - 3) ≤ E_dec.sum - 2 * E_dec.length)
    (hp_gt : O_rem.length / 2 + E_dec.length + b1 < p)
    (hcard : 2 * (O_rem.length + E_dec.length) + s = p + q - b1)
    (hsum : O_rem.sum + E_dec.sum = p + q - b1 + s) :
    ∃ (P Q : List ℕ) (dp : ℕ),
      dp ≤ b1 ∧
      (P ++ Q).Perm (O_rem.take (O_rem.length / 2)) ∧
      List.Forall₂ (· ≤ ·) (O_rem.drop (O_rem.length / 2) ++ E_dec)
        (O_rem.drop (O_rem.length / 2) ++ E_orig) ∧
      (O_rem.drop (O_rem.length / 2) ++ E_orig).sum -
        (O_rem.drop (O_rem.length / 2) ++ E_dec).sum = b1 ∧
      HasC2List (p + q - b1 + s) (p - dp) (q - (b1 - dp)) s
        (O_rem.drop (O_rem.length / 2) ++ E_dec) P Q := by
  set m := O_rem.length / 2
  have hm1 : 1 ≤ m := by clear * - hO_pos; omega
  have hOlen : O_rem.length = 2 * m := by rcases hO_even with ⟨k, hk⟩; clear * - hk; omega
  set O_small := O_rem.take m
  set O_big := O_rem.drop m
  have hOs_len : O_small.length = m := by simp [O_small, hOlen]; omega
  have hOb_len : O_big.length = m := by simp [O_big, hOlen]; omega
  have hOs_odd : ∀ x ∈ O_small, Odd x := fun x hx => hO_odd x (List.mem_of_mem_take hx)
  have hOb_ge3 : ∀ x ∈ O_big, 3 ≤ x := fun x hx => hO_ge3 x (List.mem_of_mem_drop hx)
  have hOs_ge3 : ∀ x ∈ O_small, 3 ≤ x := fun x hx => hO_ge3 x (List.mem_of_mem_take hx)
  have hOs_sum_wt : O_small.sum = m + 2 * (O_small.map (fun x => (x - 1) / 2)).sum := by
    have hid := list_wt_identity (L := O_small) (fun x hx => by have := hOs_ge3 x hx; omega)
    have hfe : (O_small.filter (fun x => decide (Even x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp [Nat.not_even_iff_odd.mpr (hOs_odd x hx)]
    rw [hfe, hOs_len] at hid; clear * - hid; omega
  set W := (O_small.map (fun x => (x - 1) / 2)).sum
  have hOb_sum_ge : 3 * m ≤ O_big.sum := by
    have h1 := list_length_mul_le_sum (L := O_big) (a := 3) hOb_ge3
    rw [hOb_len] at h1; clear * - h1; omega
  have hE_sum_ge : 2 * E_dec.length ≤ E_dec.sum := by
    have h1 := list_length_mul_le_sum (L := E_dec) (a := 2) (fun x hx => (hE_ev x hx).2)
    clear * - h1; omega
  have hO_sum_eq : O_small.sum + O_big.sum = O_rem.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hW_le_s : W ≤ s := by clear * - hOs_sum_wt hOb_sum_ge hE_sum_ge hO_sum_eq hcard hsum hOlen; omega
  have hslack_eq : (O_big.sum - 3 * m) + (E_dec.sum - 2 * E_dec.length) = 2 * (s - W) := by
    clear * - hOs_sum_wt hOb_sum_ge hE_sum_ge hO_sum_eq hcard hsum hOlen; omega
  set C := O_big ++ E_dec
  have hClen : C.length = m + E_dec.length := by simp [C, hOb_len]
  rcases prefix_wt_greedy O_small C.length p (by clear * - hp_gt hClen; omega) with ⟨ep, hep_le, hPw, hPmax⟩
  have hval_ge := h3_s2_ocgt_val_ge hb1 hpq hm1 hOlen hO_odd hO_ge3 hO_sort hE_b1_ge hcard
    hOb_sum_ge hW_le_s hslack_eq hep_le hPmax
  exact h3_s2_ocgt_build hb1 hpq hm1 hOlen hO_odd hO_ge3 hE_ev hE_le hE_sub hp_gt hcard hsum
    hW_le_s hep_le hPw hval_ge

/-- Case 2C of Subcase 2 (oc ≤ b1 and p < c.card). -/
private lemma h3_s2_case2C {d p q s b1 b2 : ℕ} {b c : Multiset ℕ} {Lc : List ℕ}
    (hp3 : 3 ≤ p) (_hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hb1 : 2 ≤ b1) (hb2_eq : b2 = c.card + s)
    (hLc_coe : (Lc : Multiset ℕ) = c) (hLc_len : Lc.length = c.card)
    (hLc_sum : Lc.sum = d) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hbc_sum : (b1 + b2) + c.card = p + q) (_hb_sum_eq : b1 + 2 * b2 = d)
    (hfinish : ∀ {d' : ℕ}, d' = d → ∀ (C P Q : List ℕ),
      ((C ++ P ++ Q : List ℕ) : Multiset ℕ) = c → HasC2Leaves d' p q s b1 C P Q →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z)
    (hoc_le : (Lc.filter (fun y => decide (Odd y))).length ≤ b1)
    (hcp : ¬ c.card ≤ p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set oc := (Lc.filter (fun y => decide (Odd y))).length
  set nq := c.card - p
  set Q0 := Lc.take nq
  set C0 := Lc.drop nq
  have hQ0_len : Q0.length = nq := by simp [Q0, hLc_len]; omega
  have hC0_len : C0.length = p := by simp [C0, hLc_len]; omega
  have hQ0_ge2 : ∀ y ∈ Q0, 2 ≤ y := fun y hy => hLc_ge2 y (List.mem_of_mem_take hy)
  have hC0_ge2 : ∀ y ∈ C0, 2 ≤ y := fun y hy => hLc_ge2 y (List.mem_of_mem_drop hy)
  have hQ0C0_sum : Q0.sum + C0.sum = d := by rw [← List.sum_append, List.take_append_drop, hLc_sum]
  rcases list_make_even C0 hC0_ge2 with ⟨C1, hle_C1, hev_C1, hsub_C1, hlen_C1⟩
  have hC1_le : C1.sum ≤ C0.sum := forall₂_le_sum_le hle_C1
  set ocC := (C0.filter (fun x => decide (Odd x))).length
  have hocC_le : ocC ≤ b1 := by
    have h1 : oc = (Q0.filter (fun x => decide (Odd x))).length + ocC := by
      have := congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) (List.take_append_drop nq Lc)
      rw [List.filter_append, List.length_append] at this; exact this.symm
    omega
  set rem1 := b1 - ocC
  have hQ0_sum_ge : 2 * nq ≤ Q0.sum := by
    have := list_length_mul_le_sum (L := Q0) (a := 2) hQ0_ge2
    rw [hQ0_len] at this; omega
  have hC1_sum_ge : 2 * p ≤ C1.sum := by
    have := list_length_mul_le_sum (L := C1) (a := 2) (fun x hx => (hev_C1 x hx).2)
    rw [hlen_C1, hC0_len] at this; omega
  set decQ := min rem1 (Q0.sum - nq)
  rcases list_shrink_ge 1 Q0 (fun y hy => by have := hQ0_ge2 y hy; omega) decQ
    (by rw [one_mul, hQ0_len]; exact Nat.min_le_right _ _) with ⟨Q1, hle_Q1, hge1_Q1, hsub_Q1, hlen_Q1⟩
  have hQ1_le : Q1.sum ≤ Q0.sum := forall₂_le_sum_le hle_Q1
  set decC := rem1 - decQ
  rcases list_shrink_ge 2 C1 (fun x hx => (hev_C1 x hx).2) decC (by rw [hlen_C1, hC0_len]; omega) with
    ⟨C2, hle_C2, hge2_C2, hsub_C2, hlen_C2⟩
  have hC2_le_C0 : List.Forall₂ (· ≤ ·) C2 C0 := forall₂_le_trans hle_C2 hle_C1
  have hC2_le : C2.sum ≤ C1.sum := forall₂_le_sum_le hle_C2
  have hC2_Q1_sum : C2.sum + Q1.sum = 2 * b2 := by omega
  -- Ensure Q_fin has ≥ 1 odd element and |C_fin_odd| ≤ |Q_fin_odd|, and C_fin has some element ≥ 3
  have hbuild : ∀ (Cf Qf Co Qo : List ℕ),
      List.Forall₂ (· ≤ ·) Cf Co → List.Forall₂ (· ≤ ·) Qf Qo →
      (Co ++ Qo).Perm Lc →
      Cf.length = p → Qf.length = nq →
      (∀ x ∈ Cf, 2 ≤ x) → (∃ x ∈ Cf, 3 ≤ x) → (∀ x ∈ Qf, 1 ≤ x) →
      1 ≤ (Qf.filter (fun x => decide (Odd x))).length →
      (Cf.filter (fun x => decide (Odd x))).length ≤ (Qf.filter (fun x => decide (Odd x))).length →
      Cf.sum + Qf.sum = 2 * b2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro Cf Qf Co Qo hleC hleQ hperm hlenC hlenQ hC2 hC3 hQ1 hQo1 hCoQ hsum_f
    have hCo_ge := forall₂_le_sum_le hleC
    have hQo_ge := forall₂_le_sum_le hleQ
    have htot_o : Co.sum + Qo.sum = d := by rw [← List.sum_append, hperm.sum_eq, hLc_sum]
    have hbase := hasC2_caseA_exact (p := p) (q := q - b1) (s := s) (by omega) hlenC hC2 hC3 hQ1
      hQo1 hCoQ (by omega) (by omega)
    have h1 := hbase.toLeaves.inc_C_q hleC rfl
    have h2 := h1.inc_Q hleQ rfl
    have hq_eq : q - b1 + (Co.sum - Cf.sum) + (Qo.sum - Qf.sum) = q := by omega
    have hr_eq : 0 + (Co.sum - Cf.sum) + (Qo.sum - Qf.sum) = b1 := by omega
    rw [hq_eq, hr_eq] at h2
    have hcoe : ((Co ++ [] ++ Qo : List ℕ) : Multiset ℕ) = c := by
      rw [← hLc_coe, List.append_nil]; exact Multiset.coe_eq_coe.mpr hperm
    exact hfinish (by omega) Co [] Qo hcoe h2
  -- Step A: if decC > 0, then decQ = Q0.sum - nq so Q1 = replicate nq 1 (all odd!) and C2.sum = 2*b2 - nq > 2*p
  -- If decC = 0, then C2 = C1 (all even!).
  have hC0Q0_perm : (C0 ++ Q0).Perm Lc := List.perm_append_comm.trans (by rw [List.take_append_drop])
  by_cases hdecC : decC = 0
  · have hC2_eq : C2 = C1 := forall₂_le_eq_of_sum_le hle_C2 (by omega)
    have hC2_ev : ∀ x ∈ C2, Even x ∧ 2 ≤ x := fun x hx => hev_C1 x (hC2_eq ▸ hx)
    have hC2_odd0 : (C2.filter (fun x => decide (Odd x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp [Nat.not_odd_iff_even.mpr (hC2_ev x hx).1]
    by_cases hQ1_odd : 1 ≤ (Q1.filter (fun x => decide (Odd x))).length
    · by_cases hC2_ge3 : ∃ x ∈ C2, 3 ≤ x
      · exact hbuild C2 Q1 C0 Q0 hC2_le_C0 hle_Q1 hC0Q0_perm (by omega) (by omega)
          (fun x hx => (hC2_ev x hx).2) hC2_ge3 hge1_Q1 hQ1_odd (by omega) hC2_Q1_sum
      · -- C2 all 2s! Then Q1.sum = 2*b2 - 2*p = 2*nq + 2*s ≥ 2*nq + 4, so Q1 has some element ≥ 3; swap it with C2[0] = 2!
        push Not at hC2_ge3
        have hC2_sum2p : C2.sum = 2 * p := by
          have h1 : ∀ x ∈ C2, x = 2 := fun x hx => by have := (hC2_ev x hx).2; have := hC2_ge3 x hx; omega
          have h2 : C2 = List.replicate C2.length 2 := List.eq_replicate_iff.mpr ⟨rfl, h1⟩
          have h3 := congrArg List.sum h2
          simp [hlen_C2, hlen_C1, hC0_len] at h3; omega
        have hQ1_ge3 : ∃ i : Fin Q1.length, 3 ≤ Q1[i.val] := by
          by_contra hall; push Not at hall
          have hle2 : ∀ y ∈ Q1, y ≤ 2 := fun y hy => by
            rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
            have hlt : Q1[i] < 3 := hall ⟨i, hi⟩
            omega
          have hsum_le : Q1.sum ≤ 2 * Q1.length := by
            have := list_sum_le_length_mul (L := Q1) (a := 2) hle2
            omega
          omega
        rcases hQ1_ge3 with ⟨⟨qi, hqi⟩, hQqi_ge3⟩
        rcases List.exists_cons_of_ne_nil (by intro h0; rw [h0] at hlen_C2; simp at hlen_C2; omega : C2 ≠ []) with ⟨c_hd, c_tl, hC2_cons⟩
        rcases List.exists_cons_of_ne_nil (by intro h0; rw [h0] at hC0_len; simp at hC0_len; omega : C0 ≠ []) with ⟨c0_hd, c0_tl, hC0_cons⟩
        have hle_cons : c_hd ≤ c0_hd ∧ List.Forall₂ (· ≤ ·) c_tl c0_tl := by
          rw [hC2_cons, hC0_cons] at hC2_le_C0; exact List.forall₂_cons.mp hC2_le_C0
        -- Extract index qi from Q1 and Q0 simultaneously
        set q_v := Q1[qi]'hqi
        set q0_v := Q0[qi]'(by omega)
        have hq_le_q0 : q_v ≤ q0_v := forall₂_getElem hle_Q1 hqi (by omega)
        set Q1_rest := Q1.eraseIdx qi
        set Q0_rest := Q0.eraseIdx qi
        have hQ1_perm : Q1.Perm (q_v :: Q1_rest) := (list_perm_cons_eraseIdx hqi).symm
        have hQ0_perm : Q0.Perm (q0_v :: Q0_rest) := (list_perm_cons_eraseIdx (by omega)).symm
        have hle_Qrest : List.Forall₂ (· ≤ ·) Q1_rest Q0_rest := forall₂_eraseIdx hle_Q1 qi
        set Cf := q_v :: c_tl
        set Qf := c_hd :: Q1_rest
        set Co := q0_v :: c0_tl
        set Qo := c0_hd :: Q0_rest
        have hQ1_odd_even : Even (Q1.filter (fun x => decide (Odd x))).length := by
          have hmod1 : (Q1.sum) % 2 = ((Q1 : Multiset ℕ).filter Odd).card % 2 := by
            simpa [Multiset.sum_coe] using multiset_sum_mod2_eq_odd_card (Q1 : Multiset ℕ)
          have hcard_f : (Q1.filter (fun x => decide (Odd x))).length = ((Q1 : Multiset ℕ).filter Odd).card := by
            have : (Q1.filter (fun x => decide (Odd x)) : Multiset ℕ) = (Q1 : Multiset ℕ).filter Odd := by
              simp [Multiset.filter_coe]
            rw [← Multiset.coe_card, this]
          exact Nat.even_iff.mpr (by omega)
        have hQ1_odd_ge2 : 2 ≤ (Q1.filter (fun x => decide (Odd x))).length := by
          rcases hQ1_odd_even with ⟨k, hk⟩; omega
        have hCf_odd_le : (Cf.filter (fun x => decide (Odd x))).length ≤ 1 := by
          have hc_hd_ev : Even c_hd := (hC2_ev c_hd (by rw [hC2_cons]; exact List.mem_cons_self)).1
          have htl_0 : (c_tl.filter (fun x => decide (Odd x))).length = 0 := by
            rw [hC2_cons, List.filter_cons, decide_eq_false (Nat.not_odd_iff_even.mpr hc_hd_ev)] at hC2_odd0
            simpa using hC2_odd0
          simp only [Cf, List.filter_cons]
          by_cases hqv : Odd q_v <;> simp [hqv, htl_0]
        have hQf_odd_ge1 : 1 ≤ (Qf.filter (fun x => decide (Odd x))).length := by
          have h1 := (hQ1_perm.filter (fun x => decide (Odd x))).length_eq
          have hrest_ge1 : 1 ≤ (Q1_rest.filter (fun x => decide (Odd x))).length := by
            rw [List.filter_cons] at h1
            by_cases hqv : Odd q_v <;> simp [hqv] at h1 <;> omega
          have hc_hd_ev : Even c_hd := (hC2_ev c_hd (by rw [hC2_cons]; exact List.mem_cons_self)).1
          simp only [Qf, List.filter_cons, decide_eq_false (Nat.not_odd_iff_even.mpr hc_hd_ev)]
          exact hrest_ge1
        have hperm_sw : (Co ++ Qo).Perm Lc := by
          have h1 : (Co ++ Qo).Perm (C0 ++ Q0) := by
            rw [hC0_cons]
            have hsw : ((q0_v :: c0_tl) ++ (c0_hd :: Q0_rest)).Perm ((c0_hd :: c0_tl) ++ (q0_v :: Q0_rest)) := by
              rw [List.cons_append, List.cons_append]
              have hm1 := List.perm_middle (a := c0_hd) (l₁ := c0_tl) (l₂ := Q0_rest)
              have hm2 := List.perm_middle (a := q0_v) (l₁ := c0_tl) (l₂ := Q0_rest)
              exact (List.Perm.cons q0_v hm1).trans ((List.Perm.swap c0_hd q0_v _).trans (List.Perm.cons c0_hd hm2.symm))
            exact hsw.trans (List.Perm.append_left _ hQ0_perm.symm)
          exact h1.trans hC0Q0_perm
        have hsum_sw : Cf.sum + Qf.sum = 2 * b2 := by
          have h1 := hQ1_perm.sum_eq
          have h2 := congrArg List.sum hC2_cons
          simp [Cf, Qf] at h1 h2 ⊢; omega
        exact hbuild Cf Qf Co Qo (List.Forall₂.cons hq_le_q0 hle_cons.2) (List.Forall₂.cons hle_cons.1 hle_Qrest)
          hperm_sw (by have := congrArg List.length hC2_cons; simp [Cf] at this ⊢; omega)
          (by have := hQ1_perm.length_eq; simp [Qf] at this ⊢; omega)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact (hC2_ev x (hC2_cons ▸ List.mem_cons_of_mem _ hx')).2)
          ⟨q_v, List.mem_cons_self, hQqi_ge3⟩
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · have := (hC2_ev x (by rw [hC2_cons]; exact List.mem_cons_self)).2; omega
            · exact hge1_Q1 x (hQ1_perm.symm.subset (List.mem_cons_of_mem _ hx')))
          hQf_odd_ge1 (by omega) hsum_sw
    · -- Q1 and C2 = C1 are both all even; perturb one entry to create an odd vertex in each.
      have hQ1_ev : ∀ y ∈ Q1, Even y ∧ 2 ≤ y := fun y hy => by
        have hno : ¬ Odd y := fun ho => by
          have hmem : y ∈ Q1.filter (fun x => decide (Odd x)) := List.mem_filter.mpr ⟨hy, by simp [ho]⟩
          have := List.length_pos_of_mem hmem; omega
        have hev := Nat.not_odd_iff_even.mp hno
        have h1 := hge1_Q1 y hy
        rcases hev with ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, by omega⟩
      by_cases hocC_pos : 1 ≤ ocC
      · -- Undo 1 decrement on C1 (creating 1 odd ≥ 3 in C) and decrement Q1[0] by 1 (creating 1 odd ≥ 1 in Q).
        rcases forall₂_le_split hle_C1 (show C0.sum - C1.sum = 1 + (ocC - 1) by omega) with
          ⟨C_up, hle_1u, hle_u0, hsub_1u, hsub_u0⟩
        rcases List.exists_cons_of_ne_nil (by intro h0; rw [h0] at hlen_Q1; simp at hlen_Q1; omega : Q1 ≠ []) with ⟨q_hd, q_tl, hQ1_cons⟩
        rcases List.exists_cons_of_ne_nil (by intro h0; rw [h0] at hQ0_len; simp at hQ0_len; omega : Q0 ≠ []) with ⟨q0_hd, q0_tl, hQ0_cons⟩
        have hq_le := List.forall₂_cons.mp (hQ1_cons ▸ hQ0_cons ▸ hle_Q1)
        have hqhd_ev := hQ1_ev q_hd (hQ1_cons ▸ List.mem_cons_self)
        set Qf := (q_hd - 1) :: q_tl
        have hCup_sum : C_up.sum = C1.sum + 1 := by have := forall₂_le_sum_le hle_1u; omega
        have hCup_len : C_up.length = p := by rw [← hle_1u.length_eq, hlen_C1, hC0_len]
        have hCup_ge2 : ∀ x ∈ C_up, 2 ≤ x := fun x hx => by
          rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
          have h1 := forall₂_getElem hle_1u (by omega) hi
          have := (hev_C1 C1[i] (List.getElem_mem _)).2; omega
        have hCup_odd1 : (C_up.filter (fun x => decide (Odd x))).length = 1 := by
          rcases forall₂_le_dec_one hle_1u (by omega) with ⟨C1', rest, w, hle1', hsum1', hp1', hp_up⟩
          have hC1'_eq : C1 = C1' := forall₂_le_eq_of_sum_le hle1' (by omega)
          rw [(hp_up.filter _).length_eq, List.filter_cons]
          have hrest_ev : ∀ z ∈ rest, Even z := fun z hz =>
            (hev_C1 z (hp1'.symm.subset (List.mem_cons_of_mem _ hz) |> fun h => hC1'_eq ▸ h)).1
          have hw_ev : Even w := (hev_C1 w (hC1'_eq ▸ hp1'.symm.subset (List.mem_cons_self))).1
          have hw1_odd : Odd (w + 1) := by rcases hw_ev with ⟨k, rfl⟩; exact ⟨k, by omega⟩
          have hrest_0 : (rest.filter (fun x => decide (Odd x))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz; simp [Nat.not_odd_iff_even.mpr (hrest_ev z hz)]
          simp [hw1_odd, hrest_0]
        have hCup_ge3 : ∃ x ∈ C_up, 3 ≤ x := by
          rcases List.exists_mem_of_ne_nil _ (by intro h0; rw [h0] at hCup_odd1; simp at hCup_odd1 : C_up.filter (fun x => decide (Odd x)) ≠ []) with ⟨x, hx⟩
          have hxC := (List.mem_filter.mp hx).1
          have hxo : Odd x := by have := (List.mem_filter.mp hx).2; simpa using this
          have hx2 := hCup_ge2 x hxC
          exact ⟨x, hxC, by rcases hxo with ⟨k, rfl⟩; omega⟩
        have hQf_odd1 : 1 ≤ (Qf.filter (fun x => decide (Odd x))).length := by
          simp only [Qf, List.filter_cons]
          have ho : Odd (q_hd - 1) := by rcases hqhd_ev.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          simp [ho]
        exact hbuild C_up Qf C0 Q0 hle_u0
          (hQ0_cons ▸ List.Forall₂.cons (by omega) hq_le.2) hC0Q0_perm hCup_len
          (by have := congrArg List.length hQ1_cons; simp [Qf] at this ⊢; omega)
          hCup_ge2 hCup_ge3
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hge1_Q1 x (hQ1_cons ▸ List.mem_cons_of_mem _ hx'))
          hQf_odd1 (by omega)
          (by have := congrArg List.sum hQ1_cons; simp [Qf] at this ⊢; omega)
      · -- ocC = 0 -> rem1 = b1 ≥ 2, decQ = b1 ≥ 2 -> Q0.sum - Q1.sum = b1 ≥ 2!
        -- Pick Q_up with Q1 ≤ Q_up ≤ Q0 and Q_up.sum = Q1.sum + 1 (1 odd ≥ 3 in Q_up!),
        -- and decrement C1[0] (which is ≥ Q_up's odd element ≥ 3, hence even ≥ 4!) by 1 (1 odd ≥ 3 in C_dn!)!
        have hdecQ_eq : decQ = b1 := by omega
        rcases forall₂_le_split hle_Q1 (show Q0.sum - Q1.sum = 1 + (b1 - 1) by omega) with
          ⟨Q_up, hle_1u, hle_u0, hsub_1u, hsub_u0⟩
        have hC0_ge4 : ∃ x ∈ C1, 4 ≤ x := by
          -- Since Q0.sum - Q1.sum = b1 ≥ 2 and Q1 is all ≥ 2, Q0 has some element ≥ 4; since Lc is sorted, C0 = C1 has all elements ≥ max(Q0) ≥ 4!
          have hQ0_gt2 : ∃ y ∈ Q0, 3 ≤ y := by
            by_contra hall; push Not at hall
            have hle2 : ∀ y ∈ Q0, y ≤ 2 := fun y hy => by have := hall y hy; omega
            have hs := list_sum_le_length_mul (L := Q0) (a := 2) hle2
            rw [hQ0_len] at hs
            have hs1 := list_length_mul_le_sum (L := Q1) (a := 2) (fun y hy => (hQ1_ev y hy).2)
            rw [hlen_Q1, hQ0_len] at hs1; omega
          rcases hQ0_gt2 with ⟨y0, hy0, hy0_3⟩
          rcases List.exists_cons_of_ne_nil (by intro h0; rw [h0] at hC0_len; simp at hC0_len; omega : C0 ≠ []) with ⟨c0_h, c0_t, hC0_eq⟩
          have hC1_eq_C0 : C1 = C0 := forall₂_le_eq_of_sum_le hle_C1 (by omega)
          have hc0h_ge : y0 ≤ c0_h := by
            rcases List.getElem_of_mem hy0 with ⟨i, hi, rfl⟩
            have hle := List.pairwise_iff_getElem.mp hLc_sort i nq (by omega) (by omega) (by omega)
            have h1 : Q0[i] = Lc[i]'(by omega) := List.getElem_take
            have h2 : c0_h = Lc[nq]'(by omega) := by
              have h0 : C0[0]'(by omega) = Lc[nq]'(by omega) := List.getElem_drop
              simpa [hC0_eq] using h0
            rw [h1, h2]; exact hle
          have hc0h_ev : Even c0_h := (hev_C1 c0_h (hC1_eq_C0 ▸ hC0_eq ▸ List.mem_cons_self)).1
          exact ⟨c0_h, hC1_eq_C0 ▸ hC0_eq ▸ List.mem_cons_self, by rcases hc0h_ev with ⟨k, rfl⟩; omega⟩
        rcases hC0_ge4 with ⟨c_big, hcb_mem, hcb4⟩
        have hC1_eq_C0 : C1 = C0 := forall₂_le_eq_of_sum_le hle_C1 (by omega)
        rcases List.append_of_mem hcb_mem with ⟨l1, l2, hC1_sp⟩
        set C_dn := l1 ++ (c_big - 1) :: l2
        have hCdn_le : List.Forall₂ (· ≤ ·) C_dn C0 := by
          rw [← hC1_eq_C0, hC1_sp]
          exact forall₂_append (forall₂_le_refl _)
            (List.Forall₂.cons (by omega) (forall₂_le_refl _))
        have hQup_odd1 : (Q_up.filter (fun x => decide (Odd x))).length = 1 := by
          rcases forall₂_le_dec_one hle_1u (by omega) with ⟨Q1', rest, w, hle1', hsum1', hp1', hp_up⟩
          have hQ1'_eq : Q1 = Q1' := forall₂_le_eq_of_sum_le hle1' (by omega)
          rw [(hp_up.filter _).length_eq, List.filter_cons]
          have hrest_ev : ∀ z ∈ rest, Even z := fun z hz =>
            (hQ1_ev z (hQ1'_eq ▸ hp1'.symm.subset (List.mem_cons_of_mem _ hz))).1
          have hw_ev : Even w := (hQ1_ev w (hQ1'_eq ▸ hp1'.symm.subset (List.mem_cons_self))).1
          have hw1_odd : Odd (w + 1) := by rcases hw_ev with ⟨k, rfl⟩; exact ⟨k, by omega⟩
          have hrest_0 : (rest.filter (fun x => decide (Odd x))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz; simp [Nat.not_odd_iff_even.mpr (hrest_ev z hz)]
          simp [hw1_odd, hrest_0]
        have hCdn_odd1 : (C_dn.filter (fun x => decide (Odd x))).length = 1 := by
          have h1_0 : (l1.filter (fun x => decide (Odd x))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz; simp [Nat.not_odd_iff_even.mpr (hev_C1 z (hC1_sp ▸ List.mem_append_left _ hz)).1]
          have h2_0 : (l2.filter (fun x => decide (Odd x))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz; simp [Nat.not_odd_iff_even.mpr (hev_C1 z (hC1_sp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1]
          have hcb_ev : Even c_big := (hev_C1 c_big hcb_mem).1
          have hcb1_odd : Odd (c_big - 1) := by rcases hcb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          simp [C_dn, List.filter_append, h1_0, h2_0, hcb1_odd]
        have hQup_sum : Q_up.sum = Q1.sum + 1 := by have := forall₂_le_sum_le hle_1u; omega
        have hCdn_sum : C_dn.sum + 1 = C1.sum := by
          have := congrArg List.sum hC1_sp; simp [C_dn] at this ⊢; omega
        exact hbuild C_dn Q_up C0 Q0 hCdn_le hle_u0 hC0Q0_perm
          (by have := congrArg List.length hC1_sp; simp [C_dn] at this ⊢; omega)
          (by rw [← hle_1u.length_eq, hlen_Q1, hQ0_len])
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact (hev_C1 x (hC1_sp ▸ List.mem_append_left _ h1)).2
            · rcases List.mem_cons.mp h2 with rfl | h3
              · omega
              · exact (hev_C1 x (hC1_sp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h3))).2)
          ⟨c_big - 1, List.mem_append_right _ (List.mem_cons_self), by omega⟩
          (fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            have hlen_u : Q1.length = Q_up.length := hle_1u.length_eq
            have h1 := forall₂_getElem hle_1u (by omega) hi
            have := hge1_Q1 (Q1[i]'(by omega)) (List.getElem_mem _); omega)
          (by omega) (by omega) (by omega)
  · -- decC > 0 -> decQ = Q0.sum - nq so Q1 is ALL 1s (nq odd elements!) and C2.sum = 2*b2 - nq ≥ 2*p + 2*s + nq > 2*p!
    have hQ1_sum_nq : Q1.sum = nq := by omega
    have hQ1_all1 : ∀ x ∈ Q1, x = 1 := by
      intro x hx
      have hx1 := hge1_Q1 x hx
      rcases List.append_of_mem hx with ⟨l1, l2, hEq⟩
      have h1 := list_length_mul_le_sum (L := l1) (a := 1) (fun z hz => hge1_Q1 z (hEq ▸ List.mem_append_left _ hz))
      have h2 := list_length_mul_le_sum (L := l2) (a := 1) (fun z hz => hge1_Q1 z (hEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
      have hlen := congrArg List.length hEq
      have hsum := congrArg List.sum hEq
      simp at h1 h2 hlen hsum; omega
    have hQ1_odd_nq : (Q1.filter (fun x => decide (Odd x))).length = nq := by
      rw [List.filter_eq_self.mpr (fun x hx => by rw [hQ1_all1 x hx]; decide), hlen_Q1, hQ0_len]
    by_cases hpar : decC % 2 = 0
    · rcases list_shrink_even C1 hev_C1 decC (Nat.even_iff.mpr hpar) (by rw [hlen_C1, hC0_len]; omega) with
        ⟨C_ev, hle_ev, hev_ev, hsub_ev, hlen_ev⟩
      have hCev_sum : C_ev.sum = 2 * b2 - nq := by have := forall₂_le_sum_le hle_ev; omega
      have hCev_odd0 : (C_ev.filter (fun x => decide (Odd x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_odd_iff_even.mpr (hev_ev x hx).1]
      have hCev_ge3 : ∃ x ∈ C_ev, 3 ≤ x := by
        by_contra hall; push Not at hall
        have hle2 : ∀ x ∈ C_ev, x ≤ 2 := fun x hx => by have := hall x hx; omega
        have hs := list_sum_le_length_mul (L := C_ev) (a := 2) hle2
        rw [hlen_ev, hlen_C1, hC0_len] at hs
        clear * - hs hCev_sum hb2_eq hs2 hcp; omega
      exact hbuild C_ev Q1 C0 Q0 (forall₂_le_trans hle_ev hle_C1) hle_Q1 hC0Q0_perm
        (by omega) (by omega) (fun x hx => (hev_ev x hx).2) hCev_ge3 hge1_Q1 (by omega) (by omega) (by omega)
    · rcases list_shrink_even C1 hev_C1 (decC - 1) (Nat.even_iff.mpr (by omega)) (by rw [hlen_C1, hC0_len]; omega) with
        ⟨C_ev, hle_ev, hev_ev, hsub_ev, hlen_ev⟩
      have hCev_sum : C_ev.sum = 2 * b2 - nq + 1 := by have := forall₂_le_sum_le hle_ev; omega
      have hCev_ge4 : ∃ x ∈ C_ev, 4 ≤ x := by
        by_contra hall; push Not at hall
        have hle2 : ∀ x ∈ C_ev, x ≤ 2 := fun x hx => by
          have h4 := hall x hx; rcases (hev_ev x hx).1 with ⟨k, rfl⟩; omega
        have hs := list_sum_le_length_mul (L := C_ev) (a := 2) hle2
        rw [hlen_ev, hlen_C1, hC0_len] at hs
        clear * - hs hCev_sum hb2_eq hs2 hcp; omega
      rcases hCev_ge4 with ⟨x_b, hxb_mem, hxb4⟩
      rcases List.append_of_mem hxb_mem with ⟨l1, l2, hCev_sp⟩
      set C_fin := l1 ++ (x_b - 1) :: l2
      have hCfin_le : List.Forall₂ (· ≤ ·) C_fin C_ev := by
        rw [hCev_sp]
        exact forall₂_append (forall₂_le_refl _)
          (List.Forall₂.cons (by omega) (forall₂_le_refl _))
      have hCfin_odd1 : (C_fin.filter (fun x => decide (Odd x))).length = 1 := by
        have h1_0 : (l1.filter (fun x => decide (Odd x))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro z hz; simp [Nat.not_odd_iff_even.mpr (hev_ev z (hCev_sp ▸ List.mem_append_left _ hz)).1]
        have h2_0 : (l2.filter (fun x => decide (Odd x))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro z hz; simp [Nat.not_odd_iff_even.mpr (hev_ev z (hCev_sp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1]
        have hxb_odd : Odd (x_b - 1) := by rcases (hev_ev x_b hxb_mem).1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        simp [C_fin, List.filter_append, h1_0, h2_0, hxb_odd]
      have hCfin_sum : C_fin.sum + 1 = C_ev.sum := by
        have := congrArg List.sum hCev_sp; simp [C_fin] at this ⊢; omega
      exact hbuild C_fin Q1 C0 Q0 (forall₂_le_trans hCfin_le (forall₂_le_trans hle_ev hle_C1)) hle_Q1 hC0Q0_perm
        (by have := congrArg List.length hCev_sp; simp [C_fin] at this ⊢; clear * - this hlen_ev hlen_C1 hC0_len; omega)
        (by clear * - hlen_Q1 hQ0_len; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact (hev_ev x (hCev_sp ▸ List.mem_append_left _ h1)).2
          · rcases List.mem_cons.mp h2 with rfl | h3
            · omega
            · exact (hev_ev x (hCev_sp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h3))).2)
        ⟨x_b - 1, List.mem_append_right _ (List.mem_cons_self), by omega⟩
        hge1_Q1
        (by clear * - hQ1_odd_nq hcp; omega)
        (by clear * - hCfin_odd1 hQ1_odd_nq hcp; omega)
        (by clear * - hCfin_sum hCev_sum hQ1_sum_nq hcp hb2_eq; omega)

/-- Case 2B of Subcase 2 (1 < oc). -/
private lemma h3_s2_case2B {d p q s b1 b2 : ℕ} {b c : Multiset ℕ} {Lc : List ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hb1 : 2 ≤ b1) (hb2_eq : b2 = c.card + s)
    (hLc_coe : (Lc : Multiset ℕ) = c) (hLc_len : Lc.length = c.card)
    (hLc_sum : Lc.sum = d) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hbc_sum : (b1 + b2) + c.card = p + q) (_hb_sum_eq : b1 + 2 * b2 = d)
    (hfinish : ∀ {d' : ℕ}, d' = d → ∀ (C P Q : List ℕ),
      ((C ++ P ++ Q : List ℕ) : Multiset ℕ) = c → HasC2Leaves d' p q s b1 C P Q →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z)
    (hoc_mod : (Lc.filter (fun y => decide (Odd y))).length % 2 = b1 % 2)
    (hoc_le : ¬ (Lc.filter (fun y => decide (Odd y))).length ≤ b1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set oc := (Lc.filter (fun y => decide (Odd y))).length
  set O_all := Lc.filter (fun y => decide (Odd y))
  set E_all := Lc.filter (fun y => decide (Even y))
  have hOE_perm : Lc.Perm (O_all ++ E_all) := list_perm_partition_odd_even Lc
  have hO_sort : O_all.Pairwise (· ≤ ·) := hLc_sort.filter _
  have hO_odd : ∀ x ∈ O_all, Odd x := fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this
  have hO_ge3 : ∀ x ∈ O_all, 3 ≤ x := fun x hx => by
    have h2 := hLc_ge2 x (List.mem_of_mem_filter hx); rcases hO_odd x hx with ⟨k, rfl⟩; omega
  have hE_ev : ∀ x ∈ E_all, Even x ∧ 2 ≤ x := fun x hx =>
    ⟨by have := (List.mem_filter.mp hx).2; simpa using this, hLc_ge2 x (List.mem_of_mem_filter hx)⟩
  set k_rem := oc - b1
  set O_rem := O_all.take k_rem
  set O_dec_orig := O_all.drop k_rem
  set O_dec := O_dec_orig.map (fun x => x - 1)
  set E_orig := E_all ++ O_dec_orig
  set E_dec := E_all ++ O_dec
  have hOall_len : O_all.length = oc := rfl
  have hOrem_len : O_rem.length = k_rem := by simp [O_rem, k_rem, hOall_len]
  have hOdec_len : O_dec_orig.length = b1 := by simp [O_dec_orig, k_rem, hOall_len]; omega
  have hOrem_even : Even O_rem.length := Nat.even_iff.mpr (by omega)
  have hOrem_pos : 2 ≤ O_rem.length := by rcases hOrem_even with ⟨k, hk⟩; omega
  have hOrem_odd : ∀ x ∈ O_rem, Odd x := fun x hx => hO_odd x (List.mem_of_mem_take hx)
  have hOrem_ge3 : ∀ x ∈ O_rem, 3 ≤ x := fun x hx => hO_ge3 x (List.mem_of_mem_take hx)
  have hOrem_sort : O_rem.Pairwise (· ≤ ·) := hO_sort.take
  have hEdec_ev : ∀ x ∈ E_dec, Even x ∧ 2 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hE_ev x h
    · rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
      have hyo := hO_odd y (List.mem_of_mem_drop hy)
      have hy3 := hO_ge3 y (List.mem_of_mem_drop hy)
      rcases hyo with ⟨k, rfl⟩; exact ⟨⟨k, by omega⟩, by omega⟩
  have hOdec_le : List.Forall₂ (· ≤ ·) O_dec O_dec_orig := forall₂_le_map_sub_one O_dec_orig
  have hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig :=
    forall₂_append (forall₂_le_refl _) hOdec_le
  have hOdec_sum : O_dec.sum + b1 = O_dec_orig.sum := by
    have h1 : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → (L.map (fun x => x - 1)).sum + L.length = L.sum := by
      intro L hL; induction L with
      | nil => simp
      | cons a t ih =>
        have ha := hL a (List.mem_cons_self)
        have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)); simp; omega
    have := h1 O_dec_orig (fun x hx => by have := hO_ge3 x (List.mem_of_mem_drop hx); omega)
    rw [hOdec_len] at this; exact this
  have hE_sub : E_orig.sum - E_dec.sum = b1 := by simp [E_orig, E_dec]; omega
  have hOrem_Eorig_perm : (O_rem ++ E_orig).Perm Lc := by
    have h1 : (O_rem ++ E_orig).Perm (O_all ++ E_all) := by
      simp only [E_orig]
      have ha : (O_rem ++ (E_all ++ O_dec_orig)).Perm ((O_rem ++ O_dec_orig) ++ E_all) :=
        (List.Perm.append_left O_rem List.perm_append_comm).trans (by rw [List.append_assoc])
      rw [show O_rem ++ O_dec_orig = O_all from List.take_append_drop k_rem O_all] at ha
      exact ha
    exact h1.trans hOE_perm.symm
  have hcard_dec : 2 * (O_rem.length + E_dec.length) + s = p + q - b1 := by
    have h1 := hOrem_Eorig_perm.length_eq
    simp [E_orig, E_dec, O_dec] at h1 ⊢; omega
  have hsum_dec : O_rem.sum + E_dec.sum = p + q - b1 + s := by
    have h1 := hOrem_Eorig_perm.sum_eq
    simp [E_orig, E_dec] at h1 ⊢; omega
  set m := O_rem.length / 2
  have hOrem_2m : O_rem.length = 2 * m := by rcases hOrem_even with ⟨k, hk⟩; omega
  set O_small := O_rem.take m
  set O_big := O_rem.drop m
  have hOb_len : O_big.length = m := by simp [O_big, hOrem_2m]; omega
  have hOs_len : O_small.length = m := by simp [O_small, hOrem_2m]; omega
  have hCbase_le : List.Forall₂ (· ≤ ·) (O_big ++ E_dec) (O_big ++ E_orig) :=
    forall₂_append (forall₂_le_refl _) hE_le
  by_cases hp_le : p ≤ m + E_dec.length
  · -- Subcase 2B1: p ≤ m + |E_dec|, dp = 0, dq = b1, P = []!
    set pool_d := O_big ++ E_dec
    set pool_o := O_big ++ E_orig
    set Cf := pool_d.take p
    set Qf := O_small ++ pool_d.drop p
    set Co := pool_o.take p
    set Qo := O_small ++ pool_o.drop p
    have hleC : List.Forall₂ (· ≤ ·) Cf Co := forall₂_take hCbase_le p
    have hleQ : List.Forall₂ (· ≤ ·) Qf Qo :=
      forall₂_append (forall₂_le_refl _) (forall₂_drop hCbase_le p)
    have hOb_ne : O_big ≠ [] := by intro h0; rw [h0] at hOb_len; simp at hOb_len; omega
    rcases List.exists_cons_of_ne_nil hOb_ne with ⟨x0, tl0, hOb_eq⟩
    have hx0_C : x0 ∈ Cf := by
      have hp_eq : pool_d = x0 :: (tl0 ++ E_dec) := by simp [pool_d, hOb_eq]
      rw [show Cf = pool_d.take p from rfl, hp_eq, show p = (p - 1) + 1 by omega, List.take_succ_cons]
      exact List.mem_cons_self
    have hCodd_le : (Cf.filter (fun x => decide (Odd x))).length ≤ m := by
      have h1 : (Cf.filter (fun x => decide (Odd x))).length ≤ (pool_d.filter (fun x => decide (Odd x))).length := by
        have hp : Cf ++ pool_d.drop p = pool_d := List.take_append_drop p pool_d
        have hlen := congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) hp
        rw [List.filter_append, List.length_append] at hlen; omega
      have h2 : (pool_d.filter (fun x => decide (Odd x))).length = m := by
        rw [show pool_d = O_big ++ E_dec from rfl, List.filter_append, List.length_append]
        have ha : (O_big.filter (fun x => decide (Odd x))).length = m := by
          rw [List.filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (List.mem_of_mem_drop hx)]), hOb_len]
        have hb' : (E_dec.filter (fun x => decide (Odd x))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; simp [Nat.not_odd_iff_even.mpr (hEdec_ev x hx).1]
        omega
      omega
    have hQodd_ge : m ≤ (Qf.filter (fun x => decide (Odd x))).length := by
      rw [show Qf = O_small ++ pool_d.drop p from rfl, List.filter_append, List.length_append]
      have ha : (O_small.filter (fun x => decide (Odd x))).length = m := by
        rw [List.filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (List.mem_of_mem_take hx)]), hOs_len]
      omega
    have hCoQo_perm : (Co ++ Qo).Perm Lc := by
      have h1 : (Co ++ Qo).Perm (O_small ++ (Co ++ pool_o.drop p)) := by
        simp only [Qo, ← List.append_assoc]
        exact (List.Perm.append_right (pool_o.drop p) List.perm_append_comm).trans (by rw [List.append_assoc])
      rw [show Co ++ pool_o.drop p = pool_o from List.take_append_drop p pool_o] at h1
      have h2 : (O_small ++ pool_o).Perm (O_rem ++ E_orig) := by
        simp only [pool_o, ← List.append_assoc]
        exact List.Perm.append_right E_orig (by rw [List.take_append_drop])
      exact h1.trans (h2.trans hOrem_Eorig_perm)
    have hCfQf_perm : (Cf ++ Qf).Perm (O_rem ++ E_dec) := by
      have h1 : (Cf ++ Qf).Perm (O_small ++ (Cf ++ pool_d.drop p)) := by
        simp only [Qf, ← List.append_assoc]
        exact (List.Perm.append_right (pool_d.drop p) List.perm_append_comm).trans (by rw [List.append_assoc])
      rw [show Cf ++ pool_d.drop p = pool_d from List.take_append_drop p pool_d] at h1
      exact h1.trans (by
        simp only [pool_d, ← List.append_assoc]
        exact List.Perm.append_right E_dec (by rw [List.take_append_drop]))
    have hx0_Ob : x0 ∈ O_big := by rw [hOb_eq]; exact List.mem_cons_self
    have hbase := hasC2_caseA_exact (p := p) (q := q - b1) (s := s) (C := Cf) (Q := Qf) (by omega)
      (by simp [Cf, pool_d, hOb_len]; omega)
      (fun x hx => by
        rcases List.mem_append.mp (List.mem_of_mem_take hx) with h | h
        · have := hOrem_ge3 x (List.mem_of_mem_drop h); omega
        · exact (hEdec_ev x h).2)
      ⟨x0, hx0_C, hOrem_ge3 x0 (List.mem_of_mem_drop hx0_Ob)⟩
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · have := hOrem_ge3 x (List.mem_of_mem_take h); omega
        · rcases List.mem_append.mp (List.mem_of_mem_drop h) with h1 | h1
          · have := hOrem_ge3 x (List.mem_of_mem_drop h1); omega
          · have := (hEdec_ev x h1).2; omega)
      (by omega) (by omega)
      (by have := hCfQf_perm.length_eq; simp at this; omega)
      (by have := hCfQf_perm.sum_eq; simp at this; omega)
    have h1 := hbase.toLeaves.inc_C_q hleC rfl
    have h2 := h1.inc_Q hleQ rfl
    have hCo_ge := forall₂_le_sum_le hleC
    have hQo_ge := forall₂_le_sum_le hleQ
    have hsum_co : Co.sum + Qo.sum = d := by rw [← List.sum_append, hCoQo_perm.sum_eq, hLc_sum]
    have hsum_cf : Cf.sum + Qf.sum = p + q - b1 + s := by rw [← List.sum_append, hCfQf_perm.sum_eq]; simp [hsum_dec]
    have hq_eq : q - b1 + (Co.sum - Cf.sum) + (Qo.sum - Qf.sum) = q := by omega
    have hr_eq : 0 + (Co.sum - Cf.sum) + (Qo.sum - Qf.sum) = b1 := by omega
    rw [hq_eq, hr_eq] at h2
    exact hfinish (by omega) Co [] Qo (by rw [← hLc_coe, List.append_nil]; exact Multiset.coe_eq_coe.mpr hCoQo_perm) h2
  · -- Subcase 2B2: p > m + |E_dec| -> C_base = O_big ++ E_dec contains ALL b1 decremented vertices!
    by_cases hp_close : p ≤ m + E_dec.length + b1
    · set dp := p - (m + E_dec.length)
      set dq := b1 - dp
      set C_base := O_big ++ E_dec
      have hOb_ne : O_big ≠ [] := by intro h0; rw [h0] at hOb_len; simp at hOb_len; omega
      rcases List.exists_cons_of_ne_nil hOb_ne with ⟨x0, _, hOb_eq⟩
      have hCodd : (C_base.filter (fun x => decide (Odd x))).length = m := by
        rw [List.filter_append, List.length_append]
        have ha : (O_big.filter (fun x => decide (Odd x))).length = m := by
          rw [List.filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (List.mem_of_mem_drop hx)]), hOb_len]
        have hb' : (E_dec.filter (fun x => decide (Odd x))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; simp [Nat.not_odd_iff_even.mpr (hEdec_ev x hx).1]
        omega
      have hQodd : (O_small.filter (fun x => decide (Odd x))).length = m := by
        rw [List.filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (List.mem_of_mem_take hx)]), hOs_len]
      have hx0_Ob : x0 ∈ O_big := by rw [hOb_eq]; exact List.mem_cons_self
      have hdim_eq : (p - dp) + (q - dq) + s = p + q - b1 + s := by
        clear * - hp_le hp_close hcard_dec hOrem_2m hp3 hpq hs2 hb1; omega
      have hbase : HasC2List ((p - dp) + (q - dq) + s) (p - dp) (q - dq) s C_base [] O_small :=
        hasC2_caseA_exact (C := C_base) (Q := O_small)
          (by clear * - hp_le hp_close hp3 hOrem_pos hOrem_2m; omega)
          (by simp [C_base, hOb_len]; clear * - hp_le hp_close; omega)
          (fun x hx => by
            rcases List.mem_append.mp hx with h | h
            · have := hOrem_ge3 x (List.mem_of_mem_drop h); omega
            · exact (hEdec_ev x h).2)
          ⟨x0, List.mem_append_left E_dec hx0_Ob, hOrem_ge3 x0 (List.mem_of_mem_drop hx0_Ob)⟩
          (fun x hx => by have := hOrem_ge3 x (List.mem_of_mem_take hx); omega)
          (by clear * - hQodd hOrem_pos hOrem_2m; omega)
          (by clear * - hCodd hQodd; omega)
          (by simp [C_base, hOb_len, hOs_len]; clear * - hcard_dec hOrem_2m hp_le hp_close hpq hb1; omega)
          (by
            have hsp := congrArg List.sum (List.take_append_drop m O_rem)
            simp only [List.sum_append] at hsp
            change O_small.sum + O_big.sum = O_rem.sum at hsp
            simp only [C_base, List.sum_append]
            clear * - hsp hsum_dec hdim_eq; omega)
      have hsum_diff : (O_big ++ E_orig).sum - C_base.sum = dp + dq := by
        have hEle := forall₂_le_sum_le hE_le
        simp only [C_base, List.sum_append]
        clear * - hEle hE_sub hp_le hp_close; omega
      rcases forall₂_le_split hCbase_le hsum_diff with ⟨M, hle_CM, hle_MO, hsub_CM, hsub_MO⟩
      have h1 := hbase.toLeaves.inc_C_p dp hle_CM hsub_CM
      have h2 := h1.inc_C_q hle_MO hsub_MO
      have hp_eq : p - dp + dp = p := by clear * - hp_le hp_close; omega
      have hq_eq : q - dq + dq = q := by clear * - hp_le hp_close hcard_dec hOrem_2m hbc_sum hpq hb1; omega
      have hr_eq : 0 + dp + dq = b1 := by clear * - hp_le hp_close; omega
      rw [hp_eq, hq_eq, hr_eq] at h2
      have hperm_fin : (O_big ++ E_orig ++ O_small).Perm Lc := by
        have h1' : (O_big ++ E_orig ++ O_small).Perm (O_big ++ O_small ++ E_orig) := by
          have h : (O_big ++ (E_orig ++ O_small)).Perm (O_big ++ (O_small ++ E_orig)) :=
            List.Perm.append_left O_big List.perm_append_comm
          simpa only [List.append_assoc] using h
        have h2' : (O_big ++ O_small).Perm O_rem :=
          List.perm_append_comm.trans (by rw [List.take_append_drop])
        exact h1'.trans ((List.Perm.append_right E_orig h2').trans hOrem_Eorig_perm)
      exact hfinish (by clear * - hdim_eq hd_eq hcard_dec hOrem_2m hbc_sum hp_le hp_close hpq hb1; omega)
        (O_big ++ E_orig) [] O_small
        (by rw [← hLc_coe, List.append_nil]; exact Multiset.coe_eq_coe.mpr hperm_fin) h2
    · -- p > m + |E_dec| + b1: use h3_s2_ocgt_B_pref!
      have hE_b1_ge : ∀ x ∈ O_small, b1 * (x - 3) ≤ E_dec.sum - 2 * E_dec.length := by
        intro x hx
        rcases List.getElem_of_mem hx with ⟨i, hi, hx_eq⟩
        have hOdec_ge : ∀ y ∈ O_dec, x - 1 ≤ y := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
          have hle := List.pairwise_iff_getElem.mp hO_sort i (k_rem + j) (by omega) (by omega) (by omega)
          have h1 : O_small[i] = O_all[i]'(by omega) := by
            simp only [O_small, O_rem, List.getElem_take]
          have h2 : O_dec_orig[j] = O_all[k_rem + j]'(by omega) := List.getElem_drop
          rw [← hx_eq, h1, h2]; omega
        have hsum_Odec : b1 * (x - 1) ≤ O_dec.sum := by
          have := list_length_mul_le_sum (L := O_dec) (a := x - 1) hOdec_ge
          rw [show O_dec.length = b1 by simp [O_dec, hOdec_len]] at this; exact this
        have hsum_Eall : 2 * E_all.length ≤ E_all.sum := by
          have := list_length_mul_le_sum (L := E_all) (a := 2) (fun y hy => (hE_ev y hy).2)
          omega
        have hsub_mul : b1 * (x - 3) + 2 * b1 = b1 * (x - 1) := by
          have hx3 : 3 ≤ x := hOrem_ge3 x (List.mem_of_mem_take hx)
          calc b1 * (x - 3) + 2 * b1 = b1 * (x - 3) + b1 * 2 := by ring
            _ = b1 * ((x - 3) + 2) := (Nat.mul_add b1 (x - 3) 2).symm
            _ = b1 * (x - 1) := by congr 1; omega
        have hOdec_len' : O_dec.length = b1 := by simp [O_dec, hOdec_len]
        simp only [E_dec, List.sum_append, List.length_append, hOdec_len']
        clear * - hsum_Odec hsum_Eall hsub_mul; omega
      rcases h3_s2_ocgt_B_pref hb1 hs2 hpq hOrem_odd hOrem_ge3 hOrem_sort hOrem_even hOrem_pos
        hEdec_ev hE_le hE_sub hE_b1_ge (by clear * - hp_close hOrem_2m; omega) hcard_dec hsum_dec with
        ⟨P_b, Q_b, dp, hdp_le, hPQ_perm, hle_Cb, hsub_Cb, hC2_b⟩
      set dq := b1 - dp
      have hdiff_b : (O_big ++ E_orig).sum - (O_big ++ E_dec).sum = dp + dq := by
        change (O_big ++ E_orig).sum - (O_big ++ E_dec).sum = b1 at hsub_Cb
        clear * - hsub_Cb hdp_le; omega
      rcases forall₂_le_split hle_Cb hdiff_b with
        ⟨M, hle_CM, hle_MO, hsub_CM, hsub_MO⟩
      have h1 := hC2_b.toLeaves.inc_C_p dp hle_CM hsub_CM
      have h2 := h1.inc_C_q hle_MO hsub_MO
      have hp_eq : p - dp + dp = p := by clear * - hdp_le hp_close; omega
      have hq_eq : q - dq + dq = q := by clear * - hdp_le hp_close hpq hbc_sum; omega
      have hr_eq : 0 + dp + dq = b1 := by clear * - hdp_le; omega
      rw [hp_eq, hq_eq, hr_eq] at h2
      have hperm_fin : ((O_big ++ E_orig) ++ P_b ++ Q_b).Perm Lc := by
        have h1' : ((O_big ++ E_orig) ++ P_b ++ Q_b).Perm (O_big ++ (P_b ++ Q_b) ++ E_orig) := by
          have h : (O_big ++ (E_orig ++ (P_b ++ Q_b))).Perm (O_big ++ ((P_b ++ Q_b) ++ E_orig)) :=
            List.Perm.append_left O_big List.perm_append_comm
          simpa only [List.append_assoc] using h
        have h2' : (O_big ++ (P_b ++ Q_b)).Perm O_rem :=
          (List.Perm.append_left O_big hPQ_perm).trans (List.perm_append_comm.trans (by rw [List.take_append_drop]))
        exact h1'.trans ((List.Perm.append_right E_orig h2').trans hOrem_Eorig_perm)
      exact hfinish (by clear * - hd_eq hdp_le hp_close hpq hbc_sum; omega) (O_big ++ E_orig) P_b Q_b
        (by rw [← hLc_coe]; exact Multiset.coe_eq_coe.mpr hperm_fin) h2

/-- Subcase 2 (`b ⊆ {1, 2}`, `2 ≤ b.count 1`, `1 ∉ c`, `3 ≤ p ≤ q`, `2 ≤ s`): complete proof via `HasC2Leaves`. -/
private lemma h3_subcase2_b_le2 {d p q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hd_eq : p + q + s = d) (hbc_sum : b.card + c.card = p + q)
    (hb1 : 2 ≤ b.count 1) (hble2 : ∀ x ∈ b, x ≤ 2) (h1nc : 1 ∉ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ⟨hb_card_eq, hb_sum_eq⟩ := multiset_card_sum_12 hb.1 hble2
  rw [hb.2.1] at hb_sum_eq
  set b1 := b.count 1
  set b2 := b.count 2
  have hb2_eq : b2 = c.card + s := by omega
  have hb_rep : b = Multiset.replicate b2 2 + Multiset.replicate b1 1 := by
    ext m
    by_cases hm1 : m = 1
    · subst hm1; simp [b1, b2, Multiset.count_replicate]
    · by_cases hm2 : m = 2
      · subst hm2; simp [b1, b2, Multiset.count_replicate]
      · have hmnb : m ∉ b := fun hmb => by have := hb.1 m hmb; have := hble2 m hmb; omega
        simp [Multiset.count_eq_zero.mpr hmnb, Multiset.count_replicate, Ne.symm hm1, Ne.symm hm2]
  set Lc := c.sort (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = c := Multiset.sort_eq c (· ≤ ·)
  have hLc_len : Lc.length = c.card := by rw [← Multiset.coe_card, hLc_coe]
  have hLc_sum : Lc.sum = d := by rw [← Multiset.sum_coe, hLc_coe, hc.2.1]
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by
    have hyc : y ∈ c := hLc_coe ▸ Multiset.mem_coe.mpr hy
    have := hc.1 y hyc; have h1 : y ≠ 1 := fun h => h1nc (h ▸ hyc); omega
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort c (· ≤ ·)
  have hfinish : ∀ {d' : ℕ} (hd' : d' = d) (C P Q : List ℕ),
      ((C ++ P ++ Q : List ℕ) : Multiset ℕ) = c →
      HasC2Leaves d' p q s b1 C P Q →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro d' hd' C P Q hcpq hL
    have hz_eq : Multiset.replicate ((d' - b1) / 2) 2 + Multiset.replicate b1 1 = b := by
      rw [hb_rep, show (d' - b1) / 2 = b2 by omega]
    exact realizable_swap_bc (realizable_cast hd' (hL.toRealizable hcpq hz_eq))
  set oc := (Lc.filter (fun y => decide (Odd y))).length
  have hoc_mod : oc % 2 = b1 % 2 := by
    have hm := multiset_sum_mod2_eq_odd_card c
    have hfilt : (Lc.filter (fun y => decide (Odd y)) : Multiset ℕ) = c.filter Odd := by
      rw [← hLc_coe]; simp [Multiset.filter_coe]
    have hcard_oc : oc = (c.filter Odd).card := by dsimp only [oc]; rw [← Multiset.coe_card, hfilt]
    rw [hc.2.1] at hm; omega
  by_cases hoc_le : oc ≤ b1
  · by_cases hcp : c.card ≤ p
    · -- Case 2A: oc ≤ b1 and c.card ≤ p -> all-even C_ev ≤ Lc!
      rcases list_make_even Lc hLc_ge2 with ⟨Lc1, hle1, hev1, hsub1, hlen1⟩
      have hLc1_le : Lc1.sum ≤ d := hLc_sum ▸ forall₂_le_sum_le hle1
      rcases list_shrink_even Lc1 hev1 (b1 - oc) (Nat.even_iff.mpr (by omega)) (by omega) with
        ⟨C_ev, hle2, hev2, hsub2, hlen2⟩
      have hC_ev_le_Lc : List.Forall₂ (· ≤ ·) C_ev Lc := forall₂_le_trans hle2 hle1
      have hC_ev_sum : C_ev.sum = 2 * b2 := by
        have := forall₂_le_sum_le hle2; omega
      set dp := p - min p (c.card + s)
      set dq := b1 - dp
      have hdp_le : dp ≤ b1 := by omega
      set p1 := p - dp
      set q1 := q - dq
      have hfeC : (C_ev.filter (fun x => decide (Odd x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp [Nat.not_odd_iff_even.mpr (hev2 x hx).1]
      have hC_ne : C_ev ≠ [] := by
        intro h0; rw [h0] at hlen2; simp at hlen2
        have : 1 ≤ c.card := by
          rcases Multiset.exists_mem_of_ne_zero (by intro h; rw [h] at hc; have := hc.2.1; simp at this; omega : c ≠ 0) with ⟨y, hy⟩
          exact Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy)
        omega
      have hbase : HasC2List (p1 + q1 + s) p1 q1 s C_ev [] [] :=
        hasC2_of_CPQ (lp := p1 - c.card) (lq := q1 - c.card) (dpP := 0) (dpQ := 0)
          hC_ne (fun x hx => (hev2 x hx).2)
          (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil))
          (by omega) (by simp [hlen2, hlen1, hLc_len]; omega) (by simp [hlen2, hlen1, hLc_len]; omega)
          (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp [hfeC]) (by simp [hC_ev_sum]; omega)
      rcases forall₂_le_split hC_ev_le_Lc (show Lc.sum - C_ev.sum = dp + dq by omega) with
        ⟨M, hle_CM, hle_ML, hsub_CM, hsub_ML⟩
      have h1 := hbase.toLeaves.inc_C_p dp hle_CM hsub_CM
      have h2 := h1.inc_C_q hle_ML hsub_ML
      have hp_eq : p1 + dp = p := by omega
      have hq_eq : q1 + dq = q := by omega
      have hr_eq : 0 + dp + dq = b1 := by omega
      rw [hp_eq, hq_eq, hr_eq] at h2
      exact hfinish (by omega) Lc [] [] (by simpa using hLc_coe) h2
    · exact h3_s2_case2C hp3 hpq hs2 hd_eq hb1 hb2_eq hLc_coe hLc_len hLc_sum hLc_ge2 hLc_sort
        (by omega) (by omega) hfinish hoc_le hcp
  · exact h3_s2_case2B hp3 hpq hs2 hd_eq hb1 hb2_eq hLc_coe hLc_len hLc_sum hLc_ge2 hLc_sort
      (by omega) (by omega) hfinish hoc_mod hoc_le

private lemma realizable_h1_oriented {d : ℕ} {A B C : Multiset ℕ}
    (hA : Branch d A) (hB : Branch d B) (hC : Branch d C)
    (hA4 : 4 ≤ A.card) (hC4 : 4 ≤ C.card)
    (hsum : A.card + B.card + C.card = d + 2)
    (hAr2 : (A.filter (2 ≤ ·)).card = 2) (h2nA : 2 ∉ A)
    (h1B : 1 ∈ B) (h1nC : 1 ∉ C)
    (hle2 : (∀ x ∈ A, x ≤ 2) ∨ (∀ x ∈ B, x ≤ 2) ∨ (∀ x ∈ C, x ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases shape_a_ge3 hA hA4 hAr2 h2nA with ⟨p, q, s, hp3, hpq, hs2, hA_eq, hd_eq, hA_card⟩
  have hB_le2 : ∀ x ∈ B, x ≤ 2 := by
    rcases hle2 with hAle | hBle | hCle
    · have hpA : p ∈ A := by rw [hA_eq]; exact Multiset.mem_cons_self _ _
      have := hAle p hpA; omega
    · exact hBle
    · exfalso
      have h2dvd : 2 ∣ C.gcd := by
        rw [Multiset.dvd_gcd]
        intro x hx
        have hpos := hC.1 x hx
        have hle := hCle x hx
        have hne1 : x ≠ 1 := fun h => h1nC (h ▸ hx)
        have hx2 : x = 2 := by omega
        rw [hx2]
      rw [hC.2.2.2] at h2dvd
      exact absurd (Nat.le_of_dvd (by omega) h2dvd) (by omega)
  have hbc_sum : B.card + C.card = p + q := by omega
  have hb1_pos : 1 ≤ B.count 1 := Multiset.count_pos.mpr h1B
  by_cases hb1_ge2 : 2 ≤ B.count 1
  · rw [hA_eq]
    exact h3_subcase2_b_le2 hB hC hp3 hpq hs2 hd_eq hbc_sum hb1_ge2 hB_le2 h1nC
  · have hb1_eq1 : B.count 1 = 1 := by omega
    have ⟨hB_card, hB_sum⟩ := multiset_card_sum_12 hB.1 hB_le2
    rw [hB.2.1, hb1_eq1] at hB_sum
    rw [hb1_eq1] at hB_card
    set k := B.count 2
    have hB_eq : B = 1 ::ₘ Multiset.replicate k 2 := by
      ext m
      by_cases hm1 : m = 1
      · subst hm1; simp [hb1_eq1, Multiset.count_replicate]
      · by_cases hm2 : m = 2
        · subst hm2; simp [k]
        · have hmn : m ∉ B := fun hm => by have := hB.1 m hm; have := hB_le2 m hm; omega
          rw [Multiset.count_eq_zero.mpr hmn, Multiset.count_cons_of_ne hm1, Multiset.count_replicate,
            if_neg (Ne.symm hm2)]
    have hC2 : ∀ x ∈ C, 2 ≤ x := fun x hx => by
      have := hC.1 x hx; have h1 : x ≠ 1 := fun h => h1nC (h ▸ hx); omega
    have hres := realizable_c2_odd (d := d) (p := p) (q := q) (s := s) (k := k) (b := C)
      (by omega) hC hp3 hpq hs2 hd_eq (by omega) hC4 hC2
    rw [hA_eq, hB_eq]
    exact realizable_swap_bc hres

private lemma solution_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro d _hd10 a b c ha hb hc ha4 hab hbc hsum _hc6 _hra4 _hrb2 _hrc2 hr_eq h2nb h2nc h2ones hle2 _ _ _ _
  have hb4 : 4 ≤ b.card := le_trans ha4 hab
  have hc4 : 4 ≤ c.card := le_trans hb4 hbc
  rcases hr_eq with hrb_eq | hrc_eq
  · have h2nb' : 2 ∉ b := h2nb hrb_eq
    have h1b_m : 1 ∈ b := mem_one_of_r2 hb hb4 hrb_eq
    rcases h2ones with ⟨h1a, _, h1nc⟩ | ⟨_, h1nb, _⟩ | ⟨h1na, _, h1c⟩
    · have hres := realizable_h1_oriented hb ha hc hb4 hc4 (by omega) hrb_eq h2nb' h1a h1nc
        (by rcases hle2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      exact realizable_rot_abc (realizable_rot_abc (realizable_swap_bc hres))
    · exact absurd h1b_m h1nb
    · have hres := realizable_h1_oriented hb hc ha hb4 ha4 (by omega) hrb_eq h2nb' h1c h1na
        (by rcases hle2 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      exact realizable_rot_abc (realizable_rot_abc hres)
  · have h2nc' : 2 ∉ c := h2nc hrc_eq
    have h1c_m : 1 ∈ c := mem_one_of_r2 hc hc4 hrc_eq
    rcases h2ones with ⟨_, _, h1nc⟩ | ⟨h1a, h1nb, _⟩ | ⟨h1na, h1b, _⟩
    · exact absurd h1c_m h1nc
    · have hres := realizable_h1_oriented hc ha hb hc4 hb4 (by omega) hrc_eq h2nc' h1a h1nb
        (by rcases hle2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      exact realizable_rot_abc hres
    · have hres := realizable_h1_oriented hc hb ha hc4 ha4 (by omega) hrc_eq h2nc' h1b h1na
        (by rcases hle2 with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
      exact realizable_rot_abc (realizable_swap_bc hres)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1.solution_main
