import OMAStatements.S_mo_34995

open OMA.S_mo_34995

private theorem p_subset_np : P ⊆ NP := by
  classical
  rintro L ⟨M, r, p, hp⟩
  refine ⟨M, 0, p, fun x _ => decide (x ∈ L), ?_, ?_⟩
  · intro x w hw
    have he : w = [] := by simpa using hw
    subst w
    exact ⟨r x, hp x⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], Nat.zero_le _, decide_eq_true hx⟩
    · rintro ⟨w, _, hw⟩
      exact of_decide_eq_true hw

-- 若两个答案各有多项式上界，则两者之和给出全局上界。
private theorem hard_side (t : List Bool → ℕ) (c : List Bool → Bool)
    (h : ¬ ∃ p : Polynomial ℕ, ∀ x, t x ≤ p.eval x.length) :
    ∃ b : Bool, ∀ p : Polynomial ℕ, ∃ x, c x = b ∧ p.eval x.length < t x := by
  by_contra! hb
  obtain ⟨p, hp⟩ := hb false
  obtain ⟨q, hq⟩ := hb true
  apply h
  refine ⟨p + q, fun x => ?_⟩
  rw [Polynomial.eval_add]
  cases e : c x with
  | false => exact (hp x e).trans (Nat.le_add_right _ _)
  | true => exact (hq x e).trans (Nat.le_add_left _ _)

-- 在第 n 步同时超过枚举中的前 n+1 个多项式，且避开所有较短的串。
private theorem hard_sequence (t : List Bool → ℕ) (c : List Bool → Bool) (b : Bool)
    (h : ∀ p : Polynomial ℕ, ∃ x, c x = b ∧ p.eval x.length < t x) :
    ∃ xs : ℕ → List Bool, StrictMono (fun n => (xs n).length) ∧
      (∀ n, c (xs n) = b) ∧
      ∀ p : Polynomial ℕ, ∃ N : ℕ, ∀ n ≥ N, p.eval (xs n).length < t (xs n) := by
  have : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  obtain ⟨e, he⟩ := exists_surjective_nat (Polynomial ℕ)
  let bound (n : ℕ) : Polynomial ℕ := ∑ i ∈ Finset.range (n + 1), e i
  have pick : ∀ n k : ℕ, ∃ x : List Bool, k < x.length ∧ c x = b ∧
      (bound n).eval x.length < t x := by
    intro n k
    obtain ⟨a, ha⟩ := ((List.finite_length_le Bool k).image t).bddAbove
    obtain ⟨x, hx, ht⟩ := h (bound n + Polynomial.C a)
    rw [Polynomial.eval_add, Polynomial.eval_C] at ht
    refine ⟨x, ?_, hx, lt_of_le_of_lt (Nat.le_add_right _ _) ht⟩
    by_contra! hlen
    have hsmall : t x ≤ a := ha ⟨x, hlen, rfl⟩
    exact (not_lt_of_ge hsmall) (lt_of_le_of_lt (Nat.le_add_left _ _) ht)
  choose f hf using pick
  let xs : ℕ → List Bool := Nat.rec (motive := fun _ => List Bool)
    (f 0 0) (fun i x => f (i + 1) x.length)
  have hxs (n : ℕ) : c (xs n) = b ∧ (bound n).eval (xs n).length < t (xs n) := by
    cases n with
    | zero => exact (hf 0 0).2
    | succ i => exact (hf (i + 1) (xs i).length).2
  refine ⟨xs, strictMono_nat_of_lt_succ (fun i => (hf (i + 1) (xs i).length).1),
    fun n => (hxs n).1, ?_⟩
  intro p
  obtain ⟨i, rfl⟩ := he p
  refine ⟨i, fun n hn => lt_of_le_of_lt ?_ (hxs n).2⟩
  unfold bound
  rw [Polynomial.eval_finsetSum]
  exact Finset.single_le_sum (f := fun j => (e j).eval (xs n).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem OMA.solution : type_of% @OMA.S_mo_34995.main := by
  classical
  constructor
  · intro hne
    obtain ⟨L, hL, hnot⟩ := Set.not_subset.mp
      (show ¬ NP ⊆ P from fun h => hne (Set.Subset.antisymm p_subset_np h))
    refine ⟨L, hL, fun M r => ?_⟩
    obtain ⟨b, hb⟩ := hard_side (fun x => (r x).steps) (fun x => decide (x ∈ L))
      (fun ⟨p, hp⟩ => hnot ⟨M, r, p, hp⟩)
    obtain ⟨xs, hmono, hc, ht⟩ := hard_sequence _ _ b hb
    refine ⟨b, xs, hmono, fun n => ?_, ht⟩
    rw [← hc n]
    exact (decide_eq_true_iff).symm
  · rintro ⟨L, hL, hhard⟩ heq
    rw [← heq] at hL
    obtain ⟨M, r, p, hp⟩ := hL
    obtain ⟨_, xs, _, _, ht⟩ := hhard M r
    obtain ⟨N, hN⟩ := ht p
    exact (not_lt_of_ge (hp (xs N))) (hN N le_rfl)
