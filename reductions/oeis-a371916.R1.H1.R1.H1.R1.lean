import OMAReductions.R_oeis_a371916_R1_H1_R1
import Mathlib

-- Reduction oeis-a371916.R1.H1.R1.H1.R1 of step oeis-a371916.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/- A short-return criterion for OEIS A371916.

H1 and H2 are proved below. H3 is an open condition on matching
residues of four consecutive terms. It uses neither a test for
zeros in their sum nor a threshold for that sum. The suffix
length d can grow with the prefix length N.

For a given incoming carry there are at most 5905 ways to add a
column of four nonzero digits without writing a zero. If any term
is already exhausted there are at most 10^4 - 9^4 = 3439 choices.
Keep separate counts for fully present columns and arbitrary
columns. The bounds close since 5905 + 3*3439 ≤ 3*5905.

Among visits with zero-free sums, at most 3*5905^d different keys
occur in each block of length 64*5905^d. Count one fresh visit
per key and block. A repeat of the entire state forces periodicity,
so only returns at distinct states need to be charged to H3. -/

namespace OMA.R_oeis_a371916_R1_H1_R1_H1_R1

open OMA.S_oeis_a371916 Finset

/-- Count suffix states, first with all four terms reaching the top
column and then allowing arbitrary leading padding. -/
def H1 : Prop :=
  let R := fun i : ℕ => a i + a (i+1) + a (i+2) + a (i+3)
  let V := fun d i : ℕ =>
    ((a i % 10^d, a (i+1) % 10^d), (a (i+2) % 10^d, a (i+3) % 10^d))
  let A := fun d i : ℕ => 10^d ≤ 10*a i ∧ 10^d ≤ 10*a (i+1) ∧
    10^d ≤ 10*a (i+2) ∧ 10^d ≤ 10*a (i+3)
  ∀ T : Finset ℕ, (∀ i ∈ T, (Nat.digits 10 (R i)).count 0 = 0) → ∀ d : ℕ,
    ((T.filter (A d)).image (V d)).card ≤ 5905^d ∧
      (T.image (V d)).card ≤ 3*5905^d

/-- A deterministic packing inequality for visits to a small set. -/
def H2 : Prop :=
  ∀ (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)) (S : Finset ℕ) (M N : ℕ),
    0 < M → 256*M ≤ N → S ⊆ range N → (S.image f).card ≤ 3*M →
    16*(S.filter (fun i => ∃ j ∈ S, j < i ∧ i ≤ j + 64*M ∧ f j = f i)).card ≤ N →
    8*S.card ≤ N

/-- Open. On arbitrarily long prefixes, choose a scale with few
short returns of the four simultaneous residues at distinct states. -/
def H3 : Prop :=
  let X := fun i : ℕ => ((a i, a (i+1)), (a (i+2), a (i+3)))
  let V := fun d i : ℕ =>
    ((a i % 10^d, a (i+1) % 10^d), (a (i+2) % 10^d, a (i+3) % 10^d))
  ∀ L : ℕ, ∃ N d : ℕ, L ≤ N ∧ 256*5905^d ≤ N ∧
    16*((range N).filter (fun i => ∃ j ∈ range N, j < i ∧ i ≤ j + 64*5905^d ∧
      V d j = V d i ∧ X j ≠ X i)).card ≤ N

lemma zero_test (x d : ℕ) (hx : 10^d ≤ x) (hz : (Nat.digits 10 x).count 0 = 0) :
    x / 10^d % 10 ≠ 0 := by
  have hd := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr hx
  rw [← Nat.getD_digits x d (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ hd]
  intro h
  have hm := List.getElem_mem hd
  rw [h] at hm
  exact List.not_mem_of_count_eq_zero hz hm

lemma a_shape (i d : ℕ) (h : a i / 10^d % 10 = 0) : a i < 10^d := by
  have filtered (m : ℕ) : (Nat.digits 10 (zeroless m)).count 0 = 0 := by
    rw [zeroless, Nat.digits_ofDigits 10 (by decide)]
    · apply List.count_eq_zero_of_not_mem
      simp
    · intro k hk
      exact Nat.digits_lt_base (by decide) (List.mem_filter.mp hk).1
    · intro hl
      exact of_decide_eq_true (List.mem_filter.mp (List.getLast_mem hl)).2
  have hz : (Nat.digits 10 (a i)).count 0 = 0 := by
    match i with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => rw [a]; exact filtered _
  exact lt_of_not_ge fun hx => zero_test (a i) d hx hz h

lemma digit_pair_count (c : ℕ) :
    (∑ p ∈ Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9,
      if (c + p.1 + p.2) % 10 ≠ 0 then 1 else 0 : ℕ) =
        72 + (if c % 10 ≠ 0 then 1 else 0) := by
  have h : ∀ r : Fin 10, (∑ p ∈ Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9,
      if (r.val + p.1 + p.2) % 10 ≠ 0 then 1 else 0 : ℕ) =
        72 + (if r.val ≠ 0 then 1 else 0) := by decide +kernel
  refine Eq.trans ?_ (h ⟨c % 10, Nat.mod_lt _ (by decide)⟩)
  refine sum_congr rfl fun p _ => ?_
  change (if (c + p.1 + p.2) % 10 ≠ 0 then 1 else 0 : ℕ) =
    if (c % 10 + p.1 + p.2) % 10 ≠ 0 then 1 else 0
  rw [show (c + p.1 + p.2) % 10 = (c % 10 + p.1 + p.2) % 10 by omega]

lemma column_bound (c : ℕ) :
    (((Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9) ×ˢ (Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9)).filter
      (fun t => (c + t.1.1 + t.1.2 + t.2.1 + t.2.2)%10 ≠ 0)).card ≤ 5905 := by
  rw [card_filter, sum_product]
  simp_rw [digit_pair_count]
  rw [sum_add_distrib, sum_const, card_product, Nat.card_Icc, digit_pair_count c]
  split <;> decide

lemma lift_bound {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (T : Finset ℕ) (old : ℕ → α) (digits : ℕ → β) (nextVal : ℕ → γ)
    (C : α → Finset β) (K : ℕ) (cnt : ∀ x, (C x).card ≤ K)
    (adm : ∀ i ∈ T, digits i ∈ C (old i))
    (det : ∀ i j : ℕ, old i = old j → digits i = digits j → nextVal i = nextVal j) :
    (T.image nextVal).card ≤ (T.image old).card * K := by
  have rep : ∀ y ∈ T.image nextVal, ∃ i ∈ T, nextVal i = y := fun _ hy => mem_image.mp hy
  choose! pick hp he using rep
  let key : γ → (Σ _ : α, β) := fun y => ⟨old (pick y), digits (pick y)⟩
  calc
    (T.image nextVal).card ≤ ((T.image old).sigma (fun x => C x)).card := by
      apply card_le_card_of_injOn key
      · intro y hy
        exact mem_sigma.mpr ⟨mem_image_of_mem old (hp y hy), adm _ (hp y hy)⟩
      · intro y hy z hz h
        have hold : old (pick y) = old (pick z) := congrArg Sigma.fst h
        have hd : digits (pick y) = digits (pick z) := congrArg (fun p => p.2) h
        exact (he y hy).symm.trans ((det _ _ hold hd).trans (he z hz))
    _ = ∑ x ∈ T.image old, (C x).card := card_sigma _ _
    _ ≤ ∑ _x ∈ T.image old, K := sum_le_sum fun x _ => cnt x
    _ = (T.image old).card * K := by rw [sum_const, smul_eq_mul]

lemma packing {α : Type} [DecidableEq α] (f : ℕ → α) (S : Finset ℕ) (M N : ℕ)
    (sm : 0 < M) (big : 256*M ≤ N) (sub : S ⊆ range N) (cnt : (S.image f).card ≤ 3*M)
    (few : 16*(S.filter (fun i => ∃ j ∈ S, j < i ∧ i ≤ j + 64*M ∧ f j = f i)).card ≤ N) :
    8*S.card ≤ N := by
  let seen := fun i => ∃ j ∈ S, j < i ∧ i ≤ j + 64*M ∧ f j = f i
  let : DecidablePred seen := fun i => by unfold seen; infer_instance
  change 16 * (S.filter seen).card ≤ N at few
  have close (i j : ℕ) (e : i/(64*M) = j/(64*M)) : i ≤ j + 64*M := by
    have hi := Nat.mod_add_div i (64*M)
    rw [e] at hi
    have hj := Nat.mul_div_le j (64*M)
    have hr := Nat.mod_lt i (show 0 < 64*M by omega)
    omega
  -- Within a block, each value can occur at most once among fresh visits.
  have pack : (S.filter (fun i => ¬ seen i)).card ≤
      (S.image f ×ˢ range (N/(64*M)+1)).card := by
    apply card_le_card_of_injOn (fun i => (f i, i/(64*M)))
    · intro i hi
      have hiS := (mem_filter.mp hi).1
      exact mem_product.mpr ⟨mem_image_of_mem f hiS,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (sub hiS)).le))⟩
    · intro i hi j hj he
      obtain ⟨hiS, fi⟩ := mem_filter.mp hi
      obtain ⟨hjS, fj⟩ := mem_filter.mp hj
      obtain ⟨val, block⟩ := Prod.mk.inj he
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (fj ⟨i, hiS, lt, close j i block.symm, val⟩).elim
      · exact eq
      · exact (fi ⟨j, hjS, gt, close i j block, val.symm⟩).elim
  rw [card_product, card_range] at pack
  have fresh : 16 * (S.filter (fun i => ¬ seen i)).card ≤ N := by
    calc
      _ ≤ 16 * (3*M * (N/(64*M)+1)) :=
        Nat.mul_le_mul_left _ (pack.trans (Nat.mul_le_mul_right _ cnt))
      _ ≤ N := by linarith only [Nat.mul_div_le N (64*M), big]
  have split := card_filter_add_card_filter_not (s := S) seen
  omega

-- Bound the raw sums directly, adapting the finite supremum argument
-- of @MonMothma1ABY in of_period.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a371916.R1.H1.R1.lean (via LTS Wiki)
lemma of_repeat {i j : ℕ} (lt : i < j)
    (eq : ((a i, a (i+1)), (a (i+2), a (i+3))) =
      ((a j, a (j+1)), (a (j+2), a (j+3)))) :
    OMA.R_oeis_a371916_R1_H1_R1.H1 := by
  have same (k : Fin 4) : a (i+k.val) = a (j+k.val) := by
    obtain ⟨p, q⟩ := Prod.mk.inj eq
    obtain ⟨e0, e1⟩ := Prod.mk.inj p
    obtain ⟨e2, e3⟩ := Prod.mk.inj q
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  obtain ⟨N, P, hp, period⟩ := OMA.R_oeis_a371916_R1.return_implies_period lt same
  unfold OMA.R_oeis_a371916_R1_H1_R1.H1
  intro R
  have cycle (m : ℕ) (hm : N ≤ m) : R (m+P) = R m := by
    unfold R
    rw [show m+P+1 = m+1+P by omega, show m+P+2 = m+2+P by omega,
      show m+P+3 = m+3+P by omega, period m hm,
      period (m+1) (by omega), period (m+2) (by omega), period (m+3) (by omega)]
  let B := (range (N+P)).sup R
  have bound (m : ℕ) : R m ≤ B := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases small : m < N+P
      · exact le_sup (f := R) (mem_range.mpr small)
      have e := cycle (m-P) (by omega)
      rw [Nat.sub_add_cancel (by omega : P ≤ m)] at e
      exact e.le.trans (ih _ (by omega))
  refine ⟨B, fun L => ⟨L, le_rfl, ?_⟩⟩
  simp [not_lt_of_ge (bound _)]

lemma column_sum (x y z w q : ℕ) (hq : 0 < q) :
    ((x+y+z+w) / q) % 10 =
      ((x%q + y%q + z%q + w%q)/q + x/q%10 + y/q%10 + z/q%10 + w/q%10) % 10 := by
  have eq : x+y+z+w = (x%q + y%q + z%q + w%q) + q*(x/q+y/q+z/q+w/q) := by
    simp only [mul_add]
    have hx := Nat.mod_add_div x q
    have hy := Nat.mod_add_div y q
    have hz := Nat.mod_add_div z q
    have hw := Nat.mod_add_div w q
    omega
  rw [eq, Nat.add_mul_div_left _ _ hq]
  omega

lemma decimal_succ (x d : ℕ) :
    x % 10^(d+1) = x % 10^d + 10^d * (x / 10^d % 10) := by
  rw [pow_succ, Nat.mod_mul]

set_option maxRecDepth 4096 in
lemma suffix_bound : H1 := by
  let R := fun i : ℕ => a i + a (i+1) + a (i+2) + a (i+3)
  let V := fun d i : ℕ =>
    ((a i % 10^d, a (i+1) % 10^d), (a (i+2) % 10^d, a (i+3) % 10^d))
  let A := fun d i : ℕ => 10^d ≤ 10*a i ∧ 10^d ≤ 10*a (i+1) ∧
    10^d ≤ 10*a (i+2) ∧ 10^d ≤ 10*a (i+3)
  intro T hz d
  change ∀ i ∈ T, (Nat.digits 10 (R i)).count 0 = 0 at hz
  change ((T.filter (A d)).image (V d)).card ≤ 5905^d ∧
    (T.image (V d)).card ≤ 3*5905^d
  induction d with
  | zero =>
    have h (S : Finset ℕ) : (S.image (V 0)).card ≤ 1 := by
      apply card_le_one.mpr
      rintro x hx y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      simp [V, Nat.mod_one]
    simpa using And.intro (h (T.filter (A 0))) ((h T).trans (by decide : 1 ≤ 3))
  | succ d ih =>
    let D := fun i : ℕ =>
      ((a i / 10^d % 10, a (i+1) / 10^d % 10),
        (a (i+2) / 10^d % 10, a (i+3) / 10^d % 10))
    let carry := fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      (x.1.1 + x.1.2 + x.2.1 + x.2.2)/10^d
    let P := (Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9) ×ˢ (Icc (1:ℕ) 9 ×ˢ Icc (1:ℕ) 9)
    let C := fun x => P.filter fun t =>
      (carry x + t.1.1 + t.1.2 + t.2.1 + t.2.2)%10 ≠ 0
    let U := T.filter (A (d+1))
    let W := T \ U
    have det (i j : ℕ) (h : V d i = V d j) (g : D i = D j) :
        V (d+1) i = V (d+1) j := by
      simp only [V, D, Prod.mk.injEq] at h g ⊢
      simp only [decimal_succ, h.1.1, h.1.2, h.2.1, h.2.2, g.1.1, g.1.2, g.2.1, g.2.2,
        and_self]
    have sub : U ⊆ T.filter (A d) := by
      intro i hi
      obtain ⟨mem, one, two, three, four⟩ := mem_filter.mp hi
      have h := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ d)
      exact mem_filter.mpr ⟨mem, h.trans one, h.trans two, h.trans three, h.trans four⟩
    have adm : ∀ i ∈ U, D i ∈ C (V d i) := by
      intro i hi
      have mem := (mem_filter.mp hi).1
      have full := (mem_filter.mp hi).2
      simp only [A, pow_succ] at full
      have digit (k : ℕ) (h : 10^d ≤ a k) : a k / 10^d % 10 ∈ Icc 1 9 := by
        have hn : a k / 10^d % 10 ≠ 0 := fun e => h.not_gt (a_shape k d e)
        exact mem_Icc.mpr (by omega)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨digit i (by omega),
        digit (i+1) (by omega)⟩, mem_product.mpr ⟨digit (i+2) (by omega),
          digit (i+3) (by omega)⟩⟩, ?_⟩
      have nz := zero_test (R i) d (by unfold R; omega) (hz i mem)
      unfold R at nz
      rw [column_sum _ _ _ _ _ (by positivity)] at nz
      exact nz
    have active : (U.image (V (d+1))).card ≤ 5905^(d+1) := by
      rw [pow_succ]
      exact (lift_bound U (V d) D (V (d+1)) C 5905 (fun x => column_bound (carry x))
        adm det).trans (Nat.mul_le_mul_right _ ((card_le_card (image_mono (V d) sub)).trans ih.1))
    refine ⟨active, ?_⟩
    -- If a term is too short, at least one new digit is padding.
    let F := (range 10 ×ˢ range 10) ×ˢ (range 10 ×ˢ range 10)
    have pin : P ⊆ F := by
      intro x hx
      simp only [P, F, mem_product, mem_Icc, mem_range] at hx ⊢
      omega
    have gap : (F \ P).card ≤ 3439 := by
      rw [card_sdiff_of_subset pin]
      simp [F, P, card_product, Nat.card_Icc]
    have pad : ∀ i ∈ W, D i ∈ F \ P := by
      intro i hi
      have mem := (mem_sdiff.mp hi).1
      have short := (mem_sdiff.mp hi).2
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · simp only [F, D, mem_product, mem_range]
        omega
      intro nonzero
      simp only [P, D, mem_product, mem_Icc] at nonzero
      have gd (x : ℕ) (h : 1 ≤ x / 10^d % 10) : 10^d ≤ x := by
        by_contra! e
        rw [Nat.div_eq_of_lt e] at h
        omega
      apply short
      refine mem_filter.mpr ⟨mem, ?_⟩
      have h1 := gd _ nonzero.1.1.1
      have h2 := gd _ nonzero.1.2.1
      have h3 := gd _ nonzero.2.1.1
      have h4 := gd _ nonzero.2.2.1
      simp only [A, pow_succ]
      omega
    have small : (W.image (V (d+1))).card ≤ 3*5905^d * 3439 :=
      (lift_bound W (V d) D (V (d+1)) (fun _ => F \ P) 3439 (fun _ => gap)
        pad det).trans (Nat.mul_le_mul_right _ ((card_le_card
          (image_mono (V d) (show W ⊆ T from sdiff_subset))).trans ih.2))
    have split : T = U ∪ W := (union_sdiff_of_subset (filter_subset _ _)).symm
    rw [split, image_union]
    apply (card_union_le _ _).trans
    rw [pow_succ] at active ⊢
    omega

lemma visits_bound : H2 := by
  intro f S M N
  exact packing f S M N

/-- A return to the exact state already gives a periodic tail. In the
other case every repeated suffix is a collision between distinct states. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a371916_R1_H1_R1.H1 := by
  intro bound pack sparse
  let R := fun i : ℕ => a i + a (i+1) + a (i+2) + a (i+3)
  let V := fun d i : ℕ =>
    ((a i % 10^d, a (i+1) % 10^d), (a (i+2) % 10^d, a (i+3) % 10^d))
  let X := fun i : ℕ => ((a i, a (i+1)), (a (i+2), a (i+3)))
  by_cases repeatState : ∃ i j : ℕ, i < j ∧ X i = X j
  · obtain ⟨i, j, lt, eq⟩ := repeatState
    exact of_repeat lt eq
  refine ⟨0, ?_⟩
  intro L
  obtain ⟨N, d, long, big, few⟩ := sparse L
  refine ⟨N, long, ?_⟩
  let S := (range N).filter fun i => 0 < R i ∧ (Nat.digits 10 (R i)).count 0 = 0
  have sub : S ⊆ range N := filter_subset _ _
  have hz : ∀ i ∈ S, (Nat.digits 10 (R i)).count 0 = 0 :=
    fun _ hi => (mem_filter.mp hi).2.2
  have cnt : (S.image (V d)).card ≤ 3*5905^d := (bound S hz d).2
  have localBound : 16*(S.filter (fun i => ∃ j ∈ S, j < i ∧ i ≤ j + 64*5905^d ∧
      V d j = V d i)).card ≤ N := by
    refine le_trans (Nat.mul_le_mul_left 16 (card_le_card ?_)) few
    intro i hi
    obtain ⟨mem, j, prev, lt, near, same⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub mem, j, sub prev, lt, near, same,
      fun eq => repeatState ⟨j,i,lt,eq⟩⟩
  have ans := pack (V d) S (5905^d) N (by positivity) big sub cnt localBound
  simpa only [S, R, card_filter] using ans

end OMA.R_oeis_a371916_R1_H1_R1_H1_R1
