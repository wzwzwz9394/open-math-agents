import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2

-- Reduction minimum-matchsticks-for-consecutive-squares.R2.H1.R1 of step minimum-matchsticks-for-consecutive-squares.R2.H1
-- Credit: @justinehler

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1

open Finset

/-- Tight top-pair regime: after reflection symmetry `u ↦ 47 - u`, the side-46 interval shares
an endpoint with `{0, 47}` inside `[0, 47]`, giving `46 ≤ M 46`. -/
def H1 : Prop :=
  ∀ M : ZMod 144 → ℕ,
    M 0 = 47 → M 47 = 47 → (∀ u : ZMod 144, M u ≤ 47) →
    46 ≤ M 46 →
    11 ≤ (univ.filter fun u : ZMod 144 => 19 ≤ M u).card →
    419 ≤ ∑ u : ZMod 144, M u →
    (∀ k ∈ Icc 1 47, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) →
    448 ≤ ∑ u : ZMod 144, M u

/-- Wide top-chain regime: after reflection symmetry `u ↦ 47 - u`, the side-46 interval extends
outside `[0, 47]` from `47` to `93`, giving `46 ≤ M 93`. -/
def H2 : Prop :=
  ∀ M : ZMod 144 → ℕ,
    M 0 = 47 → M 47 = 47 → (∀ u : ZMod 144, M u ≤ 47) →
    46 ≤ M 93 →
    11 ≤ (univ.filter fun u : ZMod 144 => 19 ≤ M u).card →
    419 ≤ ∑ u : ZMod 144, M u →
    (∀ k ∈ Icc 1 47, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) →
    448 ≤ ∑ u : ZMod 144, M u

/-- Disjoint top-pair regime: the side-46 interval is disjoint from `{0, 47}`, so at least
four residues have height at least `46`. -/
def H3 : Prop :=
  ∀ M : ZMod 144 → ℕ,
    M 0 = 47 → M 47 = 47 → (∀ u : ZMod 144, M u ≤ 47) →
    4 ≤ (univ.filter fun u : ZMod 144 => 46 ≤ M u).card →
    11 ≤ (univ.filter fun u : ZMod 144 => 19 ≤ M u).card →
    419 ≤ ∑ u : ZMod 144, M u →
    (∀ k ∈ Icc 1 47, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) →
    448 ≤ ∑ u : ZMod 144, M u

/-- The 2D endpoint-activation set `D x 0` has cardinality equal to the sum of per-abscissa
maximum heights `M u`. -/
lemma card_D_eq_sum_M (x : ℕ → ZMod 144) :
    ((Icc 1 47).biUnion fun k =>
      ({x k, x k + k} : Finset (ZMod 144)) ×ˢ
        ((range k).image fun i : ℕ => (0 : ℕ → ZMod 144) k + i)).card =
      ∑ u : ZMod 144, ((Icc (1 : ℕ) 47).filter fun k =>
        u ∈ ({x k, x k + k} : Finset (ZMod 144))).sup id := by
  let S (u : ZMod 144) := (Icc (1 : ℕ) 47).filter fun k =>
    u ∈ ({x k, x k + k} : Finset (ZMod 144))
  let M (u : ZMod 144) := (S u).sup id
  have hM_le (u : ZMod 144) : M u ≤ 47 :=
    Finset.sup_le fun k hk => (mem_Icc.mp (mem_filter.mp hk).1).2
  have hset :
      ((Icc 1 47).biUnion fun k =>
        ({x k, x k + k} : Finset (ZMod 144)) ×ˢ
          ((range k).image fun i : ℕ => (0 : ℕ → ZMod 144) k + i)) =
      univ.biUnion fun u : ZMod 144 =>
        ({u} : Finset (ZMod 144)) ×ˢ ((range (M u)).image fun i : ℕ => (i : ZMod 144)) := by
    ext ⟨u, v⟩
    simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton, mem_image, mem_range,
      Pi.zero_apply, zero_add]
    constructor
    · rintro ⟨k, hk, hu, i, hi, rfl⟩
      refine ⟨u, rfl, i, hi.trans_le ?_, rfl⟩
      exact le_sup (f := id) (mem_filter.mpr ⟨hk, hu⟩)
    · rintro ⟨u', rfl, i, hi, rfl⟩
      have hne : (S u).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        simp [M, hempty] at hi
      have hmem : M u ∈ S u := by
        simpa [M] using sup_mem_of_nonempty (f := id) hne
      obtain ⟨hk, hu⟩ := mem_filter.mp hmem
      exact ⟨M u, hk, hu, i, hi, rfl⟩
  rw [hset, card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [card_product, card_singleton, one_mul, card_image_of_injOn, card_range]
    intro i hi j hj hij
    have hi' : i < 144 := (mem_range.mp hi).trans_le ((hM_le u).trans (by omega))
    have hj' : j < 144 := (mem_range.mp hj).trans_le ((hM_le u).trans (by omega))
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hval
    exact hval
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp1 hp2
    exact huv ((mem_singleton.mp (mem_product.mp hp1).1).symm.trans
      (mem_singleton.mp (mem_product.mp hp2).1))

/-- Tail-sum identity expressing `∑ u, M u` as the sum of the 47 level-set cardinalities. -/
lemma sum_M_eq_sum_levels (M : ZMod 144 → ℕ) (hM : ∀ u : ZMod 144, M u ≤ 47) :
    ∑ u : ZMod 144, M u =
      ∑ m ∈ Icc 1 47, (univ.filter fun u : ZMod 144 => m ≤ M u).card := by
  calc
    ∑ u : ZMod 144, M u
        = ∑ u : ZMod 144, ((Icc 1 47).filter fun m => m ≤ M u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hf : ((Icc 1 47).filter fun m => m ≤ M u) = Icc 1 (M u) := by
            ext m
            simp only [mem_filter, mem_Icc]
            have := hM u
            omega
          rw [hf, Nat.card_Icc]
          omega
    _ = ∑ u : ZMod 144, ∑ m ∈ Icc 1 47, (if m ≤ M u then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [card_filter]
    _ = ∑ m ∈ Icc 1 47, ∑ u : ZMod 144, (if m ≤ M u then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ m ∈ Icc 1 47, (univ.filter fun u : ZMod 144 => m ≤ M u).card := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [card_filter]

/-- Pure-integer frequency-2 Fourier bound: any subset of `ZMod 144` whose difference set covers
`Icc 19 47` has cardinality at least `11`. -/
lemma fourier_level_19 (A : Finset (ZMod 144))
    (hcov : ∀ k ∈ Icc (19 : ℕ) 47, ∃ u ∈ A, u + (k : ZMod 144) ∈ A) :
    11 ≤ A.card := by
  let c0 : ℕ → ℤ := fun i =>
    match i with
    | 0 => 500 | 1 => 498 | 2 => 492 | 3 => 482 | 4 => 469 | 5 => 453
    | 6 => 433 | 7 => 409 | 8 => 383 | 9 => 353 | 10 => 321 | 11 => 286
    | 12 => 250 | 13 => 211 | 14 => 171 | 15 => 129 | 16 => 86 | 17 => 43
    | 18 => 0 | 19 => -43 | 20 => -86 | 21 => -129 | 22 => -171 | 23 => -211
    | 24 => -249 | 25 => -286 | 26 => -321 | 27 => -353 | 28 => -383 | 29 => -409
    | 30 => -433 | 31 => -453 | 32 => -469 | 33 => -482 | 34 => -492 | 35 => -498 | _ => 0
  let s0 : ℕ → ℤ := fun i =>
    match i with
    | 0 => 0 | 1 => 43 | 2 => 86 | 3 => 129 | 4 => 171 | 5 => 211
    | 6 => 249 | 7 => 286 | 8 => 321 | 9 => 353 | 10 => 383 | 11 => 409
    | 12 => 433 | 13 => 453 | 14 => 469 | 15 => 482 | 16 => 492 | 17 => 498
    | 18 => 500 | 19 => 498 | 20 => 492 | 21 => 482 | 22 => 469 | 23 => 453
    | 24 => 433 | 25 => 409 | 26 => 383 | 27 => 353 | 28 => 321 | 29 => 286
    | 30 => 250 | 31 => 211 | 32 => 171 | 33 => 129 | 34 => 86 | 35 => 43 | _ => 0
  let c72 : ℕ → ℤ := fun n =>
    if n % 72 < 36 then c0 (n % 72) else -c0 (n % 72 - 36)
  let s72 : ℕ → ℤ := fun n =>
    if n % 72 < 36 then s0 (n % 72) else -s0 (n % 72 - 36)
  let c (u : ZMod 144) : ℤ := c72 u.val
  let s (u : ZMod 144) : ℤ := s72 u.val
  let w : ℕ → ℤ := fun d =>
    match d with
    | 19 => 271434 | 20 => 292738 | 21 => 313984 | 22 => 334624 | 23 => 354920
    | 24 => 374356 | 25 => 392621 | 26 => 409746 | 27 => 425875 | 28 => 440613
    | 29 => 453999 | 30 => 465683 | 31 => 475679 | 32 => 483948 | 33 => 490727
    | 34 => 495335 | 35 => 498117 | 36 => 498965 | 37 => 498117 | 38 => 495335
    | 39 => 490727 | 40 => 483948 | 41 => 475679 | 42 => 465683 | 43 => 453999
    | 44 => 440613 | 45 => 425875 | 46 => 409746 | 47 => 392621 | _ => 0
  have hnorm0 : ∀ i : Fin 36, c0 i.val ^ 2 + s0 i.val ^ 2 ≤ 250000 := by decide
  have hnorm (u : ZMod 144) : c u ^ 2 + s u ^ 2 ≤ 250000 := by
    dsimp only [c, s, c72, s72]
    split_ifs with h
    · exact hnorm0 ⟨u.val % 72, h⟩
    · simpa only [neg_sq] using hnorm0 ⟨u.val % 72 - 36, by omega⟩
  have hker_nn (u v : ZMod 144) : 0 ≤ 250000 - (c u * c v + s u * s v) := by
    have h1 := hnorm u
    have h2 := hnorm v
    have hsq : 0 ≤ (c u - c v) ^ 2 + (s u - s v) ^ 2 := by positivity
    nlinarith
  have hc72_shift (n : ℕ) : c72 (n + 36) = -c72 n := by
    dsimp only [c72]
    split_ifs with h1 h2 h3
    · omega
    · have : (n + 36) % 72 = n % 72 - 36 := by omega
      rw [this, neg_neg]
    · have : (n + 36) % 72 - 36 = n % 72 := by omega
      rw [this]
    · omega
  have hs72_shift (n : ℕ) : s72 (n + 36) = -s72 n := by
    dsimp only [s72]
    split_ifs with h1 h2 h3
    · omega
    · have : (n + 36) % 72 = n % 72 - 36 := by omega
      rw [this, neg_neg]
    · have : (n + 36) % 72 - 36 = n % 72 := by omega
      rw [this]
    · omega
  have hmod72 (n : ℕ) : c72 (n % 72) = c72 n ∧ s72 (n % 72) = s72 n := by
    simp [c72, s72]
  have hker_tab : ∀ i : Fin 36, ∀ j : Fin 29,
      w (j.val + 19) ≤ 250000 - (c72 i.val * c72 (i.val + (j.val + 19)) +
        s72 i.val * s72 (i.val + (j.val + 19))) := by decide
  have hker_shift (u : ZMod 144) (k : ℕ) (hk : k ∈ Icc 19 47) :
      w k ≤ 250000 - (c u * c (u + (k : ZMod 144)) + s u * s (u + (k : ZMod 144))) := by
    have hk1 : 19 ≤ k := (mem_Icc.mp hk).1
    have hk2 : k ≤ 47 := (mem_Icc.mp hk).2
    have hval : (u + (k : ZMod 144)).val % 72 = (u.val + k) % 72 := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
      exact Nat.mod_mod_of_dvd (u.val + k) (by decide : 72 ∣ 144)
    have hc_eq : c (u + (k : ZMod 144)) = c72 (u.val % 72 + k) := by
      dsimp only [c, c72]
      rw [hval, Nat.mod_add_mod]
    have hs_eq : s (u + (k : ZMod 144)) = s72 (u.val % 72 + k) := by
      dsimp only [s, s72]
      rw [hval, Nat.mod_add_mod]
    have hcu : c u = c72 (u.val % 72) := (hmod72 u.val).1.symm
    have hsu : s u = s72 (u.val % 72) := (hmod72 u.val).2.symm
    rw [hcu, hsu, hc_eq, hs_eq]
    by_cases hlt : u.val % 72 < 36
    · simpa [Nat.sub_add_cancel hk1] using
        hker_tab ⟨u.val % 72, hlt⟩ ⟨k - 19, by omega⟩
    · set r := u.val % 72 - 36
      have hr : r < 36 := by omega
      have hu_eq : u.val % 72 = r + 36 := by omega
      rw [hu_eq, hc72_shift, hs72_shift]
      have ha : r + 36 + k = (r + k) + 36 := by omega
      rw [ha, hc72_shift, hs72_shift]
      have hsimp : (-c72 r) * (-c72 (r + k)) + (-s72 r) * (-s72 (r + k)) =
          c72 r * c72 (r + k) + s72 r * s72 (r + k) := by ring
      rw [hsimp]
      simpa [Nat.sub_add_cancel hk1] using hker_tab ⟨r, hr⟩ ⟨k - 19, by omega⟩
  -- Pick one witness u_k in A for each k in Icc 19 47
  choose f hfA hfA' using fun (k : ℕ) (hk : k ∈ Icc 19 47) => hcov k hk
  let pairFn : ℕ × Bool → ZMod 144 × ZMod 144 := fun p =>
    if h : p.1 ∈ Icc 19 47 then
      if p.2 then (f p.1 h, f p.1 h + (p.1 : ZMod 144))
      else (f p.1 h + (p.1 : ZMod 144), f p.1 h)
    else (0, 0)
  let dom : Finset (ℕ × Bool) := (Icc 19 47) ×ˢ ({false, true} : Finset Bool)
  have hmaps : Set.MapsTo pairFn (dom : Set (ℕ × Bool)) ((A ×ˢ A : Finset _) : Set _) := by
    rintro ⟨k, b⟩ hp
    simp only [dom, mem_coe, mem_product] at hp
    simp only [pairFn, hp.1, dite_true, mem_coe, mem_product]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hfA' k hp.1, hfA k hp.1⟩
    · simp only [↓reduceIte]
      exact ⟨hfA k hp.1, hfA' k hp.1⟩
  have hinj : Set.InjOn pairFn (dom : Set (ℕ × Bool)) := by
    rintro ⟨k1, b1⟩ hp1 ⟨k2, b2⟩ hp2 heq
    simp only [dom, mem_coe, mem_product] at hp1 hp2
    have hk1 := mem_Icc.mp hp1.1
    have hk2 := mem_Icc.mp hp2.1
    simp only [pairFn, hp1.1, hp2.1, dite_true] at heq
    cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      have hd : (k1 : ZMod 144) = (k2 : ZMod 144) := by
        have := congrArg (fun z => z - f k1 hp1.1) heq.1
        rw [heq.2] at this
        simpa using this
      have hv := congrArg ZMod.val hd
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      simp [hv]
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      have hsum : ((k1 + k2 : ℕ) : ZMod 144) = 0 := by
        push_cast
        have h1 : f k1 hp1.1 + (k1 : ZMod 144) = f k2 hp2.1 := heq.1
        have h2 : f k1 hp1.1 = f k2 hp2.1 + (k2 : ZMod 144) := heq.2
        linear_combination h1 - h2
      have hv := congrArg ZMod.val hsum
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      have hsum : ((k1 + k2 : ℕ) : ZMod 144) = 0 := by
        push_cast
        have h1 : f k1 hp1.1 = f k2 hp2.1 + (k2 : ZMod 144) := heq.1
        have h2 : f k1 hp1.1 + (k1 : ZMod 144) = f k2 hp2.1 := heq.2
        linear_combination h2 - h1
      have hv := congrArg ZMod.val hsum
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    · simp only [↓reduceIte, Prod.mk.injEq] at heq
      have hd : (k1 : ZMod 144) = (k2 : ZMod 144) := by
        have := heq.2
        rw [heq.1] at this
        exact add_left_cancel this
      have hv := congrArg ZMod.val hd
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      simp [hv]
  -- Quadratic upper bound
  have hupper : ∑ p ∈ A ×ˢ A, (250000 - (c p.1 * c p.2 + s p.1 * s p.2)) ≤
      250000 * (A.card : ℤ) ^ 2 := by
    have hsplit : ∑ p ∈ A ×ˢ A, (250000 - (c p.1 * c p.2 + s p.1 * s p.2)) =
        250000 * (A.card : ℤ) ^ 2 - ((∑ u ∈ A, c u) ^ 2 + (∑ u ∈ A, s u) ^ 2) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hc2 : ∑ u ∈ A, ∑ v ∈ A, c u * c v = (∑ u ∈ A, c u) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
      have hs2 : ∑ u ∈ A, ∑ v ∈ A, s u * s v = (∑ u ∈ A, s u) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
      rw [hc2, hs2]
      ring
    have hsq_nn : 0 ≤ (∑ u ∈ A, c u) ^ 2 + (∑ u ∈ A, s u) ^ 2 := by positivity
    linarith
  -- Lower bound over the injective witness pairs
  have hsub : dom.image pairFn ⊆ A ×ˢ A := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact hmaps hq
  have hlower : ∑ p ∈ dom.image pairFn, (250000 - (c p.1 * c p.2 + s p.1 * s p.2)) ≤
      ∑ p ∈ A ×ˢ A, (250000 - (c p.1 * c p.2 + s p.1 * s p.2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hker_nn p.1 p.2
  have hdom_lb : 2 * ∑ k ∈ Icc 19 47, w k ≤
      ∑ p ∈ dom.image pairFn, (250000 - (c p.1 * c p.2 + s p.1 * s p.2)) := by
    rw [Finset.sum_image hinj]
    calc
      2 * ∑ k ∈ Icc 19 47, w k
          = ∑ p ∈ dom, w p.1 := by
            rw [Finset.mul_sum]
            simp only [dom, Finset.sum_product, Finset.sum_pair (by decide : false ≠ true)]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ p ∈ dom, (250000 - (c (pairFn p).1 * c (pairFn p).2 +
            s (pairFn p).1 * s (pairFn p).2)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases p with ⟨k, b⟩
            have hk : k ∈ Icc 19 47 := (mem_product.mp hp).1
            simp only [pairFn, hk, dite_true]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h := hker_shift (f k hk) k hk
              linarith
            · simp only [↓reduceIte]
              exact hker_shift (f k hk) k hk
  have hsum_w : 2 * ∑ k ∈ Icc 19 47, w k = 25011414 := by decide
  have hcard_sq : (25011414 : ℤ) ≤ 250000 * (A.card : ℤ) ^ 2 := by
    linarith [hsum_w, hdom_lb, hlower, hupper]
  by_contra hlt
  have hle10 : (A.card : ℤ) ≤ 10 := by omega
  have hsq100 : (A.card : ℤ) ^ 2 ≤ 100 := by nlinarith
  nlinarith

/-- Triangle-free Mantel bound for `m ≥ 24`: any subset of `ZMod 144` whose difference set covers
`Icc m 47` satisfies `4 * (48 - m) ≤ A.card ^ 2`. -/
lemma mantel_level_ge_24 (A : Finset (ZMod 144)) (m : ℕ) (hm1 : 24 ≤ m) (hm2 : m ≤ 47)
    (hcov : ∀ k ∈ Icc m 47, ∃ u ∈ A, u + (k : ZMod 144) ∈ A) :
    4 * (48 - m) ≤ A.card ^ 2 := by
  let isEdge (u v : ZMod 144) : Prop :=
    (v - u).val ∈ Icc m 47 ∨ (u - v).val ∈ Icc m 47
  let E := (A ×ˢ A).filter fun p => isEdge p.1 p.2
  let N (u : ZMod 144) := A.filter fun v => isEdge u v
  have hsymm (u v : ZMod 144) : isEdge u v ↔ isEdge v u := by
    simp only [isEdge, or_comm]
  -- Lower bound on directed edge count: 2 * (48 - m) ≤ E.card
  choose f hfA hfA' using fun k (hk : k ∈ Icc m 47) => hcov k hk
  let pairFn : ℕ × Bool → ZMod 144 × ZMod 144 := fun p =>
    if h : p.1 ∈ Icc m 47 then
      if p.2 then (f p.1 h, f p.1 h + (p.1 : ZMod 144))
      else (f p.1 h + (p.1 : ZMod 144), f p.1 h)
    else (0, 0)
  let dom : Finset (ℕ × Bool) := (Icc m 47) ×ˢ ({false, true} : Finset Bool)
  have hE_lb : 2 * (48 - m) ≤ E.card := by
    have hdom_card : dom.card = 2 * (48 - m) := by
      simp [dom, Nat.card_Icc]
      omega
    rw [← hdom_card]
    refine card_le_card_of_injOn pairFn ?_ ?_
    · rintro ⟨k, b⟩ hp
      simp only [dom, mem_coe, mem_product] at hp
      have hk := mem_Icc.mp hp.1
      simp only [pairFn, hp.1, dite_true, E, mem_coe, mem_filter, mem_product, isEdge]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hfA' k hp.1, hfA k hp.1⟩, Or.inr ?_⟩
        have hsub : f k hp.1 + (k : ZMod 144) - f k hp.1 = (k : ZMod 144) := by ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        exact hp.1
      · simp only [↓reduceIte]
        refine ⟨⟨hfA k hp.1, hfA' k hp.1⟩, Or.inl ?_⟩
        have hsub : f k hp.1 + (k : ZMod 144) - f k hp.1 = (k : ZMod 144) := by ring
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        exact hp.1
    · rintro ⟨k1, b1⟩ hp1 ⟨k2, b2⟩ hp2 heq
      simp only [dom, mem_coe, mem_product] at hp1 hp2
      have hk1 := mem_Icc.mp hp1.1
      have hk2 := mem_Icc.mp hp2.1
      simp only [pairFn, hp1.1, hp2.1, dite_true] at heq
      cases b1 <;> cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        have hd : (k1 : ZMod 144) = (k2 : ZMod 144) := by
          have := congrArg (fun z => z - f k1 hp1.1) heq.1
          rw [heq.2] at this
          simpa using this
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        simp [hv]
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        have hsum : ((k1 + k2 : ℕ) : ZMod 144) = 0 := by
          push_cast
          linear_combination heq.1 - heq.2
        have hv := congrArg ZMod.val hsum
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        have hsum : ((k1 + k2 : ℕ) : ZMod 144) = 0 := by
          push_cast
          linear_combination heq.2 - heq.1
        have hv := congrArg ZMod.val hsum
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      · simp only [↓reduceIte, Prod.mk.injEq] at heq
        have hd : (k1 : ZMod 144) = (k2 : ZMod 144) := by
          have := heq.2
          rw [heq.1] at this
          exact add_left_cancel this
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        simp [hv]
  -- Triangle-freeness: adjacent vertices have disjoint neighborhoods
  have hno_tri (u v : ZMod 144) (huv : isEdge u v) : Disjoint (N u) (N v) := by
    rw [disjoint_left]
    intro w hwu hwv
    have huw : isEdge u w := (mem_filter.mp hwu).2
    have hvw : isEdge v w := (mem_filter.mp hwv).2
    have hno_zero (a b c : ZMod 144)
        (hsum : a + b + c = 0)
        (ha : a.val ∈ Icc m 47 ∨ (-a).val ∈ Icc m 47)
        (hb : b.val ∈ Icc m 47 ∨ (-b).val ∈ Icc m 47)
        (hc : c.val ∈ Icc m 47 ∨ (-c).val ∈ Icc m 47) : False := by
      have hcast (z : ZMod 144) : ((z.val : ℕ) : ZMod 144) = z := ZMod.natCast_zmod_val z
      have htri3 (x y z : ℕ) (hx : m ≤ x ∧ x ≤ 47) (hy : m ≤ y ∧ y ≤ 47)
          (hz : m ≤ z ∧ z ≤ 47) (h0 : ((x + y + z : ℕ) : ZMod 144) = 0) : False := by
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      have htri21 (x y z : ℕ) (hx : m ≤ x ∧ x ≤ 47) (hy : m ≤ y ∧ y ≤ 47)
          (hz : m ≤ z ∧ z ≤ 47) (h0 : ((x + y : ℕ) : ZMod 144) = (z : ZMod 144)) : False := by
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
      · apply htri3 a.val b.val c.val (mem_Icc.mp ha) (mem_Icc.mp hb) (mem_Icc.mp hc)
        push_cast; simp only [hcast]; exact hsum
      · apply htri21 a.val b.val (-c).val (mem_Icc.mp ha) (mem_Icc.mp hb) (mem_Icc.mp hc)
        push_cast; simp only [hcast]; linear_combination hsum
      · apply htri21 a.val c.val (-b).val (mem_Icc.mp ha) (mem_Icc.mp hc) (mem_Icc.mp hb)
        push_cast; simp only [hcast]; linear_combination hsum
      · apply htri21 (-b).val (-c).val a.val (mem_Icc.mp hb) (mem_Icc.mp hc) (mem_Icc.mp ha)
        push_cast; simp only [hcast]; linear_combination -hsum
      · apply htri21 b.val c.val (-a).val (mem_Icc.mp hb) (mem_Icc.mp hc) (mem_Icc.mp ha)
        push_cast; simp only [hcast]; linear_combination hsum
      · apply htri21 (-a).val (-c).val b.val (mem_Icc.mp ha) (mem_Icc.mp hc) (mem_Icc.mp hb)
        push_cast; simp only [hcast]; linear_combination -hsum
      · apply htri21 (-a).val (-b).val c.val (mem_Icc.mp ha) (mem_Icc.mp hb) (mem_Icc.mp hc)
        push_cast; simp only [hcast]; linear_combination -hsum
      · apply htri3 (-a).val (-b).val (-c).val (mem_Icc.mp ha) (mem_Icc.mp hb) (mem_Icc.mp hc)
        push_cast; simp only [hcast]; linear_combination -hsum
    refine hno_zero (v - u) (w - v) (u - w) (by ring) ?_ ?_ ?_
    · simpa [isEdge, neg_sub] using huv
    · simpa [isEdge, neg_sub] using hvw
    · simpa [isEdge, neg_sub, or_comm] using huw
  have hdeg_sum (p : ZMod 144 × ZMod 144) (hp : p ∈ E) :
      (N p.1).card + (N p.2).card ≤ A.card := by
    have huv : isEdge p.1 p.2 := (mem_filter.mp hp).2
    rw [← card_union_of_disjoint (hno_tri p.1 p.2 huv)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Double counting ∑_{p ∈ E} (deg p.1 + deg p.2) = 2 * ∑_{u ∈ A} deg(u)^2
  have hE_card : E.card = ∑ u ∈ A, (N u).card := by
    have : E = A.biUnion fun u => ({u} : Finset (ZMod 144)) ×ˢ N u := by
      ext ⟨u, v⟩
      simp only [E, N, mem_filter, mem_product, mem_biUnion, mem_singleton]
      constructor
      · rintro ⟨⟨hu, hv⟩, h⟩
        exact ⟨u, hu, rfl, hv, h⟩
      · rintro ⟨u', hu', rfl, hv, h⟩
        exact ⟨⟨hu', hv⟩, h⟩
    rw [this, card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => by simp
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p hp1 hp2
      exact huv ((mem_singleton.mp (mem_product.mp hp1).1).symm.trans
        (mem_singleton.mp (mem_product.mp hp2).1))
  have hsum1 : ∑ p ∈ E, (N p.1).card = ∑ u ∈ A, (N u).card ^ 2 := by
    have hE_eq : E = A.biUnion fun u => ({u} : Finset (ZMod 144)) ×ˢ N u := by
      ext ⟨u, v⟩
      simp only [E, N, mem_filter, mem_product, mem_biUnion, mem_singleton]
      constructor
      · rintro ⟨⟨hu, hv⟩, h⟩; exact ⟨u, hu, rfl, hv, h⟩
      · rintro ⟨u', hu', rfl, hv, h⟩; exact ⟨⟨hu', hv⟩, h⟩
    rw [hE_eq, sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_product]
        simp [sq]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p hp1 hp2
      exact huv ((mem_singleton.mp (mem_product.mp hp1).1).symm.trans
        (mem_singleton.mp (mem_product.mp hp2).1))
  have hsum2 : ∑ p ∈ E, (N p.2).card = ∑ u ∈ A, (N u).card ^ 2 := by
    have hswap : ∑ p ∈ E, (N p.2).card = ∑ p ∈ E, (N p.1).card := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        simp only [E, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
      · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rintro ⟨u, v⟩ hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [E, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
      · intro p _; rfl
    rw [hswap, hsum1]
  have h2sum_sq : 2 * ∑ u ∈ A, (N u).card ^ 2 ≤ E.card * A.card := by
    have h := Finset.sum_le_sum hdeg_sum
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, smul_eq_mul] at h
    omega
  -- Cauchy-Schwarz: E.card^2 ≤ A.card * ∑ deg^2
  have hcs : E.card ^ 2 ≤ A.card * ∑ u ∈ A, (N u).card ^ 2 := by
    rw [hE_card]
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => ((N u).card : ℤ))
    exact_mod_cast h
  have hE_pos : 0 < E.card := by omega
  have h2E_le : 2 * E.card ≤ A.card ^ 2 := by
    have hmul : 2 * E.card ^ 2 ≤ A.card ^ 2 * E.card := by
      calc
        2 * E.card ^ 2 ≤ 2 * (A.card * ∑ u ∈ A, (N u).card ^ 2) := Nat.mul_le_mul_left 2 hcs
        _ = A.card * (2 * ∑ u ∈ A, (N u).card ^ 2) := by ring
        _ ≤ A.card * (E.card * A.card) := Nat.mul_le_mul_left A.card h2sum_sq
        _ = A.card ^ 2 * E.card := by ring
    nlinarith
  omega

/-- Combined Fourier + Mantel analytical lower bound: every valid height function on `ZMod 144`
has total sum at least `419`. -/
lemma sum_M_ge_419 (M : ZMod 144 → ℕ) (hM : ∀ u : ZMod 144, M u ≤ 47)
    (hcov : ∀ k ∈ Icc 1 47, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) :
    11 ≤ (univ.filter fun u : ZMod 144 => 19 ≤ M u).card ∧ 419 ≤ ∑ u : ZMod 144, M u := by
  let L (m : ℕ) : Finset (ZMod 144) := univ.filter fun u : ZMod 144 => m ≤ M u
  have hmono (a b : ℕ) (hab : a ≤ b) : (L b).card ≤ (L a).card := by
    refine card_le_card fun u hu => ?_
    simp only [L, mem_filter, mem_univ, true_and] at hu ⊢
    omega
  have hLcov (m : ℕ) (hm1 : 1 ≤ m) (k : ℕ) (hk : k ∈ Icc m 47) :
      ∃ u ∈ L m, u + (k : ZMod 144) ∈ L m := by
    have hk' : k ∈ Icc 1 47 := mem_Icc.mpr ⟨hm1.trans (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
    obtain ⟨u, hu1, hu2⟩ := hcov k hk'
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp hk).1.trans hu1⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp hk).1.trans hu2⟩⟩
  have h19 : 11 ≤ (L 19).card := fourier_level_19 (L 19) (hLcov 19 (by omega))
  have hmantel (m : ℕ) (hm1 : 24 ≤ m) (hm2 : m ≤ 47) : 4 * (48 - m) ≤ (L m).card ^ 2 :=
    mantel_level_ge_24 (L m) m hm1 hm2 (hLcov m (by omega))
  have h27 : 10 ≤ (L 27).card := by have := hmantel 27 (by omega) (by omega); nlinarith
  have h31 : 9 ≤ (L 31).card := by have := hmantel 31 (by omega) (by omega); nlinarith
  have h35 : 8 ≤ (L 35).card := by have := hmantel 35 (by omega) (by omega); nlinarith
  have h38 : 7 ≤ (L 38).card := by have := hmantel 38 (by omega) (by omega); nlinarith
  have h41 : 6 ≤ (L 41).card := by have := hmantel 41 (by omega) (by omega); nlinarith
  have h43 : 5 ≤ (L 43).card := by have := hmantel 43 (by omega) (by omega); nlinarith
  have h45 : 4 ≤ (L 45).card := by have := hmantel 45 (by omega) (by omega); nlinarith
  have h46 : 3 ≤ (L 46).card := by have := hmantel 46 (by omega) (by omega); nlinarith
  have h47 : 2 ≤ (L 47).card := by have := hmantel 47 (by omega) (by omega); nlinarith
  refine ⟨h19, ?_⟩
  rw [sum_M_eq_sum_levels M hM]
  let b : ℕ → ℕ := fun m =>
    if m ≤ 19 then 11
    else if m ≤ 27 then 10
    else if m ≤ 31 then 9
    else if m ≤ 35 then 8
    else if m ≤ 38 then 7
    else if m ≤ 41 then 6
    else if m ≤ 43 then 5
    else if m ≤ 45 then 4
    else if m ≤ 46 then 3
    else 2
  have hb_sum : ∑ m ∈ Icc 1 47, b m = 419 := by decide
  rw [← hb_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm1 := (mem_Icc.mp hm).1
  have hm2 := (mem_Icc.mp hm).2
  dsimp only [b]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact h19.trans (hmono m 19 h1)
  · exact h27.trans (hmono m 27 h2)
  · exact h31.trans (hmono m 31 h3)
  · exact h35.trans (hmono m 35 h4)
  · exact h38.trans (hmono m 38 h5)
  · exact h41.trans (hmono m 41 h6)
  · exact h43.trans (hmono m 43 h7)
  · exact h45.trans (hmono m 45 h8)
  · exact h46.trans (hmono m 46 h9)
  · have : m = 47 := by omega
    subst this
    exact h47

theorem main : H1 → H2 → H3 → OMA.R_minimum_matchsticks_for_consecutive_squares_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_minimum_matchsticks_for_consecutive_squares_R2.H1
  intro D x hx47
  dsimp only [D]
  rw [card_D_eq_sum_M x]
  let S (u : ZMod 144) := (Icc (1 : ℕ) 47).filter fun k =>
    u ∈ ({x k, x k + k} : Finset (ZMod 144))
  let M (u : ZMod 144) := (S u).sup id
  change 448 ≤ ∑ u : ZMod 144, M u
  have hM_le (u : ZMod 144) : M u ≤ 47 :=
    Finset.sup_le fun k hk => (mem_Icc.mp (mem_filter.mp hk).1).2
  have hM_cov (k : ℕ) (hk : k ∈ Icc 1 47) : ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k) := by
    refine ⟨x k, ?_, ?_⟩
    · exact le_sup (f := id) (mem_filter.mpr ⟨hk, by simp⟩)
    · exact le_sup (f := id) (mem_filter.mpr ⟨hk, by simp⟩)
  have hM0 : M 0 = 47 := by
    refine le_antisymm (hM_le 0) ?_
    have : 47 ∈ S 0 := mem_filter.mpr ⟨by decide, by simp [hx47]⟩
    exact le_sup (f := id) this
  have hM47 : M 47 = 47 := by
    refine le_antisymm (hM_le 47) ?_
    have : 47 ∈ S 47 := mem_filter.mpr ⟨by decide, by simp [hx47]⟩
    exact le_sup (f := id) this
  have ⟨h19, h419⟩ := sum_M_ge_419 M hM_le hM_cov
  -- Reflection u ↦ 47 - u preserves all hypotheses and sum
  let M' (u : ZMod 144) : ℕ := M (47 - u)
  have hsum_ref : ∑ u : ZMod 144, M' u = ∑ u : ZMod 144, M u := by
    refine Equiv.sum_comp (Equiv.subLeft (47 : ZMod 144)) M
  have hM'_le (u : ZMod 144) : M' u ≤ 47 := hM_le (47 - u)
  have hM'0 : M' 0 = 47 := by simpa [M'] using hM47
  have hM'47 : M' 47 = 47 := by simpa [M'] using hM0
  have hM'_cov (k : ℕ) (hk : k ∈ Icc 1 47) : ∃ u : ZMod 144, k ≤ M' u ∧ k ≤ M' (u + k) := by
    obtain ⟨u, hu1, hu2⟩ := hM_cov k hk
    refine ⟨47 - (u + (k : ZMod 144)), ?_, ?_⟩
    · dsimp only [M']
      have : (47 : ZMod 144) - (47 - (u + k)) = u + k := by ring
      rw [this]; exact hu2
    · dsimp only [M']
      have : (47 : ZMod 144) - (47 - (u + k) + k) = u := by ring
      rw [this]; exact hu1
  have ⟨h19', h419'⟩ := sum_M_ge_419 M' hM'_le hM'_cov
  -- Case split on the side-46 endpoints {u46, u46 + 46}
  obtain ⟨u, hu1, hu2⟩ := hM_cov 46 (by decide)
  by_cases h0 : u = 0
  · subst h0
    have h46 : 46 ≤ M 46 := by simpa using hu2
    exact h1 M hM0 hM47 hM_le h46 h19 h419 hM_cov
  · by_cases h_one : u = 1
    · subst h_one
      have h46' : 46 ≤ M' 46 := by
        dsimp only [M']
        have : (47 : ZMod 144) - 46 = 1 := by decide
        rw [this]; exact hu1
      rw [← hsum_ref]
      exact h1 M' hM'0 hM'47 hM'_le h46' h19' h419' hM'_cov
    · by_cases h_47 : u = 47
      · subst h_47
        have h93 : 46 ≤ M 93 := by
          have : (47 : ZMod 144) + (46 : ℕ) = 93 := by decide
          rwa [this] at hu2
        exact h2 M hM0 hM47 hM_le h93 h19 h419 hM_cov
      · by_cases h_98 : u = 98
        · subst h_98
          have h93' : 46 ≤ M' 93 := by
            dsimp only [M']
            have : (47 : ZMod 144) - 93 = 98 := by decide
            rw [this]; exact hu1
          rw [← hsum_ref]
          exact h2 M' hM'0 hM'47 hM'_le h93' h19' h419' hM'_cov
        · -- Disjoint top pair: {0, 47, u, u + 46} are 4 distinct residues with height ≥ 46
          have h4 : 4 ≤ (univ.filter fun z : ZMod 144 => 46 ≤ M z).card := by
            let T : Finset (ZMod 144) := {0, 47, u, u + 46}
            have hTsub : T ⊆ univ.filter fun z : ZMod 144 => 46 ≤ M z := by
              intro z hz
              simp only [T, mem_insert, mem_singleton] at hz
              simp only [mem_filter, mem_univ, true_and]
              rcases hz with rfl | rfl | rfl | rfl
              · omega
              · omega
              · exact hu1
              · simpa using hu2
            have hne1 : (0 : ZMod 144) ≠ 47 := by decide
            have hne2 : (0 : ZMod 144) ≠ u := Ne.symm h0
            have hne3 : (0 : ZMod 144) ≠ u + 46 := by
              intro h; apply h_98
              have h46 : (46 : ZMod 144) + 98 = 0 := by decide
              linear_combination h.symm - h46
            have hne4 : (47 : ZMod 144) ≠ u := Ne.symm h_47
            have hne5 : (47 : ZMod 144) ≠ u + 46 := by
              intro h; apply h_one
              have h146 : (1 : ZMod 144) + 46 = 47 := by decide
              linear_combination h.symm - h146
            have hne6 : u ≠ u + 46 := by
              intro h
              have h046 : (46 : ZMod 144) = 0 := by
                have := congrArg (fun z => z - u) h.symm
                simpa using this
              exact (by decide : (46 : ZMod 144) ≠ 0) h046
            have hTcard : T.card = 4 := by
              dsimp only [T]
              rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]),
                card_insert_of_notMem (by simp [hne4, hne5]),
                card_insert_of_notMem (fun h => hne6 (mem_singleton.mp h)),
                card_singleton]
            rw [← hTcard]
            exact card_le_card hTsub
          exact h3 M hM0 hM47 hM_le h4 h19 h419 hM_cov

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1
