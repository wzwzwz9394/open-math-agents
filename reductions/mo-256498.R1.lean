import OMAStatements.S_mo_256498

-- Reduction mo-256498.R1 of quantum symmetric plane partitions and alternating sign matrices
-- Credit: @csjune
-- Splits OMA.S_mo_256498.main into:
--   H1: the q-TSPP orbit-generating product identity (Koutschan-Kauers-Zeilberger),
--   H2: the TSSCPP enumeration formula (Andrews),
--   H3: the alternating sign matrix enumeration formula (Zeilberger / Kuperberg).
-- Derives Stembridge's q = -1 evaluation (both odd and even cube sides) and the
-- SelfComplementary (2 * n) ≃ AlternatingSignMatrix n equivalence from H1, H2, H3.

namespace OMA.R_mo_256498_R1

open OMA.S_mo_256498 Polynomial

def H1 : Prop := ∀ m : ℕ,
  orbitEnumerator m * (∏ p : Orbit m, (1 - X ^ orbitIndex p)) =
    ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1))

def H2 : Prop := ∀ n : ℕ,
  Nat.card (SelfComplementary (2 * n)) * (∏ k ∈ Finset.range n, (n + k).factorial) =
    ∏ k ∈ Finset.range n, (3 * k + 1).factorial

def H3 : Prop := ∀ n : ℕ,
  Nat.card (AlternatingSignMatrix n) * (∏ k ∈ Finset.range n, (n + k).factorial) =
    ∏ k ∈ Finset.range n, (3 * k + 1).factorial

lemma orbitIndex_pos {m : ℕ} (p : Orbit m) : 0 < orbitIndex p := by
  unfold orbitIndex
  omega

private lemma reflectedOrbit_invol {m : ℕ} (p : Orbit m) :
    reflectedOrbit (reflectedOrbit p) = p := by
  apply Subtype.ext
  simp [reflectedOrbit]

private lemma orbitIndex_reflected_add {m : ℕ} (p : Orbit m) :
    orbitIndex (reflectedOrbit p) + orbitIndex p = 3 * m - 1 := by
  unfold orbitIndex reflectedOrbit
  have h1 := p.1.1.isLt
  have h2 := p.1.2.1.isLt
  have h3 := p.1.2.2.isLt
  simp only [Fin.val_rev]
  omega

private lemma card_selfComplementary_odd (n : ℕ) :
    Nat.card (SelfComplementary (2 * n + 1)) = 0 := by
  have hempty : IsEmpty (SelfComplementary (2 * n + 1)) := by
    refine ⟨fun P => ?_⟩
    let mid : Orbit (2 * n + 1) :=
      ⟨(⟨n, by omega⟩, ⟨n, by omega⟩, ⟨n, by omega⟩), le_rfl, le_rfl⟩
    have hfix : reflectedOrbit mid = mid := by
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext; simp [mid, reflectedOrbit]; omega
      · apply Prod.ext
        · apply Fin.ext; simp [mid, reflectedOrbit]; omega
        · apply Fin.ext; simp [mid, reflectedOrbit]; omega
    have hiff := P.2 mid
    rw [hfix] at hiff
    exact iff_not_self hiff
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma entry_mem_finset {n : ℕ} (M : AlternatingSignMatrix n) (i j : Fin n) :
    M.1 i j ∈ ({-1, 0, 1} : Finset ℤ) := by
  have hrow := (M.2.1 i).2
  by_cases hj : j.val = 0
  · have hfilt : Finset.univ.filter (fun r : Fin n => r ≤ j) = {j} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    have hmem := hrow j
    rw [hfilt, Finset.sum_singleton] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun r : Fin n => r ≤ j) =
        insert j (Finset.univ.filter (fun r : Fin n => r ≤ j')) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, j']
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun r : Fin n => r ≤ j') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']
      omega
    have h1 := hrow j
    have h2 := hrow j'
    rw [hfilt, Finset.sum_insert hnotmem] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma finite_asm (n : ℕ) : Finite (AlternatingSignMatrix n) := by
  let f : AlternatingSignMatrix n → Fin n → Fin n → ({-1, 0, 1} : Finset ℤ) :=
    fun M i j => ⟨M.1 i j, entry_mem_finset M i j⟩
  refine Finite.of_injective f ?_
  intro M N h
  apply Subtype.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

private lemma prod_denom_pos (n : ℕ) : 0 < ∏ k ∈ Finset.range n, (n + k).factorial :=
  Finset.prod_pos fun k _ => Nat.factorial_pos (n + k)

private lemma equiv_sc_asm (h2 : H2) (h3 : H3) (n : ℕ) :
    Nonempty (SelfComplementary (2 * n) ≃ AlternatingSignMatrix n) := by
  have hcard : Nat.card (SelfComplementary (2 * n)) = Nat.card (AlternatingSignMatrix n) := by
    apply Nat.eq_of_mul_eq_mul_right (prod_denom_pos n)
    rw [h2 n, h3 n]
  have : Finite (SelfComplementary (2 * n)) := inferInstance
  have : Finite (AlternatingSignMatrix n) := finite_asm n
  open scoped Classical in
  let _ : Fintype (SelfComplementary (2 * n)) := Fintype.ofFinite _
  let _ : Fintype (AlternatingSignMatrix n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact ⟨Fintype.equivOfCardEq hcard⟩

private lemma one_sub_X_pow_even {k : ℕ} (hk : Even k) :
    (1 : ℤ[X]) - X ^ k = (1 + X) * ∑ j ∈ Finset.range k, (-X : ℤ[X]) ^ j := by
  have h1 : (∑ j ∈ Finset.range k, (-X : ℤ[X]) ^ j) * (-X - 1) = (-X : ℤ[X]) ^ k - 1 :=
    geom_sum_mul (-X) k
  have h2 : (-X : ℤ[X]) ^ k = X ^ k := hk.neg_pow X
  rw [h2] at h1
  linear_combination h1

private lemma eval_neg_one_geom_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, (-X : ℤ[X]) ^ j).eval (-1) = (k : ℤ) := by
  simp [eval_finsetSum]

private lemma eval_neg_one_one_sub_X_pow_odd {k : ℕ} (hk : Odd k) :
    ((1 : ℤ[X]) - X ^ k).eval (-1) = 2 := by
  simp [hk.neg_one_pow]

private lemma one_add_X_pow_ne_zero (k : ℕ) : ((1 : ℤ[X]) + X) ^ k ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℤ)) h
  simp at h0

private lemma card_ev_eq_od_even (n : ℕ) :
    ((Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p))).card =
      ((Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p))).card := by
  refine Finset.card_bij (fun p _ => reflectedOrbit p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hsum := orbitIndex_reflected_add p
    have hm : 1 ≤ 2 * n := by have := p.1.1.isLt; omega
    rcases hp with ⟨r, hr⟩
    refine ⟨3 * n - 1 - r, ?_⟩
    omega
  · intro p _ q _ h
    have := congrArg reflectedOrbit h
    simpa [reflectedOrbit_invol] using this
  · intro q hq
    refine ⟨reflectedOrbit q, ?_, reflectedOrbit_invol q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hsum := orbitIndex_reflected_add q
    have hm : 1 ≤ 2 * n := by have := q.1.1.isLt; omega
    rcases hq with ⟨r, hr⟩
    refine ⟨3 * n - 1 - r, ?_⟩
    omega

private lemma card_ev_lt_od_odd (n : ℕ) :
    ((Finset.univ : Finset (Orbit (2 * n + 1))).filter (fun p => Even (orbitIndex p))).card <
      ((Finset.univ : Finset (Orbit (2 * n + 1))).filter (fun p => Odd (orbitIndex p))).card := by
  let ev := (Finset.univ : Finset (Orbit (2 * n + 1))).filter (fun p => Even (orbitIndex p))
  let od := (Finset.univ : Finset (Orbit (2 * n + 1))).filter (fun p => Odd (orbitIndex p))
  let f : Orbit (2 * n + 1) → Orbit (2 * n + 1) := fun p =>
    if hlt : p.1.2.2.val < 2 * n then
      ⟨(⟨2 * n - 1 - p.1.2.2.val, by omega⟩,
        ⟨2 * n - 1 - p.1.2.1.val, by omega⟩,
        ⟨2 * n - 1 - p.1.1.val, by omega⟩),
       by have := p.2.1; have := p.2.2; simp only [Fin.le_def]; omega,
       by have := p.2.1; have := p.2.2; simp only [Fin.le_def]; omega⟩
    else if hgt : p.1.1.val < p.1.2.1.val then
      ⟨(p.1.1, ⟨p.1.2.1.val - 1, by omega⟩, p.1.2.2),
       by simp only [Fin.le_def]; omega,
       by have := p.2.2; simp only [Fin.le_def]; omega⟩
    else p
  have hf_mem : ∀ p ∈ ev, f p ∈ od := by
    intro p hp
    simp only [ev, od, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨r, hr⟩
    by_cases hlt : p.1.2.2.val < 2 * n
    · simp only [f, dif_pos hlt]
      have h1 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have h2 : p.1.2.1.val ≤ p.1.2.2.val := p.2.2
      unfold orbitIndex at hr ⊢
      refine ⟨3 * n - 1 - r, ?_⟩
      dsimp only
      omega
    · have hc : p.1.2.2.val = 2 * n := by have := p.1.2.2.isLt; omega
      have h1 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      unfold orbitIndex at hr
      have hgt : p.1.1.val < p.1.2.1.val := by omega
      simp only [f, dif_neg hlt, dif_pos hgt]
      unfold orbitIndex
      refine ⟨r - 1, ?_⟩
      dsimp only
      omega
  have hf_inj : Set.InjOn f ev := by
    intro p hp q hq heq
    simp only [ev, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_cases hp1 : p.1.2.2.val < 2 * n <;> by_cases hq1 : q.1.2.2.val < 2 * n
    · simp only [f, dif_pos hp1, dif_pos hq1] at heq
      have h1 := congrArg (fun x : Orbit (2 * n + 1) => x.1.1.val) heq
      have h2 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.1.val) heq
      have h3 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.2.val) heq
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have hp23 : p.1.2.1.val ≤ p.1.2.2.val := p.2.2
      have hq12 : q.1.1.val ≤ q.1.2.1.val := q.2.1
      have hq23 : q.1.2.1.val ≤ q.1.2.2.val := q.2.2
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext; dsimp at h3; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp at h2; omega
        · apply Fin.ext; dsimp at h1; omega
    · have hqc : q.1.2.2.val = 2 * n := by have := q.1.2.2.isLt; omega
      have hq12 : q.1.1.val ≤ q.1.2.1.val := q.2.1
      rcases hq with ⟨r, hr⟩; unfold orbitIndex at hr
      have hqgt : q.1.1.val < q.1.2.1.val := by omega
      simp only [f, dif_pos hp1, dif_neg hq1, dif_pos hqgt] at heq
      have h3 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.2.val) heq
      dsimp at h3; omega
    · have hpc : p.1.2.2.val = 2 * n := by have := p.1.2.2.isLt; omega
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      rcases hp with ⟨r, hr⟩; unfold orbitIndex at hr
      have hpgt : p.1.1.val < p.1.2.1.val := by omega
      simp only [f, dif_neg hp1, dif_pos hpgt, dif_pos hq1] at heq
      have h3 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.2.val) heq
      dsimp at h3; omega
    · have hpc : p.1.2.2.val = 2 * n := by have := p.1.2.2.isLt; omega
      have hqc : q.1.2.2.val = 2 * n := by have := q.1.2.2.isLt; omega
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have hq12 : q.1.1.val ≤ q.1.2.1.val := q.2.1
      rcases hp with ⟨rp, hrp⟩; unfold orbitIndex at hrp
      rcases hq with ⟨rq, hrq⟩; unfold orbitIndex at hrq
      have hpgt : p.1.1.val < p.1.2.1.val := by omega
      have hqgt : q.1.1.val < q.1.2.1.val := by omega
      simp only [f, dif_neg hp1, dif_pos hpgt, dif_neg hq1, dif_pos hqgt] at heq
      have h1 := congrArg (fun x : Orbit (2 * n + 1) => x.1.1.val) heq
      have h2 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.1.val) heq
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext; dsimp at h1; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp at h2; omega
        · apply Fin.ext; omega
  let top : Orbit (2 * n + 1) :=
    ⟨(⟨2 * n, by omega⟩, ⟨2 * n, by omega⟩, ⟨2 * n, by omega⟩), le_rfl, le_rfl⟩
  have htop_mem : top ∈ od := by
    simp only [od, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3 * n, ?_⟩
    unfold orbitIndex
    dsimp [top]
    omega
  have htop_not : top ∉ ev.image f := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hfp⟩
    simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hlt : p.1.2.2.val < 2 * n
    · simp only [f, dif_pos hlt] at hfp
      have h3 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.2.val) hfp
      dsimp [top] at h3; omega
    · have hpc : p.1.2.2.val = 2 * n := by have := p.1.2.2.isLt; omega
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have hp23 : p.1.2.1.val ≤ p.1.2.2.val := p.2.2
      rcases hp with ⟨rp, hrp⟩; unfold orbitIndex at hrp
      have hpgt : p.1.1.val < p.1.2.1.val := by omega
      simp only [f, dif_neg hlt, dif_pos hpgt] at hfp
      have h2 := congrArg (fun x : Orbit (2 * n + 1) => x.1.2.1.val) hfp
      dsimp [top] at h2; omega
  have hsub : ev.image f ⊂ od := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact hf_mem p hp
    · intro heq
      rw [← heq] at htop_mem
      exact htop_not htop_mem
  have hcard_eq : (ev.image f).card = ev.card := Finset.card_image_of_injOn hf_inj
  rw [← hcard_eq]
  exact Finset.card_lt_card hsub

private lemma prod_orbit_split_parity (m : ℕ) :
    (∏ p : Orbit m, ((1 : ℤ[X]) - X ^ orbitIndex p)) =
      ((1 : ℤ[X]) + X) ^ ((Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p))).card *
      (∏ p ∈ (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p)),
        ((1 : ℤ[X]) - X ^ orbitIndex p)) *
      (∏ p ∈ (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p)),
        ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j) := by
  let ev := (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p))
  let od := (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p))
  have hcompl : (Finset.univ : Finset (Orbit m)).filter (fun p => ¬ Even (orbitIndex p)) = od := by
    ext p
    simp [od, Nat.not_even_iff_odd]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Orbit m))
    (fun p => Even (orbitIndex p)) (fun p => (1 : ℤ[X]) - X ^ orbitIndex p)).symm
  rw [hcompl] at hsplit
  rw [hsplit]
  have hev : ∏ p ∈ ev, ((1 : ℤ[X]) - X ^ orbitIndex p) =
      ((1 : ℤ[X]) + X) ^ ev.card *
      ∏ p ∈ ev, ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j := by
    calc ∏ p ∈ ev, ((1 : ℤ[X]) - X ^ orbitIndex p)
        = ∏ p ∈ ev, (((1 : ℤ[X]) + X) * ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j) := by
          apply Finset.prod_congr rfl
          intro p hp
          exact one_sub_X_pow_even (Finset.mem_filter.mp hp).2
      _ = (∏ _p ∈ ev, ((1 : ℤ[X]) + X)) *
          ∏ p ∈ ev, ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j :=
          Finset.prod_mul_distrib
      _ = ((1 : ℤ[X]) + X) ^ ev.card *
          ∏ p ∈ ev, ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j := by
          rw [Finset.prod_const]
  change (∏ p ∈ ev, ((1 : ℤ[X]) - X ^ orbitIndex p)) *
      (∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p)) = _
  rw [hev]
  ring

private lemma prod_orbit_succ_split_parity (m : ℕ) :
    (∏ p : Orbit m, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) =
      ((1 : ℤ[X]) + X) ^ ((Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p))).card *
      (∏ p ∈ (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p)),
        ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) *
      (∏ p ∈ (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p)),
        ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j) := by
  let ev := (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p))
  let od := (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p))
  have hcompl : (Finset.univ : Finset (Orbit m)).filter (fun p => ¬ Odd (orbitIndex p)) = ev := by
    ext p
    simp [ev, Nat.not_odd_iff_even]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Orbit m))
    (fun p => Odd (orbitIndex p)) (fun p => (1 : ℤ[X]) - X ^ (orbitIndex p + 1))).symm
  rw [hcompl] at hsplit
  rw [hsplit]
  have hod : ∏ p ∈ od, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1)) =
      ((1 : ℤ[X]) + X) ^ od.card *
      ∏ p ∈ od, ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j := by
    calc ∏ p ∈ od, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))
        = ∏ p ∈ od, (((1 : ℤ[X]) + X) * ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j) := by
          apply Finset.prod_congr rfl
          intro p hp
          exact one_sub_X_pow_even (Odd.add_one (Finset.mem_filter.mp hp).2)
      _ = (∏ _p ∈ od, ((1 : ℤ[X]) + X)) *
          ∏ p ∈ od, ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j :=
          Finset.prod_mul_distrib
      _ = ((1 : ℤ[X]) + X) ^ od.card *
          ∏ p ∈ od, ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j := by
          rw [Finset.prod_const]
  change (∏ p ∈ od, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) *
      (∏ p ∈ ev, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) = _
  rw [hod]
  ring

private lemma eval_neg_one_odd (h1 : H1) (n : ℕ) :
    (orbitEnumerator (2 * n + 1)).eval (-1) = 0 := by
  let m := 2 * n + 1
  let ev := (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p))
  let od := (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p))
  have hlt : ev.card < od.card := card_ev_lt_od_odd n
  have heq := h1 m
  rw [prod_orbit_split_parity m, prod_orbit_succ_split_parity m] at heq
  have hpow : ((1 : ℤ[X]) + X) ^ od.card =
      ((1 : ℤ[X]) + X) ^ ev.card * ((1 : ℤ[X]) + X) ^ (od.card - ev.card) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
  have hmul : ((1 : ℤ[X]) + X) ^ ev.card *
      (orbitEnumerator m *
        (∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p)) *
        (∏ p ∈ ev, ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j)) =
      ((1 : ℤ[X]) + X) ^ ev.card *
      (((1 : ℤ[X]) + X) ^ (od.card - ev.card) *
        (∏ p ∈ ev, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) *
        (∏ p ∈ od, ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j)) := by
    rw [hpow] at heq
    linear_combination heq
  have hcancel := mul_left_cancel₀ (one_add_X_pow_ne_zero ev.card) hmul
  have heval := congrArg (Polynomial.eval (-1 : ℤ)) hcancel
  have hdiff : od.card - ev.card ≠ 0 := by omega
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_prod] at heval
  have hrhs0 : ((1 : ℤ) + -1) ^ (od.card - ev.card) = 0 := by
    rw [show (1 : ℤ) + -1 = 0 by norm_num, zero_pow hdiff]
  rw [hrhs0, zero_mul, zero_mul] at heval
  have hp1 : (∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p).eval (-1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    rw [eval_neg_one_one_sub_X_pow_odd (Finset.mem_filter.mp hp).2]
    norm_num
  have hp2 : (∏ p ∈ ev, (∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j).eval (-1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    rw [eval_neg_one_geom_sum]
    have := orbitIndex_pos p
    omega
  rcases mul_eq_zero.mp heval with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hp1
  · exact absurd h hp2

private lemma eval_neg_one_even_mul (h1 : H1) (n : ℕ) :
    (orbitEnumerator (2 * n)).eval (-1) *
      ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
        orbitIndex p : ℕ) : ℤ) =
    ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
      (orbitIndex p + 1) : ℕ) : ℤ) := by
  let m := 2 * n
  let ev := (Finset.univ : Finset (Orbit m)).filter (fun p => Even (orbitIndex p))
  let od := (Finset.univ : Finset (Orbit m)).filter (fun p => Odd (orbitIndex p))
  have hcard : ev.card = od.card := card_ev_eq_od_even n
  have heq := h1 m
  rw [prod_orbit_split_parity m, prod_orbit_succ_split_parity m] at heq
  have hmul : ((1 : ℤ[X]) + X) ^ ev.card *
      (orbitEnumerator m *
        (∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p)) *
        (∏ p ∈ ev, ∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j)) =
      ((1 : ℤ[X]) + X) ^ ev.card *
      ((∏ p ∈ ev, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1))) *
        (∏ p ∈ od, ∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j)) := by
    rw [← hcard] at heq
    linear_combination heq
  have hcancel := mul_left_cancel₀ (one_add_X_pow_ne_zero ev.card) hmul
  have heval := congrArg (Polynomial.eval (-1 : ℤ)) hcancel
  simp only [eval_mul, eval_prod] at heval
  have hL1 : ∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p).eval (-1) = (2 : ℤ) ^ od.card := by
    calc ∏ p ∈ od, ((1 : ℤ[X]) - X ^ orbitIndex p).eval (-1)
        = ∏ _p ∈ od, (2 : ℤ) := Finset.prod_congr rfl fun p hp =>
          eval_neg_one_one_sub_X_pow_odd (Finset.mem_filter.mp hp).2
      _ = (2 : ℤ) ^ od.card := Finset.prod_const _
  have hR1 : ∏ p ∈ ev, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1)).eval (-1) = (2 : ℤ) ^ ev.card := by
    calc ∏ p ∈ ev, ((1 : ℤ[X]) - X ^ (orbitIndex p + 1)).eval (-1)
        = ∏ _p ∈ ev, (2 : ℤ) := Finset.prod_congr rfl fun p hp =>
          eval_neg_one_one_sub_X_pow_odd (Even.add_one (Finset.mem_filter.mp hp).2)
      _ = (2 : ℤ) ^ ev.card := Finset.prod_const _
  have hL2 : ∏ p ∈ ev, (∑ j ∈ Finset.range (orbitIndex p), (-X : ℤ[X]) ^ j).eval (-1) =
      ((∏ p ∈ ev, orbitIndex p : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => eval_neg_one_geom_sum (orbitIndex p)
  have hR2 : ∏ p ∈ od, (∑ j ∈ Finset.range (orbitIndex p + 1), (-X : ℤ[X]) ^ j).eval (-1) =
      ((∏ p ∈ od, (orbitIndex p + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => eval_neg_one_geom_sum (orbitIndex p + 1)
  rw [hL1, hR1, hL2, hR2, ← hcard] at heval
  have h2ne : ((2 : ℤ) ^ ev.card) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2ne
  linear_combination heval

private lemma factorial_mul_prod_range (a m : ℕ) :
    a.factorial * ∏ j ∈ Finset.range m, (a + 1 + j) = (a + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc,
      show a + 1 + m = a + m + 1 by omega, mul_comm, ← Nat.factorial_succ]

private lemma prod_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), f i =
      (∏ j ∈ Finset.range m, f (2 * j)) * (∏ j ∈ Finset.range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

private lemma telescope_even (A L : ℕ) :
    (2 * A) * (∏ t ∈ Finset.range (L + 1), (2 * (A + t + 1))) =
      (2 * (A + L)) * (2 * (A + L + 1)) * (∏ t ∈ Finset.range L, (2 * (A + t))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ (fun t => 2 * (A + t + 1)) (L + 1),
      Finset.prod_range_succ (fun t => 2 * (A + t)) L]
    calc (2 * A) * ((∏ t ∈ Finset.range (L + 1), (2 * (A + t + 1))) * (2 * (A + (L + 1) + 1)))
        = ((2 * A) * (∏ t ∈ Finset.range (L + 1), (2 * (A + t + 1)))) * (2 * (A + (L + 1) + 1)) := by ring
      _ = ((2 * (A + L)) * (2 * (A + L + 1)) * (∏ t ∈ Finset.range L, (2 * (A + t)))) *
            (2 * (A + (L + 1) + 1)) := by rw [ih]
      _ = (2 * (A + (L + 1))) * (2 * (A + (L + 1) + 1)) *
            ((∏ t ∈ Finset.range L, (2 * (A + t))) * (2 * (A + L))) := by ring

private lemma telescope_odd (B L : ℕ) :
    (2 * B) * (∏ t ∈ Finset.range L, (2 * (B + t + 1))) =
      (2 * (B + L)) * (∏ t ∈ Finset.range L, (2 * (B + t))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ (fun t => 2 * (B + t + 1)) L,
      Finset.prod_range_succ (fun t => 2 * (B + t)) L]
    calc (2 * B) * ((∏ t ∈ Finset.range L, (2 * (B + t + 1))) * (2 * (B + L + 1)))
        = ((2 * B) * (∏ t ∈ Finset.range L, (2 * (B + t + 1)))) * (2 * (B + L + 1)) := by ring
      _ = ((2 * (B + L)) * (∏ t ∈ Finset.range L, (2 * (B + t)))) * (2 * (B + L + 1)) := by rw [ih]
      _ = (2 * (B + (L + 1))) * ((∏ t ∈ Finset.range L, (2 * (B + t))) * (2 * (B + L))) := by ring

private lemma prod_orbit_step_split (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ) :
    (∏ p ∈ (Finset.univ : Finset (Orbit (2 * (n + 1)))).filter (fun p => P (orbitIndex p)),
        g (orbitIndex p)) =
      (∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => P (orbitIndex p)),
        g (orbitIndex p)) *
      (∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => P (a + b + 2 * n + 1)),
          g (a + b + 2 * n + 1)) *
      (∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => P (a + b + 2 * n + 2)),
          g (a + b + 2 * n + 2)) := by
  let S := (Finset.univ : Finset (Orbit (2 * (n + 1)))).filter (fun p => P (orbitIndex p))
  have h1 := (Finset.prod_filter_mul_prod_filter_not S (fun p => p.1.2.2.val < 2 * n)
    (fun p => g (orbitIndex p))).symm
  have h2 := (Finset.prod_filter_mul_prod_filter_not
    (S.filter (fun p => ¬ p.1.2.2.val < 2 * n)) (fun p => p.1.2.2.val = 2 * n)
    (fun p => g (orbitIndex p))).symm
  have hA : ∏ p ∈ S.filter (fun p => p.1.2.2.val < 2 * n), g (orbitIndex p) =
      ∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => P (orbitIndex p)),
        g (orbitIndex p) := by
    refine Finset.prod_bij (fun p hp =>
        ⟨(⟨p.1.1.val, by have := p.2.1; have := p.2.2; have := (Finset.mem_filter.mp hp).2; omega⟩,
          ⟨p.1.2.1.val, by have := p.2.2; have := (Finset.mem_filter.mp hp).2; omega⟩,
          ⟨p.1.2.2.val, (Finset.mem_filter.mp hp).2⟩),
         p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.1
    · intro p _ q _ h
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (congrArg (fun x : Orbit (2 * n) => x.1.1.val) h)
      · apply Prod.ext
        · exact Fin.ext (congrArg (fun x : Orbit (2 * n) => x.1.2.1.val) h)
        · exact Fin.ext (congrArg (fun x : Orbit (2 * n) => x.1.2.2.val) h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨(⟨q.1.1.val, by have := q.1.1.isLt; omega⟩,
                ⟨q.1.2.1.val, by have := q.1.2.1.isLt; omega⟩,
                ⟨q.1.2.2.val, by have := q.1.2.2.isLt; omega⟩),
               q.2.1, q.2.2⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq, q.1.2.2.isLt⟩
      · apply Subtype.ext; rfl
    · intro p _; rfl
  have hB : ∏ p ∈ (S.filter (fun p => ¬ p.1.2.2.val < 2 * n)).filter (fun p => p.1.2.2.val = 2 * n),
        g (orbitIndex p) =
      ∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => P (a + b + 2 * n + 1)),
          g (a + b + 2 * n + 1) := by
    have hsig : ∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => P (a + b + 2 * n + 1)),
          g (a + b + 2 * n + 1) =
        ∏ ab ∈ (Finset.range (2 * n + 1)).sigma
          (fun a => (Finset.Icc a (2 * n)).filter (fun b => P (a + b + 2 * n + 1))),
          g (ab.1 + ab.2 + 2 * n + 1) :=
      (Finset.prod_sigma _ _ (fun ab : Σ _ : ℕ, ℕ => g (ab.1 + ab.2 + 2 * n + 1))).symm
    rw [hsig]
    refine Finset.prod_bij (fun p _ => (⟨p.1.1.val, p.1.2.1.val⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have hp23 : p.1.2.1.val ≤ p.1.2.2.val := p.2.2
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨hp12, by omega⟩, ?_⟩
      have hidx : orbitIndex p = p.1.1.val + p.1.2.1.val + 2 * n + 1 := by
        unfold orbitIndex; omega
      rw [← hidx]
      exact hp.1.1
    · intro p hp q hq h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 : p.1.1.val = q.1.1.val := congrArg Sigma.fst h
      have h2 : p.1.2.1.val = q.1.2.1.val := by
        have := congrArg Sigma.snd h
        simpa using this
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext h1
      · apply Prod.ext
        · exact Fin.ext h2
        · exact Fin.ext (by omega)
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hab
      refine ⟨⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨2 * n, by omega⟩),
               by simp only [Fin.le_def]; exact hab.2.1.1,
               by simp only [Fin.le_def]; exact hab.2.1.2⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hab.2.2, by omega⟩, trivial⟩
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      unfold orbitIndex
      rw [hp.2]
  have hC : ∏ p ∈ (S.filter (fun p => ¬ p.1.2.2.val < 2 * n)).filter (fun p => ¬ p.1.2.2.val = 2 * n),
        g (orbitIndex p) =
      ∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => P (a + b + 2 * n + 2)),
          g (a + b + 2 * n + 2) := by
    have hsig : ∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => P (a + b + 2 * n + 2)),
          g (a + b + 2 * n + 2) =
        ∏ ab ∈ (Finset.range (2 * n + 2)).sigma
          (fun a => (Finset.Icc a (2 * n + 1)).filter (fun b => P (a + b + 2 * n + 2))),
          g (ab.1 + ab.2 + 2 * n + 2) :=
      (Finset.prod_sigma _ _ (fun ab : Σ _ : ℕ, ℕ => g (ab.1 + ab.2 + 2 * n + 2))).symm
    rw [hsig]
    refine Finset.prod_bij (fun p _ => (⟨p.1.1.val, p.1.2.1.val⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hc : p.1.2.2.val = 2 * n + 1 := by have := p.1.2.2.isLt; omega
      have hp12 : p.1.1.val ≤ p.1.2.1.val := p.2.1
      have hp23 : p.1.2.1.val ≤ p.1.2.2.val := p.2.2
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨hp12, by omega⟩, ?_⟩
      have hidx : orbitIndex p = p.1.1.val + p.1.2.1.val + 2 * n + 2 := by
        unfold orbitIndex; omega
      rw [← hidx]
      exact hp.1.1
    · intro p hp q hq h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hpc : p.1.2.2.val = 2 * n + 1 := by have := p.1.2.2.isLt; omega
      have hqc : q.1.2.2.val = 2 * n + 1 := by have := q.1.2.2.isLt; omega
      have h1 : p.1.1.val = q.1.1.val := congrArg Sigma.fst h
      have h2 : p.1.2.1.val = q.1.2.1.val := by
        have := congrArg Sigma.snd h
        simpa using this
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext h1
      · apply Prod.ext
        · exact Fin.ext h2
        · exact Fin.ext (by omega)
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hab
      refine ⟨⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨2 * n + 1, by omega⟩),
               by simp only [Fin.le_def]; exact hab.2.1.1,
               by simp only [Fin.le_def]; exact hab.2.1.2⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hab.2.2, by omega⟩, by omega⟩
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hc : p.1.2.2.val = 2 * n + 1 := by have := p.1.2.2.isLt; omega
      unfold orbitIndex
      rw [hc]
      congr 1
  change ∏ p ∈ S, g (orbitIndex p) = _
  rw [h1, h2, hA, hB, hC, mul_assoc]

private lemma layer_d1_eq (n : ℕ) :
    (∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Even (a + b + 2 * n + 2)),
          (a + b + 2 * n + 2)) =
      (∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1 + 1)) *
      (∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 2))) := by
  have hinner : ∀ a ∈ Finset.range (2 * n + 2),
      (∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Even (a + b + 2 * n + 2)),
          (a + b + 2 * n + 2)) =
        (∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1 + 1)) *
        (if Odd a then a + 4 * n + 3 else 1) := by
    intro a ha
    have ha' : a ≤ 2 * n + 1 := by simp only [Finset.mem_range] at ha; omega
    have hsplit := (Finset.prod_filter_mul_prod_filter_not
      ((Finset.Icc a (2 * n + 1)).filter (fun b => Even (a + b + 2 * n + 2)))
      (fun b => b ≤ 2 * n) (fun b => a + b + 2 * n + 2)).symm
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr ?_ (fun b _ => by omega)
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hab, _⟩, hev⟩, hb2⟩
        refine ⟨⟨hab, hb2⟩, ?_⟩
        rcases hev with ⟨r, hr⟩
        refine ⟨r - 1, ?_⟩
        omega
      · rintro ⟨⟨hab, hb2⟩, hodd⟩
        refine ⟨⟨⟨hab, by omega⟩, ?_⟩, hb2⟩
        rcases hodd with ⟨r, hr⟩
        refine ⟨r + 1, ?_⟩
        omega
    · by_cases hodd : Odd a
      · rw [if_pos hodd]
        have hsing : ((Finset.Icc a (2 * n + 1)).filter (fun b => Even (a + b + 2 * n + 2))).filter
            (fun b => ¬ b ≤ 2 * n) = {2 * n + 1} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨_, hb1⟩, _⟩, hb2⟩; omega
          · rintro rfl
            refine ⟨⟨⟨ha', le_rfl⟩, ?_⟩, by omega⟩
            rcases hodd with ⟨r, hr⟩
            refine ⟨r + 2 * n + 2, ?_⟩
            omega
        rw [hsing, Finset.prod_singleton]
        omega
      · rw [if_neg hodd]
        have hemp : ((Finset.Icc a (2 * n + 1)).filter (fun b => Even (a + b + 2 * n + 2))).filter
            (fun b => ¬ b ≤ 2 * n) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨_, hb1⟩, hev⟩, hb2⟩
          have hb : b = 2 * n + 1 := by omega
          subst hb
          rcases hev with ⟨r, hr⟩
          apply hodd
          refine ⟨r - 2 * n - 2, ?_⟩
          omega
        rw [hemp, Finset.prod_empty]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_range_succ]
    have hemp : (Finset.Icc (2 * n + 1) (2 * n)).filter (fun b => Odd (2 * n + 1 + b + 2 * n + 1)) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.prod_empty, mul_one]
  · rw [show 2 * n + 2 = 2 * (n + 1) by omega, prod_range_two_mul]
    have heven1 : ∏ j ∈ Finset.range (n + 1), (if Odd (2 * j) then 2 * j + 4 * n + 3 else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg (by intro ⟨r, hr⟩; omega)]
    rw [heven1, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    rw [if_pos ⟨j, rfl⟩]
    omega

private lemma inner_even_n1 (n j : ℕ) (hj : j ≤ n) :
    (∏ b ∈ (Finset.Icc (2 * j) (2 * n + 1)).filter (fun b => Odd (2 * j + b + 2 * n + 2)),
        (2 * j + b + 2 * n + 2 + 1)) =
      ∏ t ∈ Finset.range (n - j + 1), (2 * ((2 * j + n + 1) + t + 1)) := by
  refine Finset.prod_bij (fun b _ => (b - 2 * j - 1) / 2) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hb ⊢
    rcases hb.2 with ⟨r, hr⟩
    omega
  · intro b1 hb1 b2 hb2 h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb1 hb2
    rcases hb1.2 with ⟨r1, hr1⟩
    rcases hb2.2 with ⟨r2, hr2⟩
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨2 * (j + t) + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨2 * j + t + n + 1, by omega⟩⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2 with ⟨r, hr⟩
    omega

private lemma inner_even_d0 (n j : ℕ) (hj : j ≤ n) :
    (∏ b ∈ (Finset.Icc (2 * j) (2 * n)).filter (fun b => Even (2 * j + b + 2 * n + 1)),
        (2 * j + b + 2 * n + 1)) =
      ∏ t ∈ Finset.range (n - j), (2 * ((2 * j + n + 1) + t)) := by
  refine Finset.prod_bij (fun b _ => (b - 2 * j - 1) / 2) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hb ⊢
    rcases hb.2 with ⟨r, hr⟩
    omega
  · intro b1 hb1 b2 hb2 h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb1 hb2
    rcases hb1.2 with ⟨r1, hr1⟩
    rcases hb2.2 with ⟨r2, hr2⟩
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨2 * (j + t) + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨2 * j + t + n + 1, by omega⟩⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2 with ⟨r, hr⟩
    omega

private lemma inner_odd_n1 (n j : ℕ) (hj : j ≤ n) :
    (∏ b ∈ (Finset.Icc (2 * j + 1) (2 * n + 1)).filter (fun b => Odd (2 * j + 1 + b + 2 * n + 2)),
        (2 * j + 1 + b + 2 * n + 2 + 1)) =
      ∏ t ∈ Finset.range (n - j), (2 * ((2 * j + n + 2) + t + 1)) := by
  refine Finset.prod_bij (fun b _ => (b - 2 * j - 2) / 2) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hb ⊢
    rcases hb.2 with ⟨r, hr⟩
    omega
  · intro b1 hb1 b2 hb2 h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb1 hb2
    rcases hb1.2 with ⟨r1, hr1⟩
    rcases hb2.2 with ⟨r2, hr2⟩
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨2 * (j + t + 1), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨2 * j + t + n + 2, by omega⟩⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2 with ⟨r, hr⟩
    omega

private lemma inner_odd_d0 (n j : ℕ) (hj : j ≤ n) :
    (∏ b ∈ (Finset.Icc (2 * j + 1) (2 * n)).filter (fun b => Even (2 * j + 1 + b + 2 * n + 1)),
        (2 * j + 1 + b + 2 * n + 1)) =
      ∏ t ∈ Finset.range (n - j), (2 * ((2 * j + n + 2) + t)) := by
  refine Finset.prod_bij (fun b _ => (b - 2 * j - 2) / 2) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hb ⊢
    rcases hb.2 with ⟨r, hr⟩
    omega
  · intro b1 hb1 b2 hb2 h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb1 hb2
    rcases hb1.2 with ⟨r1, hr1⟩
    rcases hb2.2 with ⟨r2, hr2⟩
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨2 * (j + t + 1), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨2 * j + t + n + 2, by omega⟩⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2 with ⟨r, hr⟩
    omega

private lemma layer_step_identity (n : ℕ) :
    (∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Odd (a + b + 2 * n + 2)),
          (a + b + 2 * n + 2 + 1)) * (2 * n).factorial * (2 * n + 1).factorial =
      (∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1)) *
      (∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 2))) *
      n.factorial * (3 * n + 1).factorial := by
  have hd0_ext :
      (∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1)) =
      ∏ a ∈ Finset.range (2 * (n + 1)),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1) := by
    symm
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.prod_range_succ]
    have hemp : (Finset.Icc (2 * n + 1) (2 * n)).filter
        (fun b => Even (2 * n + 1 + b + 2 * n + 1)) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.prod_empty, mul_one]
  let Pe := ∏ j ∈ Finset.range (n + 1), (2 * (2 * j + n + 1))
  let Po := ∏ j ∈ Finset.range (n + 1), (2 * (2 * j + n + 2))
  let Q1 := ∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 1))
  let Q2 := ∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 2))
  let Ne := ∏ j ∈ Finset.range (n + 1),
    ∏ b ∈ (Finset.Icc (2 * j) (2 * n + 1)).filter (fun b => Odd (2 * j + b + 2 * n + 2)),
      (2 * j + b + 2 * n + 2 + 1)
  let No := ∏ j ∈ Finset.range (n + 1),
    ∏ b ∈ (Finset.Icc (2 * j + 1) (2 * n + 1)).filter (fun b => Odd (2 * j + 1 + b + 2 * n + 2)),
      (2 * j + 1 + b + 2 * n + 2 + 1)
  let De := ∏ j ∈ Finset.range (n + 1),
    ∏ b ∈ (Finset.Icc (2 * j) (2 * n)).filter (fun b => Even (2 * j + b + 2 * n + 1)),
      (2 * j + b + 2 * n + 1)
  let Do := ∏ j ∈ Finset.range (n + 1),
    ∏ b ∈ (Finset.Icc (2 * j + 1) (2 * n)).filter (fun b => Even (2 * j + 1 + b + 2 * n + 1)),
      (2 * j + 1 + b + 2 * n + 1)
  have hNsplit :
      (∏ a ∈ Finset.range (2 * n + 2),
        ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Odd (a + b + 2 * n + 2)),
          (a + b + 2 * n + 2 + 1)) = Ne * No := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, prod_range_two_mul]
  have hDsplit :
      (∏ a ∈ Finset.range (2 * n + 1),
        ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
          (a + b + 2 * n + 1)) = De * Do := by
    rw [hd0_ext, prod_range_two_mul]
  have hEqE : Pe * Ne = Q1 * Q2 * De := by
    dsimp only [Pe, Ne, Q1, Q2, De]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j ≤ n := by simp only [Finset.mem_range] at hj; omega
    rw [inner_even_n1 n j hj', inner_even_d0 n j hj']
    have ht := telescope_even (2 * j + n + 1) (n - j)
    have h1 : 2 * j + n + 1 + (n - j) = j + 2 * n + 1 := by omega
    have h2 : 2 * j + n + 1 + (n - j) + 1 = j + 2 * n + 2 := by omega
    rw [h2, h1] at ht
    exact ht
  have hEqO : Po * No = Q2 * Do := by
    dsimp only [Po, No, Q2, Do]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j ≤ n := by simp only [Finset.mem_range] at hj; omega
    rw [inner_odd_n1 n j hj', inner_odd_d0 n j hj']
    have ht := telescope_odd (2 * j + n + 2) (n - j)
    have h1 : 2 * j + n + 2 + (n - j) = j + 2 * n + 2 := by omega
    rw [h1] at ht
    exact ht
  have hPfac : Pe * Po * n.factorial = 2 ^ (2 * (n + 1)) * (3 * n + 2).factorial := by
    have hPP : Pe * Po = ∏ i ∈ Finset.range (2 * (n + 1)), (2 * (n + 1 + i)) := by
      rw [prod_range_two_mul]
      congr 1
      · apply Finset.prod_congr rfl; intro j _; ring
      · apply Finset.prod_congr rfl; intro j _; ring
    rw [hPP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    calc 2 ^ (2 * (n + 1)) * (∏ i ∈ Finset.range (2 * (n + 1)), (n + 1 + i)) * n.factorial
        = 2 ^ (2 * (n + 1)) * (n.factorial * ∏ i ∈ Finset.range (2 * (n + 1)), (n + 1 + i)) := by ring
      _ = 2 ^ (2 * (n + 1)) * (n + 2 * (n + 1)).factorial := by rw [factorial_mul_prod_range]
      _ = 2 ^ (2 * (n + 1)) * (3 * n + 2).factorial := by congr 2; omega
  have hQ1fac : Q1 * (2 * n).factorial = 2 ^ (n + 1) * (3 * n + 1).factorial := by
    have hQ : Q1 = ∏ j ∈ Finset.range (n + 1), (2 * (2 * n + 1 + j)) := by
      apply Finset.prod_congr rfl; intro j _; ring
    rw [hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    calc 2 ^ (n + 1) * (∏ j ∈ Finset.range (n + 1), (2 * n + 1 + j)) * (2 * n).factorial
        = 2 ^ (n + 1) * ((2 * n).factorial * ∏ j ∈ Finset.range (n + 1), (2 * n + 1 + j)) := by ring
      _ = 2 ^ (n + 1) * (2 * n + (n + 1)).factorial := by rw [factorial_mul_prod_range]
      _ = 2 ^ (n + 1) * (3 * n + 1).factorial := by congr 2; omega
  have hQ2fac : Q2 * (2 * n + 1).factorial = 2 ^ (n + 1) * (3 * n + 2).factorial := by
    have hQ : Q2 = ∏ j ∈ Finset.range (n + 1), (2 * (2 * n + 1 + 1 + j)) := by
      apply Finset.prod_congr rfl; intro j _; ring
    rw [hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    calc 2 ^ (n + 1) * (∏ j ∈ Finset.range (n + 1), (2 * n + 1 + 1 + j)) * (2 * n + 1).factorial
        = 2 ^ (n + 1) * ((2 * n + 1).factorial * ∏ j ∈ Finset.range (n + 1), (2 * n + 1 + 1 + j)) := by ring
      _ = 2 ^ (n + 1) * (2 * n + 1 + (n + 1)).factorial := by rw [factorial_mul_prod_range]
      _ = 2 ^ (n + 1) * (3 * n + 2).factorial := by congr 2; omega
  have hPpos : 0 < Pe * Po := by
    apply Nat.mul_pos
    · exact Finset.prod_pos fun j _ => by omega
    · exact Finset.prod_pos fun j _ => by omega
  have hQeq : Q1 * Q2 * (2 * n).factorial * (2 * n + 1).factorial =
      Pe * Po * n.factorial * (3 * n + 1).factorial := by
    calc Q1 * Q2 * (2 * n).factorial * (2 * n + 1).factorial
        = (Q1 * (2 * n).factorial) * (Q2 * (2 * n + 1).factorial) := by ring
      _ = (2 ^ (n + 1) * (3 * n + 1).factorial) * (2 ^ (n + 1) * (3 * n + 2).factorial) := by
          rw [hQ1fac, hQ2fac]
      _ = (2 ^ (2 * (n + 1)) * (3 * n + 2).factorial) * (3 * n + 1).factorial := by
          rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring
      _ = Pe * Po * n.factorial * (3 * n + 1).factorial := by rw [← hPfac]
  rw [hNsplit, hDsplit]
  apply Nat.eq_of_mul_eq_mul_left hPpos
  calc Pe * Po * (Ne * No * (2 * n).factorial * (2 * n + 1).factorial)
      = (Pe * Ne) * (Po * No) * (2 * n).factorial * (2 * n + 1).factorial := by ring
    _ = (Q1 * Q2 * De) * (Q2 * Do) * (2 * n).factorial * (2 * n + 1).factorial := by
        rw [hEqE, hEqO]
    _ = (Q1 * Q2 * (2 * n).factorial * (2 * n + 1).factorial) * (De * Do * Q2) := by ring
    _ = (Pe * Po * n.factorial * (3 * n + 1).factorial) * (De * Do * Q2) := by rw [hQeq]
    _ = Pe * Po * (De * Do * Q2 * n.factorial * (3 * n + 1).factorial) := by ring

private lemma prod_denom_succ (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), (n + 1 + k).factorial) * n.factorial =
      (∏ k ∈ Finset.range n, (n + k).factorial) * (2 * n).factorial * (2 * n + 1).factorial := by
  have h1 : (∏ k ∈ Finset.range (n + 1), (n + 1 + k).factorial) * n.factorial =
      ∏ k ∈ Finset.range (n + 2), (n + k).factorial := by
    rw [Finset.prod_range_succ' (fun k => (n + k).factorial) (n + 1)]
    simp only [Nat.add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    omega
  rw [h1, Finset.prod_range_succ, Finset.prod_range_succ]
  congr 1
  · congr 1
    congr 1
    omega
  · congr 1
    omega

private lemma orbit_prod_eq_asm (n : ℕ) :
    (∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
        (orbitIndex p + 1)) * (∏ k ∈ Finset.range n, (n + k).factorial) =
      (∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
        orbitIndex p) * (∏ k ∈ Finset.range n, (3 * k + 1).factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_orbit_step_split n Odd (fun x => x + 1),
      prod_orbit_step_split n Even (fun x => x)]
    rw [layer_d1_eq n, Finset.prod_range_succ (fun k => (3 * k + 1).factorial) n]
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    calc ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
            (orbitIndex p + 1)) *
          (∏ a ∈ Finset.range (2 * n + 1),
            ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
              (a + b + 2 * n + 1 + 1)) *
          (∏ a ∈ Finset.range (2 * n + 2),
            ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Odd (a + b + 2 * n + 2)),
              (a + b + 2 * n + 2 + 1))) *
          (∏ k ∈ Finset.range (n + 1), (n + 1 + k).factorial) * n.factorial
        = ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
              (orbitIndex p + 1)) *
            (∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1 + 1)) *
            (∏ a ∈ Finset.range (2 * n + 2),
              ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Odd (a + b + 2 * n + 2)),
                (a + b + 2 * n + 2 + 1))) *
            ((∏ k ∈ Finset.range (n + 1), (n + 1 + k).factorial) * n.factorial) := by ring
      _ = ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
              (orbitIndex p + 1)) * (∏ k ∈ Finset.range n, (n + k).factorial)) *
            (∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1 + 1)) *
            ((∏ a ∈ Finset.range (2 * n + 2),
              ∏ b ∈ (Finset.Icc a (2 * n + 1)).filter (fun b => Odd (a + b + 2 * n + 2)),
                (a + b + 2 * n + 2 + 1)) * (2 * n).factorial * (2 * n + 1).factorial) := by
          rw [prod_denom_succ n]; ring
      _ = ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
              orbitIndex p) * (∏ k ∈ Finset.range n, (3 * k + 1).factorial)) *
            (∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1 + 1)) *
            ((∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1)) *
              (∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 2))) *
              n.factorial * (3 * n + 1).factorial) := by
          rw [ih, layer_step_identity n]
      _ = (∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
              orbitIndex p) *
            (∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Even (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1)) *
            ((∏ a ∈ Finset.range (2 * n + 1),
              ∏ b ∈ (Finset.Icc a (2 * n)).filter (fun b => Odd (a + b + 2 * n + 1)),
                (a + b + 2 * n + 1 + 1)) *
              (∏ j ∈ Finset.range (n + 1), (2 * (j + 2 * n + 2)))) *
            ((∏ k ∈ Finset.range n, (3 * k + 1).factorial) * (3 * n + 1).factorial) *
            n.factorial := by ring

private lemma eval_neg_one_even (h1 : H1) (h2 : H2) (n : ℕ) :
    (orbitEnumerator (2 * n)).eval (-1) = (Nat.card (SelfComplementary (2 * n)) : ℤ) := by
  have hev := eval_neg_one_even_mul h1 n
  have hasm : ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
        (orbitIndex p + 1) : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ) =
      ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
        orbitIndex p : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (3 * k + 1).factorial : ℕ) : ℤ) := by
    exact_mod_cast orbit_prod_eq_asm n
  have hsc : (Nat.card (SelfComplementary (2 * n)) : ℤ) *
      ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ) =
      ((∏ k ∈ Finset.range n, (3 * k + 1).factorial : ℕ) : ℤ) := by
    exact_mod_cast h2 n
  have hd_pos : 0 < ∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
      orbitIndex p := Finset.prod_pos fun p _ => orbitIndex_pos p
  have hf_pos : 0 < ∏ k ∈ Finset.range n, (n + k).factorial := prod_denom_pos n
  have hprod_ne : (((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
      orbitIndex p : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ)) ≠ 0 := by
    positivity
  apply mul_right_cancel₀ hprod_ne
  calc (orbitEnumerator (2 * n)).eval (-1) *
        (((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
          orbitIndex p : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ))
      = ((orbitEnumerator (2 * n)).eval (-1) *
          ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
            orbitIndex p : ℕ) : ℤ)) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ) := by ring
    _ = ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Odd (orbitIndex p)),
          (orbitIndex p + 1) : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ) := by
        rw [hev]
    _ = ((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
          orbitIndex p : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (3 * k + 1).factorial : ℕ) : ℤ) := hasm
    _ = (Nat.card (SelfComplementary (2 * n)) : ℤ) *
        (((∏ p ∈ (Finset.univ : Finset (Orbit (2 * n))).filter (fun p => Even (orbitIndex p)),
          orbitIndex p : ℕ) : ℤ) * ((∏ k ∈ Finset.range n, (n + k).factorial : ℕ) : ℤ)) := by
        rw [← hsc]; ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_256498.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro m
    convert h1 m
  · intro m
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n = 2 * n by omega]
      exact eval_neg_one_even h1 h2 n
    · rw [eval_neg_one_odd h1 n, card_selfComplementary_odd n]
      rfl
  · exact equiv_sc_asm h2 h3

end OMA.R_mo_256498_R1
