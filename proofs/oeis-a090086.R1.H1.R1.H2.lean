import OMAReductions.R_oeis_a090086_R1_H1_R1

-- Step oeis-a090086.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a090086.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ (G : Type) [CommGroup G] [Fintype G] (e s : ℕ),     0 < e → (∀ g : G, g^e = 1) → Fintype.card G ≤ 2^s →     ∀ (I : Finset ℕ) (f : ℕ → G), e*(s+1) < I.card →       ∃ T ⊆ I, T.Nonempty ∧ ∏ q ∈ T, f q = 1
-- Source: W. R. Alford, A. Granville, C. Pomerance, There are infinitely many Carmichael numbers,
-- Theorem 1.1, pp. 709–710, https://math.dartmouth.edu/~carlp/PDF/paper95.pdf#page=8

open Finset

-- 二項展開の最初の2項だけで、残る指標の割合が e 個の添字ごとに半分以下になる。
private lemma davenport_pow_half {e : ℕ} (he : 0 < e) :
    2 * (e - 1)^e ≤ e^e := by
  have heq : e - 1 + 1 = e := by omega
  have hp : (e - 1)^e = (e - 1)^(e - 1) * (e - 1) :=
    (congrArg ((e - 1)^·) heq.symm).trans (pow_succ _ _)
  have hb := pow_add_mul_le_add_pow (a := e - 1) (b := (1 : ℕ)) (Nat.zero_le _)
    (Nat.zero_le _) e
  simp only [heq, mul_one] at hb
  calc
    _ = (e - 1)^e + (e - 1)^e := by rw [two_mul]
    _ ≤ (e - 1)^e + e * (e - 1)^(e - 1) := by
      rw [Nat.add_le_add_iff_left, hp, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ ≤ _ := hb

private theorem davenport_bound (G : Type) [CommGroup G] [Fintype G] (e s : ℕ)
    (he : 0 < e) (hexp : ∀ g : G, g^e = 1) (hG : Fintype.card G ≤ 2^s)
    (I : Finset ℕ) (f : ℕ → G) (hI : e*(s+1) < I.card) :
    ∃ T ⊆ I, T.Nonempty ∧ ∏ q ∈ T, f q = 1 := by
  classical
  obtain ⟨J, hJ, hJcard⟩ := Finset.exists_subset_card_eq hI.le
  let X := AddChar (Additive G) ℂ
  let ev (χ : X) : G →* ℂ :=
    { toFun := fun g => χ (Additive.ofMul g)
      map_one' := χ.map_zero_eq_one
      map_mul' := χ.map_add_eq_mul }
  let roots := Polynomial.nthRootsFinset e (1 : ℂ)
  have hroots : roots.card ≤ e := by
    rw [show roots = (Polynomial.nthRoots e (1 : ℂ)).toFinset by
      exact Polynomial.nthRootsFinset_def ..]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hroots_ne : roots.Nonempty :=
    ⟨1, (Polynomial.mem_nthRootsFinset he _).2 (one_pow _)⟩
  -- 添字 i で残っている指標の評価値のうち、最も頻度が高い値を選ぶ。
  have chooseValue (S : Finset X) (i : ℕ) :
      ∃ x : ℂ, x ≠ 0 ∧ (S.filter (fun χ => ev χ (f i) ≠ x)).card * e ≤
        S.card * (e - 1) := by
    let count (x : ℂ) := (S.filter (fun χ => ev χ (f i) = x)).card
    obtain ⟨x, hx, hmax⟩ := exists_max_image roots count hroots_ne
    have hxp := (Polynomial.mem_nthRootsFinset he (1 : ℂ)).1 hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [Nat.ne_of_gt he] at hxp
    refine ⟨x, hx0, ?_⟩
    have hcount : S.card ≤ e * count x := calc
      S.card = ∑ y ∈ roots, count y := by
        apply card_eq_sum_card_fiberwise
        intro χ _
        apply (Polynomial.mem_nthRootsFinset he (1 : ℂ)).2
        simpa only [map_pow, map_one] using congrArg (ev χ) (hexp (f i))
      _ ≤ ∑ _y ∈ roots, count x := sum_le_sum hmax
      _ = roots.card * count x := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hroots
    have hpart := S.card_filter_add_card_filter_not (fun χ => ev χ (f i) = x)
    change count x + (S.filter fun χ => ev χ (f i) ≠ x).card = S.card at hpart
    have hpart' := congrArg (· * e) hpart
    rw [add_mul, mul_comm (count x) e] at hpart'
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  let remaining (K : Finset ℕ) (a : ℕ → ℂ) : Finset X :=
    univ.filter (fun χ => ∀ i ∈ K, ev χ (f i) ≠ a i)
  have hgreedy (K : Finset ℕ) : ∃ a : ℕ → ℂ, (∀ i ∈ K, a i ≠ 0) ∧
      (remaining K a).card * e^K.card ≤ Fintype.card X * (e-1)^K.card := by
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, by simp, by simp [remaining]⟩
    | @insert i K hi ih =>
      obtain ⟨a, ha, hbound⟩ := ih
      obtain ⟨x, hx, hcut⟩ := chooseValue (remaining K a) i
      let b := Function.update a i x
      have hbi : b i = x := Function.update_self ..
      have hbK (j : ℕ) (hj : j ∈ K) : b j = a j :=
        Function.update_of_ne (show j ≠ i from fun hij => hi (hij ▸ hj)) x a
      have hremain : remaining (insert i K) b =
          (remaining K a).filter (fun χ => ev χ (f i) ≠ x) := by
        ext χ
        simp only [remaining, mem_filter, mem_univ, true_and, forall_mem_insert, hbi]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun j hj => hbK j hj ▸ h₂ j hj, h₁⟩,
          fun ⟨h₁, h₂⟩ => ⟨h₂, fun j hj => (hbK j hj).symm ▸ h₁ j hj⟩⟩
      refine ⟨b, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rwa [hbi]
        · exact (hbK j hj).symm ▸ ha j hj
      rw [hremain, card_insert_of_notMem hi, pow_succ, pow_succ]
      calc
        _ = (((remaining K a).filter fun χ => ev χ (f i) ≠ x).card * e) * e^K.card := by ring
        _ ≤ ((remaining K a).card * (e-1)) * e^K.card := Nat.mul_le_mul_right _ hcut
        _ = ((remaining K a).card * e^K.card) * (e-1) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (e-1) hbound
  obtain ⟨a, ha, hbound⟩ := hgreedy J
  have hpow : 2^(s+1) * (e-1)^J.card ≤ e^J.card := by
    simpa only [hJcard, pow_mul, mul_pow] using Nat.pow_le_pow_left (davenport_pow_half he) (s+1)
  have hX : Fintype.card X ≤ 2^s := by
    change Fintype.card (AddChar (Additive G) ℂ) ≤ _
    simpa only [AddChar.card_eq, Fintype.card_additive] using hG
  have hempty : remaining J a = ∅ := by
    apply card_eq_zero.mp
    by_contra hne
    have hlo : e^J.card ≤ (remaining J a).card * e^J.card := by
      have hcard : 1 ≤ (remaining J a).card := Nat.pos_of_ne_zero hne
      simpa only [one_mul] using Nat.mul_le_mul_right (e^J.card) hcard
    have hdouble : 2 * e^J.card ≤ e^J.card := calc
      _ ≤ 2 * (Fintype.card X * (e-1)^J.card) := Nat.mul_le_mul_left 2 (hlo.trans hbound)
      _ ≤ 2 * (2^s * (e-1)^J.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX)
      _ = 2^(s+1) * (e-1)^J.card := by rw [pow_succ]; ring
      _ ≤ _ := hpow
    have hpos : 0 < e^J.card := pow_pos he _
    omega
  have hmatch (χ : X) : ∃ i ∈ J, ev χ (f i) = a i := by
    by_contra! hnone
    have hm : χ ∈ remaining J a := by simpa [remaining] using hnone
    simp [hempty] at hm
  by_contra hno
  -- 積を展開して指標全体で和を取ると、直交性により積が1の部分集合の項だけが残る。
  let coeff (T : Finset ℕ) := (∏ i ∈ J \ T, a i) * (-1 : ℂ)^T.card
  have hexpand (χ : X) :
      (∏ i ∈ J, (a i - ev χ (f i))) =
        ∑ T ∈ J.powerset, coeff T * ev χ (∏ i ∈ T, f i) := by
    rw [show (∏ i ∈ J, (a i - ev χ (f i))) =
        ∏ i ∈ J, ((-1) * ev χ (f i) + a i) by
      simp only [sub_eq_add_neg, neg_one_mul, add_comm], prod_add]
    apply sum_congr rfl
    intro T _
    simp only [coeff, prod_mul_distrib, prod_const, map_prod]
    ring
  have hzero (χ : X) : ∏ i ∈ J, (a i - ev χ (f i)) = 0 := by
    obtain ⟨i, hi, hxi⟩ := hmatch χ
    exact Finset.prod_eq_zero hi (sub_eq_zero.mpr hxi.symm)
  have hsum : (∑ T ∈ J.powerset, coeff T * ∑ χ : X, ev χ (∏ i ∈ T, f i)) = 0 := calc
    _ = ∑ T ∈ J.powerset, ∑ χ : X, coeff T * ev χ (∏ i ∈ T, f i) := by
      simp only [mul_sum]
    _ = ∑ χ : X, ∑ T ∈ J.powerset, coeff T * ev χ (∏ i ∈ T, f i) := sum_comm
    _ = 0 := by simp only [← hexpand, hzero, sum_const_zero]
  have hsingle : (∑ T ∈ J.powerset, coeff T * ∑ χ : X, ev χ (∏ i ∈ T, f i)) =
      coeff ∅ * ∑ χ : X, ev χ (∏ i ∈ (∅ : Finset ℕ), f i) := by
    apply sum_eq_single ∅
    · intro T hT hne
      have hne1 : (∏ i ∈ T, f i) ≠ 1 := fun hp =>
        hno ⟨T, (mem_powerset.mp hT).trans hJ, nonempty_iff_ne_empty.mpr hne, hp⟩
      have hne0 : Additive.ofMul (∏ i ∈ T, f i) ≠ (0 : Additive G) := hne1
      have hz : (∑ χ : X, ev χ (∏ i ∈ T, f i)) = 0 :=
        AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hne0
      rw [hz, mul_zero]
    · simp
  rw [hsingle] at hsum
  simp only [coeff, sdiff_empty, card_empty, pow_zero, prod_empty, map_one,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  exact (mul_ne_zero (prod_ne_zero_iff.mpr ha) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hsum

theorem OMA.solution : OMA.R_oeis_a090086_R1_H1_R1.H2 :=
  davenport_bound
