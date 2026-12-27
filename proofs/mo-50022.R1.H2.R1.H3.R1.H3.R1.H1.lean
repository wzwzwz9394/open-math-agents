import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1

-- Step mo-50022.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-50022.R1.H2.R1.H3.R1.H3.R1
-- Credit: @benfavre

open Polynomial Finset
open scoped BigOperators

namespace OMA_mo_50022_H1_Helper

private noncomputable def geomPoly (N : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range N, (X : Polynomial ℤ) ^ i

private noncomputable def geomPow (N B : ℕ) : Polynomial ℤ :=
  ∑ a ∈ Finset.range N, (X : Polynomial ℤ) ^ (a * B)

private noncomputable def qStep (N m : ℕ) : Polynomial ℤ :=
  1 + (X - 1) * ∑ a ∈ Finset.range N,
    (X : Polynomial ℤ) ^ a * ∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N)

private lemma geomPoly_mul_X_sub_one (N : ℕ) :
    geomPoly N * (X - 1) = (X : Polynomial ℤ) ^ N - 1 := by
  simpa [geomPoly] using geom_sum_mul (X : Polynomial ℤ) N

private lemma geomPoly_dvd_X_pow_sub_one (N : ℕ) :
    geomPoly N ∣ (X : Polynomial ℤ) ^ N - 1 :=
  ⟨X - 1, (geomPoly_mul_X_sub_one N).symm⟩

private lemma geomPoly_dvd_X_pow_mul_sub_one (N m : ℕ) :
    geomPoly N ∣ (X : Polynomial ℤ) ^ (m * N) - 1 := by
  have h1 : (X : Polynomial ℤ) ^ N - 1 ∣ ((X : Polynomial ℤ) ^ N) ^ m - 1 ^ m :=
    sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 m
  rw [← pow_mul, mul_comm N m, one_pow] at h1
  exact (geomPoly_dvd_X_pow_sub_one N).trans h1

private lemma geomPoly_dvd_shift_sub (N a t : ℕ) :
    geomPoly N ∣ (X : Polynomial ℤ) ^ (a + t * N) - (X : Polynomial ℤ) ^ a := by
  have h : (X : Polynomial ℤ) ^ (a + t * N) - (X : Polynomial ℤ) ^ a =
      (X : Polynomial ℤ) ^ a * ((X : Polynomial ℤ) ^ (t * N) - 1) := by
    rw [pow_add, mul_sub, mul_one]
  rw [h]
  exact dvd_mul_of_dvd_right (geomPoly_dvd_X_pow_mul_sub_one N t) _

private lemma geomPow_eq_geomPoly_mul_qStep (N m : ℕ) :
    geomPow N (m * N + 1) = geomPoly N * qStep N m := by
  have hdiff : geomPow N (m * N + 1) - geomPoly N =
      ∑ a ∈ Finset.range N, (X : Polynomial ℤ) ^ a * ((X : Polynomial ℤ) ^ (a * m * N) - 1) := by
    unfold geomPow geomPoly
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : a * (m * N + 1) = a + a * m * N := by ring
    rw [hexp, pow_add, mul_sub, mul_one]
  have hterm : ∀ a : ℕ, (X : Polynomial ℤ) ^ (a * m * N) - 1 =
      (∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N)) * ((X : Polynomial ℤ) ^ N - 1) := by
    intro a
    have h := geom_sum_mul ((X : Polynomial ℤ) ^ N) (a * m)
    rw [← pow_mul, mul_comm N (a * m)] at h
    have hsum : (∑ t ∈ Finset.range (a * m), ((X : Polynomial ℤ) ^ N) ^ t) =
        ∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← pow_mul, mul_comm N t]
    rw [hsum] at h
    exact h.symm
  have hrhs : geomPoly N * qStep N m =
      geomPoly N + ∑ a ∈ Finset.range N,
        (X : Polynomial ℤ) ^ a * ((X : Polynomial ℤ) ^ (a * m * N) - 1) := by
    unfold qStep
    rw [mul_add, mul_one, ← mul_assoc, geomPoly_mul_X_sub_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hterm a]
    ring
  rw [hrhs, ← hdiff]
  ring

private lemma X_sub_one_mul_weighted_sum (n : ℕ) :
    (X - 1) * (∑ a ∈ Finset.range n, C (a : ℤ) * (X : Polynomial ℤ) ^ a) =
      C ((n : ℤ) - 1) * (X : Polynomial ℤ) ^ n - geomPoly n + 1 := by
  induction n with
  | zero =>
    simp [geomPoly]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hg : geomPoly (k + 1) = geomPoly k + (X : Polynomial ℤ) ^ k := by
      unfold geomPoly
      rw [Finset.sum_range_succ]
    rw [hg, pow_succ]
    push_cast
    simp only [map_add, map_sub, map_one]
    ring

private lemma geomPoly_dvd_qStep_sub (N m : ℕ) :
    geomPoly N ∣ qStep N m - C ((m * N + 1 : ℕ) : ℤ) := by
  have hinner : ∀ a : ℕ, geomPoly N ∣
      (∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N)) - C ((a * m : ℕ) : ℤ) := by
    intro a
    have heq : (∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N)) - C ((a * m : ℕ) : ℤ) =
        ∑ t ∈ Finset.range (a * m), ((X : Polynomial ℤ) ^ (t * N) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← map_natCast C]
    rw [heq]
    exact Finset.dvd_sum fun t _ => geomPoly_dvd_X_pow_mul_sub_one N t
  have h1 : geomPoly N ∣
      qStep N m - (1 + C (m : ℤ) * ((X - 1) * ∑ a ∈ Finset.range N, C (a : ℤ) * (X : Polynomial ℤ) ^ a)) := by
    have heq : qStep N m - (1 + C (m : ℤ) * ((X - 1) * ∑ a ∈ Finset.range N, C (a : ℤ) * (X : Polynomial ℤ) ^ a)) =
        (X - 1) * ∑ a ∈ Finset.range N, (X : Polynomial ℤ) ^ a *
          ((∑ t ∈ Finset.range (a * m), (X : Polynomial ℤ) ^ (t * N)) - C ((a * m : ℕ) : ℤ)) := by
      unfold qStep
      rw [show C (m : ℤ) * ((X - 1) * ∑ a ∈ Finset.range N, C (a : ℤ) * (X : Polynomial ℤ) ^ a) =
          (X - 1) * ∑ a ∈ Finset.range N, (X : Polynomial ℤ) ^ a * C ((a * m : ℕ) : ℤ) by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast
        rw [map_mul]
        ring]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (hinner a) _) _
  have h2 : geomPoly N ∣
      (1 + C (m : ℤ) * ((X - 1) * ∑ a ∈ Finset.range N, C (a : ℤ) * (X : Polynomial ℤ) ^ a)) -
        C ((m * N + 1 : ℕ) : ℤ) := by
    rw [X_sub_one_mul_weighted_sum]
    have heq : 1 + C (m : ℤ) * (C ((N : ℤ) - 1) * (X : Polynomial ℤ) ^ N - geomPoly N + 1) -
        C ((m * N + 1 : ℕ) : ℤ) =
        C (m : ℤ) * (C ((N : ℤ) - 1) * ((X : Polynomial ℤ) ^ N - 1) - geomPoly N) := by
      push_cast
      simp only [map_add, map_sub, map_mul, map_one]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right (geomPoly_dvd_X_pow_sub_one N) _) (dvd_refl _)) _
  have hsum := dvd_add h1 h2
  convert hsum using 1
  ring

private def digitSet (N B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (digitSet N B k).biUnion (fun a => (Finset.range N).image (fun d => a + d * B ^ k))

private lemma digitSet_lt {N B : ℕ} (hNB : N ≤ B) (k : ℕ) :
    ∀ a ∈ digitSet N B k, a < B ^ k := by
  induction k with
  | zero =>
    intro a ha
    rw [digitSet, Finset.mem_singleton] at ha
    simp [ha]
  | succ k ih =>
    intro x hx
    rw [digitSet, Finset.mem_biUnion] at hx
    rcases hx with ⟨a, ha, hx⟩
    rw [Finset.mem_image] at hx
    rcases hx with ⟨d, hd, rfl⟩
    rw [Finset.mem_range] at hd
    have ha_lt := ih a ha
    have hd_lt : d < B := lt_of_lt_of_le hd hNB
    have h1 : a + d * B ^ k < B ^ k + d * B ^ k := by omega
    have h2 : B ^ k + d * B ^ k = (d + 1) * B ^ k := by ring
    have h3 : (d + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hd_lt
    rw [pow_succ']
    omega

private lemma sum_digitSet {N B : ℕ} (hB : 0 < B) (hNB : N ≤ B) (k : ℕ) :
    ∑ i ∈ digitSet N B k, (X : Polynomial ℤ) ^ i =
      ∏ j ∈ Finset.range k, geomPow N (B ^ j) := by
  induction k with
  | zero =>
    simp [digitSet]
  | succ k ih =>
    rw [digitSet, Finset.prod_range_succ, ← ih]
    have hdisj : Set.PairwiseDisjoint (digitSet N B k : Set ℕ)
        (fun a => (Finset.range N).image (fun d => a + d * B ^ k)) := by
      intro a₁ ha₁ a₂ ha₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨d₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨d₂, _, heq⟩
      have h1 := digitSet_lt hNB k a₁ ha₁
      have h2 := digitSet_lt hNB k a₂ ha₂
      have hmod1 : (a₁ + d₁ * B ^ k) % B ^ k = a₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
      have hmod2 : (a₂ + d₂ * B ^ k) % B ^ k = a₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
      have : a₁ = a₂ := by rw [← hmod1, ← heq, hmod2]
      exact hne this
    rw [Finset.sum_biUnion hdisj]
    have hpos : 0 < B ^ k := pow_pos hB k
    have hinner : ∀ a ∈ digitSet N B k,
        (∑ i ∈ (Finset.range N).image (fun d => a + d * B ^ k), (X : Polynomial ℤ) ^ i) =
          (X : Polynomial ℤ) ^ a * geomPow N (B ^ k) := by
      intro a _
      have hinj : Set.InjOn (fun d : ℕ => a + d * B ^ k) (Finset.range N : Set ℕ) := by
        intro d₁ _ d₂ _ h
        dsimp only at h
        have hmul : d₁ * B ^ k = d₂ * B ^ k := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      rw [Finset.sum_image hinj, geomPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pow_add]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]

private lemma digitSet_factor {N B : ℕ} (hN : 2 ≤ N) (hNB : N ≤ B) (hBmod : B % N = 1) (k : ℕ) :
    ∃ Q : Polynomial ℤ,
      (∑ i ∈ digitSet N B k, (X : Polynomial ℤ) ^ i) = (geomPoly N) ^ k * Q ∧
      geomPoly N ∣ Q - C ((B ^ (∑ j ∈ Finset.range k, j) : ℕ) : ℤ) := by
  have hpow_mod : ∀ j : ℕ, B ^ j % N = 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih, hBmod, one_mul, Nat.mod_eq_of_lt (by omega)]
  have hpow_eq : ∀ j : ℕ, B ^ j = (B ^ j / N) * N + 1 := by
    intro j
    have h1 := Nat.div_add_mod (B ^ j) N
    rw [hpow_mod j, mul_comm] at h1
    omega
  refine ⟨∏ j ∈ Finset.range k, qStep N (B ^ j / N), ?_, ?_⟩
  · rw [sum_digitSet (by omega) hNB k]
    have hfac : ∀ j ∈ Finset.range k,
        geomPow N (B ^ j) = geomPoly N * qStep N (B ^ j / N) := by
      intro j _
      conv_lhs => rw [hpow_eq j]
      exact geomPow_eq_geomPoly_mul_qStep N (B ^ j / N)
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  · have hprod_dvd : ∀ s : Finset ℕ,
        geomPoly N ∣
          (∏ j ∈ s, qStep N (B ^ j / N)) - C ((B ^ (∑ j ∈ s, j) : ℕ) : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.sum_insert hjs, pow_add, Nat.cast_mul, map_mul]
        have hj : geomPoly N ∣ qStep N (B ^ j / N) - C ((B ^ j : ℕ) : ℤ) := by
          have h := geomPoly_dvd_qStep_sub N (B ^ j / N)
          rwa [← hpow_eq j] at h
        have hdecomp :
            qStep N (B ^ j / N) * (∏ i ∈ s, qStep N (B ^ i / N)) -
              C ((B ^ j : ℕ) : ℤ) * C ((B ^ (∑ i ∈ s, i) : ℕ) : ℤ) =
            (qStep N (B ^ j / N) - C ((B ^ j : ℕ) : ℤ)) * (∏ i ∈ s, qStep N (B ^ i / N)) +
            C ((B ^ j : ℕ) : ℤ) * ((∏ i ∈ s, qStep N (B ^ i / N)) - C ((B ^ (∑ i ∈ s, i) : ℕ) : ℤ)) := by
          ring
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_left hj _) (dvd_mul_of_dvd_right ih _)
    exact hprod_dvd (Finset.range k)

private lemma exists_pos_list_mod_geomPoly {N : ℕ} (hN : 2 ≤ N) (r : Polynomial ℤ) :
    ∃ L : List ℕ, geomPoly N ∣ r - (L.map (fun a => (X : Polynomial ℤ) ^ a)).sum := by
  induction r using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨Lp, hp⟩
    rcases ihq with ⟨Lq, hq⟩
    refine ⟨Lp ++ Lq, ?_⟩
    rw [List.map_append, List.sum_append]
    have : p + q - ((Lp.map fun a => (X : Polynomial ℤ) ^ a).sum +
        (Lq.map fun a => (X : Polynomial ℤ) ^ a).sum) =
        (p - (Lp.map fun a => (X : Polynomial ℤ) ^ a).sum) +
        (q - (Lq.map fun a => (X : Polynomial ℤ) ^ a).sum) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n c =>
    have hmon : Polynomial.monomial n c = C c * (X : Polynomial ℤ) ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon]
    by_cases hc : 0 ≤ c
    · refine ⟨List.replicate c.toNat n, ?_⟩
      have hsum : ((List.replicate c.toNat n).map (fun a => (X : Polynomial ℤ) ^ a)).sum =
          C c * (X : Polynomial ℤ) ^ n := by
        rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, ← map_natCast C,
          Int.toNat_of_nonneg hc]
      rw [hsum, sub_self]
      exact dvd_zero _
    · set m : ℕ := (-c).toNat
      have hm_eq : c = -(m : ℤ) := by omega
      let block : List ℕ := (List.range (N - 1)).map (fun i => n + i + 1)
      have hblock_sum : (block.map (fun a => (X : Polynomial ℤ) ^ a)).sum =
          (X : Polynomial ℤ) ^ n * (geomPoly N - 1) := by
        have h1 : (block.map (fun a => (X : Polynomial ℤ) ^ a)).sum =
            ∑ i ∈ Finset.range (N - 1), (X : Polynomial ℤ) ^ (n + i + 1) := by
          have hgen : ∀ t : ℕ, (((List.range t).map (fun i => n + i + 1)).map
              (fun a => (X : Polynomial ℤ) ^ a)).sum =
              ∑ i ∈ Finset.range t, (X : Polynomial ℤ) ^ (n + i + 1) := by
            intro t
            induction t with
            | zero => simp
            | succ k ihk =>
              rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
                Finset.sum_range_succ, ihk]
              simp
          exact hgen (N - 1)
        rw [h1]
        have hg : geomPoly N - 1 = ∑ i ∈ Finset.range (N - 1), (X : Polynomial ℤ) ^ (i + 1) := by
          have hN1 : N = (N - 1) + 1 := by omega
          unfold geomPoly
          conv_lhs => rw [hN1, Finset.sum_range_succ']
          simp
        rw [hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_add, show n + (i + 1) = n + i + 1 by omega]
      refine ⟨(List.replicate m block).flatten, ?_⟩
      have hflat : (((List.replicate m block).flatten).map (fun a => (X : Polynomial ℤ) ^ a)).sum =
          C (m : ℤ) * ((X : Polynomial ℤ) ^ n * (geomPoly N - 1)) := by
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append,
            hblock_sum, ihk]
          push_cast
          simp only [map_add, map_one]
          ring
      rw [hflat, hm_eq]
      have heq : C (-(m : ℤ)) * (X : Polynomial ℤ) ^ n -
          C (m : ℤ) * ((X : Polynomial ℤ) ^ n * (geomPoly N - 1)) =
          geomPoly N * (-(C (m : ℤ) * (X : Polynomial ℤ) ^ n)) := by
        rw [map_neg]
        ring
      rw [heq]
      exact dvd_mul_right _ _

private lemma shift_list_disjoint {N : ℕ} (hN : 2 ≤ N) (D : Finset ℕ) (L : List ℕ)
    (s : Finset ℕ) (h0 : 0 ∉ s) :
    ∃ s' : Finset ℕ, s ⊆ s' ∧ 0 ∉ s' ∧
      ∃ shiftSum : Polynomial ℤ,
        (∑ i ∈ s', (X : Polynomial ℤ) ^ i) =
          (∑ i ∈ s, (X : Polynomial ℤ) ^ i) + shiftSum * (∑ j ∈ D, (X : Polynomial ℤ) ^ j) ∧
        geomPoly N ∣ shiftSum - (L.map (fun a => (X : Polynomial ℤ) ^ a)).sum := by
  induction L generalizing s with
  | nil =>
    exact ⟨s, subset_rfl, h0, 0, by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨s₁, hs₁_sub, hs₁_0, sh₁, hsh₁_eq, hsh₁_dvd⟩ := ih s h0
    set t : ℕ := s₁.sup id + 1
    let shiftD : Finset ℕ := D.image (fun j => a + t * N + j)
    have hdisj : Disjoint s₁ shiftD := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hle : x ≤ s₁.sup id := Finset.le_sup (f := id) hx₁
      rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
      have ht : s₁.sup id + 1 ≤ t := le_refl _
      have h2 : t * 2 ≤ t * N := Nat.mul_le_mul_left t hN
      omega
    have h0_shift : 0 ∉ shiftD := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have ht1 : 1 ≤ t := by omega
      have hmul : 2 ≤ t * N := by nlinarith
      omega
    have hinj : Set.InjOn (fun j : ℕ => a + t * N + j) (D : Set ℕ) := by
      intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    have hshift_sum : ∑ i ∈ shiftD, (X : Polynomial ℤ) ^ i =
        (X : Polynomial ℤ) ^ (a + t * N) * ∑ j ∈ D, (X : Polynomial ℤ) ^ j := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
    refine ⟨s₁ ∪ shiftD, hs₁_sub.trans Finset.subset_union_left, ?_,
      (X : Polynomial ℤ) ^ (a + t * N) + sh₁, ?_, ?_⟩
    · rw [Finset.mem_union]
      tauto
    · rw [Finset.sum_union hdisj, hsh₁_eq, hshift_sum]
      ring
    · rw [List.map_cons, List.sum_cons]
      have heq : (X : Polynomial ℤ) ^ (a + t * N) + sh₁ -
          ((X : Polynomial ℤ) ^ a + (L.map (fun b => (X : Polynomial ℤ) ^ b)).sum) =
          ((X : Polynomial ℤ) ^ (a + t * N) - (X : Polynomial ℤ) ^ a) +
          (sh₁ - (L.map (fun b => (X : Polynomial ℤ) ^ b)).sum) := by ring
      rw [heq]
      exact dvd_add (geomPoly_dvd_shift_sub N a t) hsh₁_dvd

private lemma exists_witness_geomPoly_pow {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
      (geomPoly N) ^ k ∣ 1 - ∑ i ∈ s, (X : Polynomial ℤ) ^ i := by
  induction k with
  | zero =>
    refine ⟨{1}, Finset.singleton_nonempty 1, by simp, ?_⟩
    rw [pow_zero]
    exact one_dvd _
  | succ k ih =>
    obtain ⟨s, hs_ne, hs_0, h_dvd⟩ := ih
    rcases h_dvd with ⟨h, hh⟩
    set B₁ : ℕ := N + 1
    set B₂ : ℕ := 2 * N + 1
    have hB1_mod : B₁ % N = 1 := by
      have : B₁ = N * 1 + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hB2_mod : B₂ % N = 1 := by
      have : B₂ = N * 2 + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨Q₁, hD1_eq, hQ1_dvd⟩ := digitSet_factor hN (by omega : N ≤ B₁) hB1_mod k
    obtain ⟨Q₂, hD2_eq, hQ2_dvd⟩ := digitSet_factor hN (by omega : N ≤ B₂) hB2_mod k
    set e : ℕ := ∑ j ∈ Finset.range k, j
    have hcopB : Nat.Coprime B₁ B₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd B₁ B₂ ∣ B₁ := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd B₁ B₂ ∣ B₂ := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd B₁ B₂ ∣ 2 * B₁ := dvd_mul_of_dvd_right hd1 2
      have hd4 : Nat.gcd B₁ B₂ ∣ 2 * B₁ - B₂ := Nat.dvd_sub hd3 hd2
      have h1 : 2 * B₁ - B₂ = 1 := by omega
      rw [h1, Nat.dvd_one] at hd4
      exact hd4
    have hcop_pow : Nat.Coprime (B₁ ^ e) (B₂ ^ e) := (hcopB.pow_left e).pow_right e
    have hbez : (1 : ℤ) = (B₁ ^ e : ℕ) * Nat.gcdA (B₁ ^ e) (B₂ ^ e) +
        (B₂ ^ e : ℕ) * Nat.gcdB (B₁ ^ e) (B₂ ^ e) := by
      have h := Nat.gcd_eq_gcd_ab (B₁ ^ e) (B₂ ^ e)
      rw [hcop_pow.gcd_eq_one] at h
      simpa using h
    set u : ℤ := Nat.gcdA (B₁ ^ e) (B₂ ^ e)
    set v : ℤ := Nat.gcdB (B₁ ^ e) (B₂ ^ e)
    obtain ⟨L₁, hL1_dvd⟩ := exists_pos_list_mod_geomPoly hN (C u * h)
    obtain ⟨L₂, hL2_dvd⟩ := exists_pos_list_mod_geomPoly hN (C v * h)
    obtain ⟨s₁, hs₁_sub, hs₁_0, sh₁, hsh₁_eq, hsh₁_dvd⟩ :=
      shift_list_disjoint hN (digitSet N B₁ k) L₁ s hs_0
    obtain ⟨s₂, hs₂_sub, hs₂_0, sh₂, hsh₂_eq, hsh₂_dvd⟩ :=
      shift_list_disjoint hN (digitSet N B₂ k) L₂ s₁ hs₁_0
    refine ⟨s₂, hs_ne.mono (hs₁_sub.trans hs₂_sub), hs₂_0, ?_⟩
    have hdiff_s2 : 1 - ∑ i ∈ s₂, (X : Polynomial ℤ) ^ i =
        (geomPoly N) ^ k * (h - sh₁ * Q₁ - sh₂ * Q₂) := by
      rw [hsh₂_eq, hsh₁_eq, hD1_eq, hD2_eq]
      have : 1 - ((∑ i ∈ s, (X : Polynomial ℤ) ^ i) + sh₁ * ((geomPoly N) ^ k * Q₁) +
          sh₂ * ((geomPoly N) ^ k * Q₂)) =
          (1 - ∑ i ∈ s, (X : Polynomial ℤ) ^ i) - (geomPoly N) ^ k * (sh₁ * Q₁ + sh₂ * Q₂) := by
        ring
      rw [this, hh]
      ring
    have hrem_dvd : geomPoly N ∣ h - sh₁ * Q₁ - sh₂ * Q₂ := by
      let S₁ := (L₁.map (fun a => (X : Polynomial ℤ) ^ a)).sum
      let S₂ := (L₂.map (fun a => (X : Polynomial ℤ) ^ a)).sum
      have hc1 : geomPoly N ∣ C u * h - sh₁ := by
        have := dvd_sub hL1_dvd hsh₁_dvd
        convert this using 1
        ring
      have hc2 : geomPoly N ∣ C v * h - sh₂ := by
        have := dvd_sub hL2_dvd hsh₂_dvd
        convert this using 1
        ring
      have hterm1 : geomPoly N ∣ C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) - sh₁ * Q₁ := by
        have hdecomp : C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) - sh₁ * Q₁ =
            C ((B₁ ^ e : ℕ) : ℤ) * (C u * h - sh₁) -
            sh₁ * (Q₁ - C ((B₁ ^ e : ℕ) : ℤ)) := by ring
        rw [hdecomp]
        exact dvd_sub (dvd_mul_of_dvd_right hc1 _) (dvd_mul_of_dvd_right hQ1_dvd _)
      have hterm2 : geomPoly N ∣ C ((B₂ ^ e : ℕ) : ℤ) * (C v * h) - sh₂ * Q₂ := by
        have hdecomp : C ((B₂ ^ e : ℕ) : ℤ) * (C v * h) - sh₂ * Q₂ =
            C ((B₂ ^ e : ℕ) : ℤ) * (C v * h - sh₂) -
            sh₂ * (Q₂ - C ((B₂ ^ e : ℕ) : ℤ)) := by ring
        rw [hdecomp]
        exact dvd_sub (dvd_mul_of_dvd_right hc2 _) (dvd_mul_of_dvd_right hQ2_dvd _)
      have hcomb : C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) + C ((B₂ ^ e : ℕ) : ℤ) * (C v * h) = h := by
        have h1 : C ((B₁ ^ e : ℕ) : ℤ) * C u + C ((B₂ ^ e : ℕ) : ℤ) * C v = 1 := by
          rw [← map_mul, ← map_mul, ← map_add, ← hbez, map_one]
        calc C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) + C ((B₂ ^ e : ℕ) : ℤ) * (C v * h)
            = (C ((B₁ ^ e : ℕ) : ℤ) * C u + C ((B₂ ^ e : ℕ) : ℤ) * C v) * h := by ring
          _ = 1 * h := by rw [h1]
          _ = h := one_mul h
      have hsum := dvd_add hterm1 hterm2
      convert hsum using 1
      calc h - sh₁ * Q₁ - sh₂ * Q₂
          = (C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) + C ((B₂ ^ e : ℕ) : ℤ) * (C v * h)) -
            sh₁ * Q₁ - sh₂ * Q₂ := by rw [hcomb]
        _ = (C ((B₁ ^ e : ℕ) : ℤ) * (C u * h) - sh₁ * Q₁) +
            (C ((B₂ ^ e : ℕ) : ℤ) * (C v * h) - sh₂ * Q₂) := by ring
    rw [hdiff_s2, pow_succ]
    exact mul_dvd_mul_left _ hrem_dvd

private lemma monic_dvd_of_map_complex_dvd {p q : Polynomial ℤ} (hp : p.Monic)
    (hmap : p.map (Int.castRingHom ℂ) ∣ q.map (Int.castRingHom ℂ)) : p ∣ q := by
  have hdiv := Polynomial.modByMonic_add_div q p
  set r := q %ₘ p
  set s := q /ₘ p
  have hr_dvd : p.map (Int.castRingHom ℂ) ∣ r.map (Int.castRingHom ℂ) := by
    have hq_map : q.map (Int.castRingHom ℂ) =
        r.map (Int.castRingHom ℂ) + p.map (Int.castRingHom ℂ) * s.map (Int.castRingHom ℂ) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℂ)) hdiv
      simpa [Polynomial.map_add, Polynomial.map_mul] using this.symm
    rw [hq_map] at hmap
    have := dvd_sub hmap (dvd_mul_right (p.map (Int.castRingHom ℂ)) (s.map (Int.castRingHom ℂ)))
    simpa using this
  have hr0 : r = 0 := by
    by_contra hrne
    have hr_map_ne : r.map (Int.castRingHom ℂ) ≠ 0 := by
      intro h0
      exact hrne ((Polynomial.map_eq_zero_iff (Int.cast_injective)).mp h0)
    have hdeg_le : (p.map (Int.castRingHom ℂ)).natDegree ≤ (r.map (Int.castRingHom ℂ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hr_dvd hr_map_ne
    have hdeg_p : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have hdeg_r : (r.map (Int.castRingHom ℂ)).natDegree = r.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [hdeg_p, hdeg_r] at hdeg_le
    by_cases hp0 : p.natDegree = 0
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hp0
      have : r = 0 := by simp [r, hp1]
      exact hrne this
    · have hlt : r.natDegree < p.natDegree := Polynomial.natDegree_modByMonic_lt q hp (by
        intro hp1
        rw [hp1] at hp0
        simp at hp0)
      omega
  refine ⟨s, ?_⟩
  rw [← hdiv, hr0, zero_add]

end OMA_mo_50022_H1_Helper

open OMA_mo_50022_H1_Helper in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro p hlc hroots
  have hmain_monic : ∀ q : Polynomial ℤ, q.Monic →
      (∀ z : ℂ, q.eval₂ (Int.castRingHom ℂ) z = 0 → z ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ z ^ n = 1) →
      ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ q ∣ 1 - ∑ i ∈ s, (X : Polynomial ℤ) ^ i := by
    intro q hq hqroots
    let qC : Polynomial ℂ := q.map (Int.castRingHom ℂ)
    have hqC_monic : qC.Monic := hq.map (Int.castRingHom ℂ)
    have hqC_ne : qC ≠ 0 := hqC_monic.ne_zero
    let R : Multiset ℂ := qC.roots
    have hroots_eq : ∀ z ∈ R, z ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
      intro z hz
      have heval : qC.eval z = 0 := (Polynomial.mem_roots hqC_ne).mp hz
      rw [Polynomial.eval_map] at heval
      exact hqroots z heval
    let ord : ℂ → ℕ := fun z =>
      if hz : z ∈ R then (hroots_eq z hz).2.choose else 1
    have hord_pos : ∀ z : ℂ, 0 < ord z := by
      intro z
      dsimp only [ord]
      split_ifs with hz
      · exact (hroots_eq z hz).2.choose_spec.1
      · omega
    have hord_pow : ∀ z ∈ R, z ^ ord z = 1 := by
      intro z hz
      simp only [ord, hz, ↓reduceDIte]
      exact (hroots_eq z hz).2.choose_spec.2
    let L : ℕ := R.toFinset.lcm ord
    have hL_pos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [Finset.lcm_eq_zero_iff] at hL0
      rcases hL0 with ⟨z, _, hz0⟩
      have := hord_pos z
      omega
    let N : ℕ := 2 * L
    have hN : 2 ≤ N := by omega
    have hfactor_dvd : ∀ z ∈ R, X - C z ∣ (geomPoly N).map (Int.castRingHom ℂ) := by
      intro z hz
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
      have hz_ne1 : z ≠ 1 := (hroots_eq z hz).1
      have hord_dvd_N : ord z ∣ N :=
        dvd_mul_of_dvd_right (Finset.dvd_lcm (Multiset.mem_toFinset.mpr hz)) 2
      rcases hord_dvd_N with ⟨t, ht⟩
      have hzN : z ^ N = 1 := by
        rw [ht, pow_mul, hord_pow z hz, one_pow]
      have hmul : (geomPoly N).eval₂ (Int.castRingHom ℂ) z * (z - 1) = 0 := by
        have h1 := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) z) (geomPoly_mul_X_sub_one N)
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_one, Polynomial.eval₂_X_pow] at h1
        rw [h1, hzN, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne1)
    have hqC_prod : qC = (R.map (fun z => X - C z)).prod := by
      have hsplits : qC.Splits := IsAlgClosed.splits qC
      have hcard : qC.roots.card = qC.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
      exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqC_monic hcard).symm
    have hqC_dvd : qC ∣ ((geomPoly N) ^ R.card).map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_pow, hqC_prod]
      have hprod_dvd : ∀ m : Multiset ℂ, (∀ z ∈ m, X - C z ∣ (geomPoly N).map (Int.castRingHom ℂ)) →
          (m.map (fun z => X - C z)).prod ∣ ((geomPoly N).map (Int.castRingHom ℂ)) ^ m.card := by
        intro m
        induction m using Multiset.induction_on with
        | empty =>
          intro _; simp
        | cons z m ihm =>
          intro hm
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          exact mul_dvd_mul (hm z (Multiset.mem_cons_self z m))
            (ihm fun w hw => hm w (Multiset.mem_cons_of_mem hw))
      exact hprod_dvd R hfactor_dvd
    have hq_dvd_geom : q ∣ (geomPoly N) ^ R.card := monic_dvd_of_map_complex_dvd hq hqC_dvd
    obtain ⟨s, hs_ne, hs_0, hgeom_dvd⟩ := exists_witness_geomPoly_pow hN R.card
    exact ⟨s, hs_ne, hs_0, hq_dvd_geom.trans hgeom_dvd⟩
  rcases hlc with h1 | hm1
  · exact hmain_monic p h1 hroots
  · have hneg_monic : (-p).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1]
      norm_num
    have hneg_roots : ∀ z : ℂ, (-p).eval₂ (Int.castRingHom ℂ) z = 0 →
        z ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
      intro z hz
      rw [Polynomial.eval₂_neg, neg_eq_zero] at hz
      exact hroots z hz
    obtain ⟨s, hs_ne, hs_0, hdvd⟩ := hmain_monic (-p) hneg_monic hneg_roots
    exact ⟨s, hs_ne, hs_0, neg_dvd.mp hdvd⟩
