import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1_H2_R1

/-! Simultaneous approximation on a dissociated set containing the anchor. -/

open Finset

private lemma approximateBasis (D : Finset ℤ) (m : ℤ) (mp : 0 < m)
    (B n : ℕ) (bp : 0 < B) (hn : (D.erase m).card ≤ n) :
    ∃ q : ℤ, 0 < q ∧ q ≤ (B : ℤ)^n ∧ ∃ g : ℤ → ℤ, g m = q ∧
      ∀ x ∈ D, |(B : ℤ)*q*x - (B : ℤ)*m*g x| ≤ m - 1 := by
  classical
  let L := B^n
  let r (i : Fin (L+1)) (x : ℤ) := (B : ℤ) * ((i.val : ℤ)*x % m)
  let box (i : Fin (L+1)) (x : ↥(D.erase m)) : Fin B :=
    ⟨(r i x / m).toNat, by
      have h : r i x / m < (B : ℤ) := (Int.ediv_lt_iff_lt_mul mp).2
        (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ mp) (by positivity))
      omega⟩
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right bp hn))
  wlog h : b < a generalizing a b
  · exact this b a ne.symm e.symm (lt_of_le_of_ne (le_of_not_gt h) ne)
  let q := (a.val : ℤ) - b.val
  let g (x : ℤ) := (a.val : ℤ)*x / m - (b.val : ℤ)*x / m
  have gm : g m = q := by simp [g, q, mp.ne']
  have ha : a.val < B^n + 1 := a.isLt
  refine ⟨q, by unfold q; omega, ?_, g, gm, ?_⟩
  · unfold q
    rw [← Nat.cast_pow]
    omega
  intro x hx
  by_cases xm : x = m
  · subst x
    rw [gm, show (B : ℤ)*q*m = B*m*q by ring, sub_self, abs_zero]
    omega
  have eq := congrArg Fin.val (congrFun e ⟨x, mem_erase.mpr ⟨xm,hx⟩⟩)
  change (r a x / m).toNat = (r b x / m).toNat at eq
  have nn (i : Fin (L+1)) : 0 ≤ r i x / m :=
    Int.ediv_nonneg (mul_nonneg (by positivity) (Int.emod_nonneg _ mp.ne')) mp.le
  have he : r a x / m = r b x / m := by have := nn a; have := nn b; omega
  have lo := Int.ediv_mul_le (r a x) mp.ne'
  have hi := Int.lt_ediv_add_one_mul_self (r a x) mp
  rw [he] at lo hi
  have lo' := Int.ediv_mul_le (r b x) mp.ne'
  have hi' := Int.lt_ediv_add_one_mul_self (r b x) mp
  rw [add_mul, one_mul] at hi hi'
  have ident : (B : ℤ)*q*x - B*m*g x = r a x - r b x := by
    unfold q g r
    rw [Int.emod_def, Int.emod_def]
    ring
  rw [ident, abs_le]
  constructor <;> omega

private lemma sumError (A C E : ℤ) (g : ℤ → ℤ) (S : Finset ℤ)
    (h : ∀ x ∈ S, |A*x - C*g x| ≤ E) :
    |A*S.sum id - C*S.sum g| ≤ S.card * E := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (by simp))

private lemma diffError (A C E : ℤ) (g : ℤ → ℤ) (S T : Finset ℤ)
    (hs : ∀ x ∈ S, |A*x - C*g x| ≤ E) (ht : ∀ x ∈ T, |A*x - C*g x| ≤ E) :
    |A*(S.sum id - T.sum id) - C*(S.sum g - T.sum g)| ≤
      ((S.card : ℤ) + T.card) * E := by
  rw [show A*(S.sum id - T.sum id) - C*(S.sum g - T.sum g) =
    (A*S.sum id - C*S.sum g) - (A*T.sum id - C*T.sum g) by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add (sumError A C E g S hs) (sumError A C E g T ht))

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1.H1 := by
  classical
  intro k hk O ho hd m hm top
  have mp := (ho m hm).1
  obtain ⟨D, hD⟩ :=
    (O.powerset.filter fun D : Finset ℤ ↦ m ∈ D ∧ AddDissociated (D : Set ℤ)).exists_maximal
      ⟨{m}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hm), by simp [mp.ne']⟩⟩
  simp only [mem_filter, mem_powerset] at hD
  have dc : D.card ≤ k := by
    by_contra! lt
    obtain ⟨T, ht, tc⟩ := exists_subset_card_eq lt
    exact hd T (ht.trans hD.1.1) tc (AddDissociated.subset (coe_subset.mpr ht) hD.1.2.2)
  let B := k*(k+1)
  have bp : 0 < B := Nat.mul_pos (by omega) (by omega)
  obtain ⟨q, qp, qb, g, gm, err⟩ := approximateBasis D m mp B (k-1) bp
    (by rw [card_erase_of_mem hD.1.2.1]; omega)
  let A := (B : ℤ)*q
  let C := (B : ℤ)*m
  let E := (k : ℤ)*(m-1)
  have extend (x : ℤ) (hx : x ∈ O) : ∃ y : ℤ, (x = m → y = q) ∧ |A*x-C*y| ≤ E := by
    by_cases xd : x ∈ D
    · refine ⟨g x, fun e ↦ e ▸ gm, (err x xd).trans ?_⟩
      exact le_mul_of_one_le_left (by omega) (by omega)
    obtain ⟨t,u,ht,hu,dis,ne,eq⟩ := not_addDissociated_iff_exists_disjoint.1
      (show ¬ AddDissociated (↑(insert x D) : Set ℤ) from fun h ↦
        hD.not_gt ⟨insert_subset_iff.2 ⟨hx,hD.1.1⟩, mem_insert_of_mem hD.1.2.1, h⟩ (ssubset_insert xd))
    have repr : ∃ S T : Finset ℤ, S ⊆ D ∧ T ⊆ D ∧ Disjoint S T ∧ x = S.sum id - T.sum id := by
      by_cases xt : x ∈ t
      · refine ⟨u, t.erase x, (subset_insert_iff_of_notMem (disjoint_left.1 dis xt)).1 hu,
          subset_insert_iff.1 ht, dis.symm.mono_right (erase_subset _ _), ?_⟩
        rw [sum_erase_eq_sub xt]
        change t.sum id = u.sum id at eq
        rw [eq, sub_sub_cancel, id_eq]
      rw [coe_subset, subset_insert_iff_of_notMem xt] at ht
      by_cases xu : x ∈ u
      · refine ⟨t, u.erase x, ht, subset_insert_iff.1 hu,
          dis.mono_right (erase_subset _ _), ?_⟩
        rw [sum_erase_eq_sub xu]
        change t.sum id = u.sum id at eq
        rw [eq, sub_sub_cancel, id_eq]
      rw [coe_subset, subset_insert_iff_of_notMem xu] at hu
      exact (ne (hD.1.2.2 (show (↑t : Set ℤ) ⊆ D from ht)
        (show (↑u : Set ℤ) ⊆ D from hu) eq)).elim
    obtain ⟨S,T,hs,ht',ds,ex⟩ := repr
    have len := (card_le_card (union_subset hs ht')).trans dc
    rw [card_union_of_disjoint ds] at len
    refine ⟨S.sum g - T.sum g, fun e ↦ (xd (e.symm ▸ hD.1.2.1)).elim, ?_⟩
    rw [ex]
    exact (diffError A C (m-1) g S T (fun i hi ↦ err i (hs hi))
      (fun i hi ↦ err i (ht' hi))).trans (mul_le_mul_of_nonneg_right (by omega) (by omega))
  choose! f hf he using extend
  rw [show ((k : ℤ)*(k+1)) = B by simp [B]]
  refine ⟨f, by rwa [hf m hm rfl], by rwa [hf m hm rfl], ?_⟩
  intro P hp N hn _ _ len eq
  have bound := diffError A C E f P N (fun i hi ↦ he i (hp hi)) (fun i hi ↦ he i (hn hi))
  rw [eq, sub_self, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (show 0 < C by
    unfold C; positivity)] at bound
  have ep : 0 ≤ E := mul_nonneg (by positivity) (by omega)
  have small : ((P.card : ℤ) + N.card)*E < C := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (P.card : ℤ) + N.card ≤
      (k : ℤ)+1 by omega) ep) ?_
    unfold E C B
    push_cast
    nlinarith
  by_contra neq
  have one : 1 ≤ |P.sum f - N.sum f| := Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr neq))
  exact (not_le_of_gt (bound.trans_lt small)) (le_mul_of_one_le_right
    (by unfold C; positivity) one)
