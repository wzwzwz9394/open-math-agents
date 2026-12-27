import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph Finset
open scoped Classical

private def holes {n : ℕ} (mask : ℕ) (p : Fin n) : Finset {i : Fin n // i ≠ p} :=
  Finset.univ.filter fun i => mask.testBit ((min p i.1).val * n + (max p i.1).val)

private lemma embed_star {n N mask : ℕ} (p : Fin n) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (hS : S.card + 1 = n) (hind : C.IsIndepSet (S : Set (Fin N)))
    (y : Fin N) (hy : y ∉ S) (hfew : (S.filter (C.Adj y)).card ≤ (holes mask p).card) :
    ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ Cᶜ := by
  let A := {i : Fin n // i ≠ p}
  let e : A ≃ S := Fintype.equivOfCardEq (by
    change Fintype.card {i : Fin n // ¬ i = p} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp; omega)
  let contacts : Finset A := Finset.univ.filter fun i => C.Adj y (e i).1
  have hbound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : A => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨sel, hsel_sub, hsel_card⟩ := Finset.exists_subset_card_eq (hbound.trans hfew)
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq contacts sel hsel_card.symm
  let put : Fin n → Fin N := fun i => if h : i = p then y else (e (perm.symm ⟨i, h⟩)).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hi : i = p <;> by_cases hj : j = p
    · exact hi.trans hj.symm
    · simp only [put, dif_pos hi, dif_neg hj] at hij
      exact (hy (hij ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_pos hj] at hij
      exact (hy (hij.symm ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext hij)))
  have hallow : ∀ k : A, C.Adj y (e (perm.symm k)).1 →
      mask.testBit ((min p k.1).val * n + (max p k.1).val) = true := by
    intro k hk
    have hmc : perm.symm k ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hms : k ∈ sel := hperm ▸ Finset.mem_map.mpr ⟨perm.symm k, hmc, perm.apply_symm_apply k⟩
    exact (Finset.mem_filter.mp (hsel_sub hms)).2
  refine ⟨⟨⟨put, ?_⟩, hinj⟩⟩
  intro i j hij
  refine ⟨hinj.ne hij.1, fun hadj => ?_⟩
  by_cases hi : i = p
  · subst i
    have hj : j ≠ p := hij.1.symm
    simp only [put, dif_pos rfl, dif_neg hj] at hadj
    exact Bool.noConfusion (hij.2.symm.trans (hallow ⟨j, hj⟩ hadj))
  · by_cases hj : j = p
    · subst j
      simp only [put, dif_neg hi, dif_pos rfl] at hadj
      have h1 := hallow ⟨i, hi⟩ hadj.symm
      rw [min_comm, max_comm] at h1
      exact Bool.noConfusion (hij.2.symm.trans h1)
    · simp only [put, dif_neg hi, dif_neg hj] at hadj
      exact hind (e _).2 (e _).2 hadj.ne hadj

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro P maximal safe nonbip v
  by_contra! hlarge
  have h8 : 8 ≤ ((P.neighborSet v).toFinset).card := by
    rw [← Set.ncard_eq_toFinset_card' (P.neighborSet v)]
    omega
  obtain ⟨S, hsub, hS⟩ := Finset.exists_subset_card_eq h8
  have triangleFree := maximal.1
  have indep : P.IsIndepSet (S : Set (Fin 16)) := by
    intro x hx y hy ne adj
    exact P.isIndepSet_neighborSet_of_triangleFree triangleFree v
      (Set.mem_toFinset.mp (hsub hx)) (Set.mem_toFinset.mp (hsub hy)) ne adj
  have contacts (y : Fin 16) (hy : y ∉ S) : 4 < (S.filter (P.Adj y)).card := by
    by_contra! few
    have holeCount : (holes 2251801971660822 (2 : Fin 9)).card = 4 := by decide +kernel
    obtain ⟨copy⟩ := embed_star (mask := 2251801971660822) (2 : Fin 9) P S
      (by omega) indep y hy (few.trans_eq holeCount.symm)
    apply safe
    refine ⟨copy.toEmbedding, fun i j lt bit adj => ?_⟩
    have edge := copy.toHom.map_rel'
      (show i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false from
        ⟨lt.ne, by simpa only [min_eq_left lt.le, max_eq_right lt.le] using bit⟩)
    exact edge.2 adj
  apply nonbip
  refine ⟨(S : Set (Fin 16)), ?_⟩
  intro x y adj
  change x ∈ S ↔ y ∉ S
  refine ⟨fun hx hy => indep hx hy adj.ne adj, fun hy => ?_⟩
  by_contra hx
  have disjoint : Disjoint (S.filter (P.Adj x)) (S.filter (P.Adj y)) :=
    Finset.disjoint_left.mpr fun z hxz hyz =>
      P.isIndepSet_neighborSet_of_triangleFree triangleFree z
        (Finset.mem_filter.mp hxz).2.symm (Finset.mem_filter.mp hyz).2.symm adj.ne adj
  have bound := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset (P.Adj x) S) (Finset.filter_subset (P.Adj y) S))
  rw [Finset.card_union_of_disjoint disjoint, hS] at bound
  have hx' := contacts x hx
  have hy' := contacts y hy
  omega
