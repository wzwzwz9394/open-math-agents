import OMAStatements.S_oeis_a367052
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace OMA.P_oeis_a367052

open OMA.S_oeis_a367052
open scoped Classical

/-- Build the `{0, 1}`-matrix from a chosen loop vertex `v` and a DAG `R`. -/
noncomputable def Q2 {n : ℕ} (v : Fin n) (R : Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (i = v ∧ j = v) ∨ R i j then 1 else 0

lemma Q5 {n : ℕ} (v : Fin n) (R : Fin n → Fin n → Prop) (i j : Fin n) :
    Q2 v R i j = 0 ∨ Q2 v R i j = 1 := by
  dsimp [Q2]
  split_ifs <;> simp

lemma Q6 {n : ℕ} (hn : 1 ≤ n) (v : Fin n)
    {R : Fin n → Fin n → Prop} (hR : isDAG R) :
    (Q2 v R).charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1) := by
  -- Sort by the number of ancestors, breaking ties by vertex index.
  let depth : Fin n → ℕ := fun u => (Finset.univ.filter (fun x => Relation.TransGen R x u)).card
  have v0 : ∀ {u w : Fin n}, R u w → depth u < depth w := by
    intro u w huw
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · grind
    · intro heq
      have hmem : u ∈ Finset.univ.filter (fun x => Relation.TransGen R x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huw⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact hR u hmem.2
  let b : Fin n → Lex (ℕ × Fin n) := fun u => toLex (depth u, u)
  have v1 : Function.Injective b := fun u w h =>
    congrArg (fun z : Lex (ℕ × Fin n) => (ofLex z).2) h
  have hbt : (Q2 v R).charmatrix.BlockTriangular b := by
    intro i j hji
    have hij : i ≠ j := fun h => by simp_all
    have hnR : ¬ R i j := by
      intro hRij
      exact (not_lt_of_gt hji) (Prod.Lex.left _ _ (v0 hRij))
    have hA0 : Q2 v R i j = 0 := by
      dsimp [Q2]
      grind
    simp [hij, hA0]
  rw [Matrix.charpoly, hbt.det]
  have v12 : ∏ k ∈ Finset.univ.image b,
      ((Q2 v R).charmatrix.toSquareBlock b k).det =
      ∏ u : Fin n, (Polynomial.X - Polynomial.C (Q2 v R u u)) := by
    rw [Finset.prod_image (fun x _ y _ h => v1 h)]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    have : Unique {i : Fin n // b i = b u} :=
      { default := ⟨u, rfl⟩
        uniq := fun ⟨i, hi⟩ => Subtype.ext (v1 hi) }
    rw [Matrix.det_unique]
    have hdef : (default : {i : Fin n // b i = b u}).1 = u :=
      v1 (default : {i : Fin n // b i = b u}).2
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.charmatrix, hdef]
  rw [v12]
  have v5 : ∀ u : Fin n, Q2 v R u u = if u = v then 1 else 0 := by
    intro u
    dsimp [Q2]
    grind
  have v9 := Finset.mul_prod_erase Finset.univ (fun u : Fin n => Polynomial.X - Polynomial.C (Q2 v R u u)) (Finset.mem_univ v)
  rw [← v9, v5 v, if_pos rfl, map_one]
  have v8 : ∏ u ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (Q2 v R u u)) =
      Polynomial.X ^ (n - 1) := by
    have v10 : ∏ u ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (Q2 v R u u)) =
        ∏ _u ∈ Finset.univ.erase v, (Polynomial.X : Polynomial ℚ) := by
      refine Finset.prod_congr rfl (fun u hu => ?_)
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [v5 u, if_neg huv, map_zero, sub_zero]
    rw [v10, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  rw [v8, sub_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hn]

lemma Q3 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hcp : A.charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1)) :
    ∀ k : ℕ, 1 ≤ k → (A ^ k).trace = 1 := by
  have hch : A ^ n = A ^ (n - 1) := by
    have h0 := Matrix.aeval_self_charpoly A
    rw [hcp, map_sub, map_pow, map_pow, Polynomial.aeval_X] at h0
    grind
  have htrA : A.trace = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h := Matrix.trace_eq_neg_charpoly_coeff A
    rw [hcp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at h
    have hne : n - 1 ≠ n := by omega
    simp [hne] at h
    omega
  have annihilates : ∀ t : ℕ, n ≤ t → A ^ t * (A - 1) = 0 := by
    intro t ht
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show n - 1 ≤ t by omega)
    rw [hr, add_comm, pow_add, mul_assoc, mul_sub, ← pow_succ, Nat.sub_add_cancel hn,
      hch, mul_one, sub_self, mul_zero]
  -- Successive positive powers differ by a nilpotent matrix.
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa
  | succ k hk ih =>
    let D := A ^ k * (A - 1)
    have nil : D ^ n = 0 := by
      have hc : Commute (A ^ k) (A - 1) :=
        ((Commute.refl A).sub_right (Commute.one_right A)).pow_left k
      dsimp [D]
      rw [hc.mul_pow, ← pow_mul]
      have eq : (A - 1) ^ n = (A - 1) * (A - 1) ^ (n-1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [eq, ← mul_assoc, annihilates _ (Nat.le_mul_of_pos_left n hk), zero_mul]
    have hlin : IsNilpotent (Matrix.toLin' D) :=
      ⟨n, by rw [← Matrix.toLin'_pow, nil, map_zero]⟩
    have hz : D.trace = 0 := by
      simpa using (LinearMap.isNilpotent_trace_of_isNilpotent hlin).eq_zero
    dsimp [D] at hz
    rw [mul_sub, mul_one, ← pow_succ, Matrix.trace_sub, ih] at hz
    exact sub_eq_zero.mp hz

lemma Q1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) : ∀ k i j, 0 ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih i u) (hnn u j))

lemma Q8 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) (v : Fin n) (hv : A v v = 1) :
    ∀ k, 1 ≤ (A ^ k) v v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc (1 : ℚ) = (1 : ℚ) * 1 := by norm_num
      _ ≤ (A ^ k) v v * A v v := by rw [hv]; linarith
      _ ≤ ∑ u : Fin n, (A ^ k) v u * A u v :=
          Finset.single_le_sum (fun u _ => mul_nonneg (Q1 hnn k v u) (hnn u v)) (Finset.mem_univ v)

lemma Q4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) {R : Fin n → Fin n → Prop}
    (hRA : ∀ i j, R i j → A i j = 1) {u w : Fin n} (h : Relation.TransGen R u w) :
    ∃ k ≥ 1, 1 ≤ (A ^ k) u w := by
  induction h with
  | single hr =>
    exact ⟨1, le_rfl, by rw [pow_one, hRA _ _ hr]⟩
  | tail _ hr ih =>
    obtain ⟨k, hk, hge⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ (A ^ k) u _ * A _ _ := by rw [hRA _ _ hr]; linarith
      _ ≤ ∑ x : Fin n, (A ^ k) u x * A x _ :=
          Finset.single_le_sum (fun x _ => mul_nonneg (Q1 hnn k u x) (hnn x _)) (Finset.mem_univ _)

lemma Q0 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : ∃! v : Fin n, A v v = 1 := by
  have htr1 : A.trace = 1 := by
    have := Q3 hn hA.2 1 le_rfl
    grind
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  have hex : ∃ v : Fin n, A v v = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i : Fin n, A i i = 0 := fun i => (hA.1 i i).resolve_right (hall i)
    have : A.trace = 0 := by simp [Matrix.trace, h0]
    grind
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv, fun u hu => ?_⟩
  by_contra huv
  have hge2 : 2 ≤ A.trace := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin n => A i i) (Finset.mem_univ v)
    have hmem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    have hle := Finset.single_le_sum (fun i _ => hnn i i) hmem
    change (2 : ℚ) ≤ ∑ i : Fin n, A i i
    grind
  linarith

lemma Q7 {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : isDAG (fun i j => i ≠ j ∧ A i j = 1) := by
  intro u hcyc
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  obtain ⟨v, hv, _⟩ := Q0 hn hA
  -- Find a vertex `w ≠ v` on the cycle `hcyc : TransGen R u u`!
  set R : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ A i j = 1
  have v11 : ∃ w : Fin n, w ≠ v ∧ Relation.TransGen R w w := by
    have v13 : ∀ {a b c : Fin n}, Relation.ReflTransGen R a b → R b c → Relation.TransGen R a c := by grind
    by_cases huv : u = v
    · subst huv
      rcases Relation.TransGen.head'_iff.mp hcyc with ⟨w, huw, hwu⟩
      exact ⟨w, huw.1.symm, v13 hwu huw⟩
    · exact ⟨u, huv, hcyc⟩
  obtain ⟨w, hwv, hww⟩ := v11
  obtain ⟨k, hk, hkw⟩ := Q4 hnn (fun _ _ h => h.2) hww
  have hkv : 1 ≤ (A ^ k) v v := Q8 hnn v hv k
  have htr1 : (A ^ k).trace = 1 := Q3 hn hA.2 k hk
  have hge2 : 2 ≤ (A ^ k).trace := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin n => (A ^ k) i i) (Finset.mem_univ v)
    have hmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    have hle := Finset.single_le_sum (fun i _ => Q1 hnn k i i) hmem
    change (2 : ℚ) ≤ ∑ i : Fin n, (A ^ k) i i
    grind
  linarith

lemma prove_a367052 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} =
      n * Nat.card {R : Fin n → Fin n → Prop // isDAG R} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} ≃
      Fin n × {R : Fin n → Fin n → Prop // isDAG R} :=
    { toFun := fun ⟨A, hA⟩ =>
        ⟨(Q0 hn hA).choose, ⟨fun i j => i ≠ j ∧ A i j = 1, Q7 hn hA⟩⟩
      invFun := fun ⟨v, ⟨R, hR⟩⟩ =>
        ⟨Q2 v R, ⟨Q5 v R, Q6 hn v hR⟩⟩
      left_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        ext i j
        have hv := (Q0 hn hA).choose_spec
        dsimp [Q2]
        have := hA.1 i j
        grind
      right_inv := by
        rintro ⟨v, ⟨R, hR⟩⟩
        have hmat : isTargetMatrix (Q2 v R) := ⟨Q5 v R, Q6 hn v hR⟩
        have v14 : (Q0 hn hmat).choose = v := by
          have hv1 : Q2 v R v v = 1 := by dsimp [Q2]; simp
          grind
        refine Prod.ext v14 ?_
        apply Subtype.ext
        ext i j
        dsimp [Q2]
        have hnr : ∀ x, ¬ R x x := fun x h => hR x (Relation.TransGen.single h)
        grind }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.P_oeis_a367052

theorem OMA.solution : type_of% @OMA.S_oeis_a367052.main :=
  OMA.P_oeis_a367052.prove_a367052
