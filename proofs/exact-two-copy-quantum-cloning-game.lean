import OMAStatements.S_exact_two_copy_quantum_cloning_game

open OMA.S_exact_two_copy_quantum_cloning_game Matrix
open scoped Matrix ComplexOrder

namespace OMAPf

/-- Unnormalized amplitude of one copy, indexed by (r, a, b). -/
def cn (r a b : Fin 2) : ℕ :=
  if r = 0 then (if a = 0 ∧ b = 0 then 2 else 0) else (if a = b then 0 else 1)

def wn (i : Idx 1 1) : ℕ := cn i.1.1 i.2.1.1 i.2.2.1 * cn i.1.2 i.2.1.2.1 i.2.2.2.1

noncomputable def w (i : Idx 1 1) : ℂ := (wn i : ℂ) / 6

lemma w_star (i : Idx 1 1) : star (w i) = w i := by
  unfold w
  rw [star_div₀, star_natCast, star_ofNat]

def pn (x : Fin 2 × Fin 2) (i k : Idx 1 1) : ℕ :=
  (if refBit 0 i = playedBit x 0 i ∧ refBit 0 k = playedBit x 0 k then 1 else 0) *
    (if refBit 1 i = playedBit x 1 i ∧ refBit 1 k = playedBit x 1 k then 1 else 0) *
    (if (idleBit x 0 i = idleBit x 0 k ∧ idleBit x 1 i = idleBit x 1 k) ∧
      i.2.1.2.2 = k.2.1.2.2 ∧ i.2.2.2.2 = k.2.2.2.2 then 1 else 0)

lemma projP_eq (x : Fin 2 × Fin 2) (i k : Idx 1 1) :
    (projP x : Matrix (Idx 1 1) (Idx 1 1) ℂ) i k = (pn x i k : ℂ) / 4 := by
  simp only [projP, phiPlus, pn, Fin.prod_univ_two, Fin.forall_fin_two, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> norm_num

def mk (s t : Fin 2 × Fin 2 × Fin 2) : Idx 1 1 :=
  ((s.1, t.1), (s.2.1, t.2.1, 0), (s.2.2, t.2.2, 0))

def p0 : Fin 2 × Fin 2 × Fin 2 := (0, 0, 0)
def p1 : Fin 2 × Fin 2 × Fin 2 := (1, 1, 0)
def p2 : Fin 2 × Fin 2 × Fin 2 := (1, 0, 1)

def S : Finset (Idx 1 1) :=
  {mk p0 p0, mk p0 p1, mk p0 p2, mk p1 p0, mk p1 p1, mk p1 p2, mk p2 p0, mk p2 p1, mk p2 p2}

set_option maxRecDepth 100000 in
lemma hS : ∀ i : Idx 1 1, i ∉ S → wn i = 0 := by
  rintro ⟨⟨r1, r2⟩, ⟨a1, a2, e1⟩, ⟨b1, b2, e2⟩⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases e1 <;>
    fin_cases b1 <;> fin_cases b2 <;> fin_cases e2 <;> decide

lemma sum_supp (f : Idx 1 1 → ℕ) (hf : ∀ i, wn i = 0 → f i = 0) :
    ∑ i, f i = ∑ i ∈ S, f i :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hf i (hS i hi))).symm

set_option maxRecDepth 100000 in
lemma key_S (x : Fin 2 × Fin 2) : ∑ i ∈ S, ∑ k ∈ S, pn x i k * wn k * wn i = 81 := by
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 100000 in
lemma sq_S : ∑ i ∈ S, wn i * wn i = 36 := by
  decide

lemma key_nat (x : Fin 2 × Fin 2) : ∑ i, ∑ k, pn x i k * wn k * wn i = 81 := by
  have h1 : ∀ i, ∑ k, pn x i k * wn k * wn i = ∑ k ∈ S, pn x i k * wn k * wn i := fun i =>
    sum_supp _ (fun k hk => by simp [hk])
  simp only [h1]
  rw [sum_supp (fun i => ∑ k ∈ S, pn x i k * wn k * wn i) (fun i hi => by simp [hi])]
  exact key_S x

lemma sq_nat : ∑ i, wn i * wn i = 36 := by
  rw [sum_supp (fun i => wn i * wn i) (fun i hi => by simp [hi])]
  exact sq_S

lemma respOp_one : respOp (1 : Matrix (Reg 1) (Reg 1) ℂ) (1 : Matrix (Reg 1) (Reg 1) ℂ) = 1 := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  simp only [respOp, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : r = r' <;> by_cases h2 : a = a' <;> by_cases h3 : b = b' <;> simp [h1, h2, h3]

lemma trace_one : (vecMulVec w (star w)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, w_star]
  have h : (∑ i, w i * w i) = ((∑ i, wn i * wn i : ℕ) : ℂ) / 36 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [w]
    ring
  rw [h, sq_nat]
  norm_num

lemma tr_x (x : Fin 2 × Fin 2) :
    ((projP x : Matrix (Idx 1 1) (Idx 1 1) ℂ) * vecMulVec w (star w)).trace = 9 / 16 := by
  have h : ((projP x : Matrix (Idx 1 1) (Idx 1 1) ℂ) * vecMulVec w (star w)).trace =
      ((∑ i, ∑ k, pn x i k * wn k * wn i : ℕ) : ℂ) / 144 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      w_star, projP_eq]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [w]
    ring
  rw [h, key_nat]
  norm_num

end OMAPf

theorem OMA.solution : type_of% @OMA.S_exact_two_copy_quantum_cloning_game.main := by
  refine ⟨1, 1, one_pos, one_pos, vecMulVec OMAPf.w (star OMAPf.w),
    Matrix.posSemidef_vecMulVec_self_star _, OMAPf.trace_one, fun _ => 1, fun _ => 1,
    fun _ => one_mem _, fun _ => one_mem _, ?_⟩
  unfold gameValue
  simp only [OMAPf.respOp_one, conjTranspose_one, Matrix.mul_one, OMAPf.tr_x]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num
