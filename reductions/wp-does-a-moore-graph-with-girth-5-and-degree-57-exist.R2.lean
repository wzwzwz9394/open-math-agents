import OMAStatements.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist

/-!
# The degree 57 Moore graph as a natural Gram equation

Source: https://en.wikipedia.org/wiki/Moore_graph (statement by @ihateSAS).
In contrast to the spectral characterization in R1, the unknown is a
natural array with bounded row energy, tested modulo 64. The Gram equation itself forces
symmetry. A positive diagonal would isolate its row, requiring n²+n = 57.
An entry above one would be alone in its row, requiring n² = 57.
Hence every solution gives the required graph on the very same indices.
The off-diagonal sum plus entry is at most 57+7 = 64. Since it is
1 modulo 64, it is exactly 1. Existence of the array remains open.
-/

namespace OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2
open OMA.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist Finset

private theorem recover (A : Fin 3250 → Fin 3250 → ℕ)
    (eqn : ∀ i j, (∑ k, A i k * A j k) + A i j = if i = j then 57 else 1) :
    (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∑ j, A i j = 57) := by
  have symmA (i j) : A i j = A j i := by
    by_cases hij : i = j
    · subst j; rfl
    have h := eqn j i
    rw [show (∑ k, A j k * A i k) = ∑ k, A i k * A j k from
      sum_congr rfl fun k _ => Nat.mul_comm _ _, if_neg (Ne.symm hij)] at h
    have e := eqn i j
    rw [if_neg hij] at e
    exact Nat.add_left_cancel (e.trans h.symm)
  have bound (i j k) (hne : i ≠ j) : A i k * A j k + A i j ≤ 1 := by
    have h := eqn i j
    rw [if_neg hne] at h
    apply le_trans _ h.le
    exact Nat.add_le_add_right (single_le_sum (f := fun l => A i l * A j l)
      (fun _ _ => Nat.zero_le _) (mem_univ k)) _
  have single (i j) (hz : ∀ k, k ≠ j → A i k = 0) :
      A i j * A i j + A i i = 57 := by
    have h := eqn i i
    rw [if_pos rfl, sum_eq_single_of_mem (f := fun k => A i k * A i k) j (mem_univ j)
      (fun k _ hk => by rw [hz k hk, zero_mul])] at h
    exact h
  have diag (i) : A i i = 0 := by
    by_contra h
    have e := single i i (by
      intro k hk
      have b := bound i k i (Ne.symm hk)
      rw [symmA k i] at b
      by_contra hc
      have p := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero hc)
      omega)
    rcases le_or_gt (A i i) 7 with h₁ | h₁
    · have := Nat.mul_le_mul h₁ h₁
      omega
    · have := Nat.mul_le_mul (show 8 ≤ A i i by omega) (show 8 ≤ A i i by omega)
      omega
  have bits (i j) : A i j = 0 ∨ A i j = 1 := by
    by_contra h
    have big : 2 ≤ A i j := by omega
    have e := single i j (by
      intro k hk
      have b := bound j k i (Ne.symm hk)
      rw [symmA j i, symmA k i] at b
      by_contra hc
      have := Nat.mul_le_mul big (show 1 ≤ A i k by omega)
      omega)
    rw [diag i] at e
    rcases le_or_gt (A i j) 7 with h₁ | h₁
    · have := Nat.mul_le_mul h₁ h₁
      omega
    · have := Nat.mul_le_mul (show 8 ≤ A i j by omega) (show 8 ≤ A i j by omega)
      omega
  refine ⟨symmA, diag, bits, ?_⟩
  intro i
  have e := eqn i i
  rw [if_pos rfl, diag i, add_zero] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro j _
  rcases bits i j with h | h <;> simp [h]

private theorem build
    (A : Fin 3250 → Fin 3250 → ℕ)
    (hsym : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (row : ∀ i, ∑ j, A i j = 57)
    (eqn : ∀ i j,
      (∑ k, A i k * A j k) + A i j = if i = j then 57 else 1) :
    ∃ G : SimpleGraph (Fin 3250), DegreeIs G 57 ∧ TriangleFree G ∧ SquareFree G := by
  classical
  let G : SimpleGraph (Fin 3250) :=
    { Adj := fun i j => A i j = 1
      symm := by
        constructor
        intro i j hij
        exact (hsym j i).trans hij
      loopless := by
        constructor
        intro i hi
        change A i i = 1 at hi
        rw [hdiag i] at hi
        omega }
  have hAdj {i j : Fin 3250} : G.Adj i j ↔ A i j = 1 := Iff.rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · unfold DegreeIs
    intro i
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Eq.trans ?_ (row i)
    apply Finset.sum_congr rfl
    intro j _
    rcases h01 i j with hij | hij <;> simp [hAdj, hij]
  · unfold TriangleFree
    intro a b c h
    obtain ⟨hab, hbc, hca⟩ := h
    have hab' := hAdj.mp hab
    have hbc' := hAdj.mp hbc
    have hac' : A a c = 1 := (hsym a c).trans (hAdj.mp hca)
    have hne : a ≠ b := by
      intro he
      subst b
      rw [hdiag a] at hab'
      omega
    have hlo : A a c * A b c ≤ ∑ k, A a k * A b k :=
      Finset.single_le_sum (f := fun k => A a k * A b k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    rw [hac', hbc', one_mul] at hlo
    have hup := eqn a b
    rw [if_neg hne, hab'] at hup
    omega
  · unfold SquareFree
    intro a b c d hab hbc hcd hda hne
    obtain ⟨hac, hbd⟩ := hne
    have hab' := hAdj.mp hab
    have hcb' : A c b = 1 := (hsym c b).trans (hAdj.mp hbc)
    have hcd' := hAdj.mp hcd
    have had' : A a d = 1 := (hsym a d).trans (hAdj.mp hda)
    have hlo : 2 ≤ ∑ k, A a k * A c k := by
      have hs := Finset.sum_le_sum_of_subset (f := fun k => A a k * A c k)
        (Finset.subset_univ ({b, d} : Finset (Fin 3250)))
      simpa only [Finset.sum_pair hbd, hab', hcb', hcd', had', one_mul] using hs
    have hup := eqn a c
    rw [if_neg hac] at hup
    omega

/-- Bounded rows and six-bit congruences, without symmetry or Boolean constraints. -/
def H1 : Prop :=
  ∃ A : Fin 3250 → Fin 3250 → ℕ,
    (∀ i, (∑ k, A i k * A i k) + A i i ≤ 57) ∧
    ∀ i j, ((∑ k, A i k * A j k) + A i j) % 64 = if i = j then 57 else 1

/-- Discrete inner-product bound for any pair of short rows. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (x y : Fin n → ℕ),
    (∑ k, x k * x k) ≤ d → (∑ k, y k * y k) ≤ d → (∑ k, x k * y k) ≤ d

theorem main : H1 → H2 → type_of% @OMA.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist.main := by
  rintro ⟨A, short, residues⟩ inner
  have sq (i) : (∑ k, A i k * A i k) ≤ 57 :=
    le_trans (Nat.le_add_right _ _) (short i)
  have eqn (i j) : (∑ k, A i k * A j k) + A i j = if i = j then 57 else 1 := by
    have e := residues i j
    by_cases h : i = j
    · subst j
      rw [Nat.mod_eq_of_lt (show (∑ k, A i k * A i k) + A i i < 64 from
        lt_of_le_of_lt (short i) (by decide))] at e
      exact e
    rw [if_neg h] at e ⊢
    have prod := inner 3250 57 (A i) (A j) (sq i) (sq j)
    have entry : A i j * A i j ≤ 57 :=
      le_trans (single_le_sum (f := fun k => A i k * A i k)
        (fun _ _ => Nat.zero_le _) (mem_univ j)) (sq i)
    have small : A i j ≤ 7 := by
      by_contra hc
      have := Nat.mul_le_mul (show 8 ≤ A i j by omega) (show 8 ≤ A i j by omega)
      omega
    omega
  obtain ⟨s, d, b, r⟩ := recover A eqn
  exact build A s d b r eqn

end OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2
