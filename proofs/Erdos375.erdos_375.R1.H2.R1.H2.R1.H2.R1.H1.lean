import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred

namespace GrimmBound375

open Finset

-- The offset of a prime after n caps the length of any composite run.
def offset (n : ℕ) : ℕ :=
  ((List.range 14).find? fun j => decide (2 ≤ n+j+1) && (n+j+1).minFac == n+j+1).getD 0

def supported (n d : ℕ) : Finset ℕ :=
  (range d).filter fun j => (n+j+1).primeFactors ⊆ range d

-- For any run long enough to admit four distinct primes below its
-- length, even allowing every such prime supports at most four entries.
def good (n d : ℕ) : Prop :=
  (2 ≤ n+d+1 ∧ (n+d+1).minFac = n+d+1) ∧ (d < 8 ∨ (supported n d).card ≤ 4)

instance (n d : ℕ) : Decidable (good n d) := by
  unfold good
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem checked : (List.range 302).all (fun n =>
    decide (good n (offset n))) = true := by
  decide +kernel

theorem bound (n : ℕ) (hn : n ≤ 301) :
    good n (offset n) :=
  of_decide_eq_true (List.all_eq_true.mp checked n (List.mem_range.mpr (by omega)))

end GrimmBound375

open Finset GrimmBound375

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn k _ _ hcomp a D had P hc hP _ _
  obtain ⟨hp, hsize⟩ := GrimmBound375.bound n hn
  have hk : k ≤ offset n := Nat.le_of_not_gt fun h => hcomp _ h (Nat.prime_def_minFac.mpr hp)
  have hlo : 8 ≤ offset n := by
    by_contra h
    have sub : P ⊆ (range 7).filter Nat.Prime := by
      intro p hmem
      obtain ⟨hp', hpd⟩ := hP p hmem
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp'⟩
    have sm : ((range 7).filter Nat.Prime).card ≤ 3 := by decide
    exact Nat.not_lt_of_ge ((card_le_card sub).trans sm) hc
  have hcard := hsize.resolve_left (Nat.not_lt_of_ge hlo)
  refine Nat.le_trans (card_le_card ?_) (Nat.le_trans hcard hc)
  intro j hj
  obtain ⟨hj, hs⟩ := mem_filter.mp hj
  have hja := (mem_Icc.mp hj).2
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro p h
  have hpd := (hP p (hs h)).2
  exact mem_range.mpr (by omega)
