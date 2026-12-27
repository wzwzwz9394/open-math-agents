import OMAStatements.S_oeis_a376354
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a376354

-- Extra leading places have no effect on the remainder.
lemma high (n k : ℕ) (h : Nat.sqrt (2*n) ≤ k) : descend n (k+1) = digit n := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [descend,Nat.mod_eq_of_lt _,ih]
    have := Nat.lt_succ_sqrt (2*n)
    unfold triangular
    have : 2*n+2 ≤ (k+2)*(k+2+1) := by nlinarith
    omega

lemma dz (k : ℕ) : descend 0 (k+1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [descend,Nat.zero_mod] using ih

lemma ds (n k : ℕ) : descend (n+1) (k+1) = 0 ∨ descend (n+1) (k+1) = descend n (k+1)+1 := by
  induction k generalizing n with
  | zero => exact .inr rfl
  | succ k ih =>
    simp only [descend,← Nat.mod_add_mod n (triangular (k+2)) 1]
    have h : 0 < triangular (k+2) := by
      unfold triangular
      have : 2 ≤ (k+2)*(k+2+1) := by nlinarith
      omega
    have := Nat.mod_lt n h
    by_cases g : n % triangular (k+2)+1 < triangular (k+2)
    · rw [Nat.mod_eq_of_lt g]; exact ih _
    · rw [show n % triangular (k+2)+1 = triangular (k+2) by omega,Nat.mod_self,dz]
      exact .inl rfl

lemma db (n k : ℕ) : descend n (k + 2) ≤ 2 := by
  induction k generalizing n with | zero => change n % 3 ≤ 2; omega | succ k ih => exact ih _

theorem OMA.solution : type_of% @OMA.S_oeis_a376354.main := by
  ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨a, b, ⟨_, ha, _, _, bt⟩, rfl⟩
    have : b ≤ a+3 := by
      by_contra! h
      let k := 2*(a+3)+1
      have D (i : ℕ) (hi : i ≤ a+3) : digit i = descend i (k+1) :=
        (high _ _ (le_trans (Nat.sqrt_le_self _) (by unfold k; omega))).symm
      have S (i : ℕ) (lo : a ≤ i) (hi : i < a+3) : digit (i+1) = digit i+1 := by
        have q := ds i k
        rw [← D _ (by omega),← D _ (by omega)] at q
        exact q.resolve_left (bt _ (Finset.mem_Ioo.mpr (by omega)))
      have p : digit (a+3) ≤ 2 := by rw [D _ le_rfl]; exact db _ _
      change digit (a+1+1+1) ≤ 2 at p
      simp (disch := omega) only [S] at p
      omega
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨9, 10, by unfold Consecutive; decide +kernel, rfl⟩
    · exact ⟨13, 15, by unfold Consecutive; decide +kernel, rfl⟩
    · exact ⟨3, 6, by unfold Consecutive; decide +kernel, rfl⟩
