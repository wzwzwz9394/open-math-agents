import OMAReductions.R_binary_xrays_of_permutations_score_sequences_R1

/-!
A proper prefix whose sum is its lower bound splits a score vector into
two smaller score vectors. Shift the right block down by twice the cut
index. Block sums of witness permutations then realize the original
vector. Thus the conjecture reduces to vectors with all proper prefixSum
inequalities strict.

In particular, all vectors whose successive tight prefixes are at most
four places apart have binary X-ray realizations.
-/

namespace OMA.R_binary_xrays_of_permutations_score_sequences_R1_H2_R1

open OMA.S_binary_xrays_of_permutations_score_sequences
open OMA.R_binary_xrays_of_permutations_score_sequences_R1
  (binary_of_inj card_filter_lt small)

private def prefixSum {n : ℕ} (x : Fin n → ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), x i

private def leftPart {k m : ℕ} (x : Fin (k + m) → ℤ) (i : Fin k) : ℤ :=
  x (i.castAdd m)

private def rightPart {k m : ℕ} (x : Fin (k + m) → ℤ) (i : Fin m) : ℤ :=
  x (i.natAdd k) - 2 * (k : ℤ)

private def Realizable {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w)

private theorem prefix_total {n : ℕ} (x : Fin n → ℤ) :
    prefixSum x n = ∑ i, x i := by
  simp [prefixSum, Fin.is_lt]

private theorem prefix_left {k m t : ℕ} (x : Fin (k + m) → ℤ) (ht : t ≤ k) :
    prefixSum x t = prefixSum (leftPart x) t := by
  unfold prefixSum leftPart
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have hright (j : Fin m) : ¬ k + j.val < t := by omega
  simp [hright]

private theorem prefix_right {k m t : ℕ} (x : Fin (k + m) → ℤ) (ht : t ≤ m) :
    prefixSum x (k + t) =
      (∑ i, leftPart x i) + prefixSum (rightPart x) t + 2 * (k : ℤ) * (t : ℤ) := by
  have hsum : prefixSum x (k + t) =
      (∑ i, leftPart x i) + prefixSum (fun j : Fin m => x (j.natAdd k)) t := by
    unfold prefixSum leftPart
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
    have hleft (i : Fin k) : i.val < k + t := by
      have := i.isLt
      omega
    simp [hleft]
  have hshift : prefixSum (rightPart x) t =
      prefixSum (fun j : Fin m => x (j.natAdd k)) t - (t : ℤ) * (2 * (k : ℤ)) := by
    unfold prefixSum rightPart
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt ht]
    simp
  rw [hshift, hsum]
  ring

/-- At a tight prefix, the two smaller blocks satisfy all their lattice inequalities. -/
private theorem split_lattice {k m : ℕ} {x : Fin (k + m) → ℤ}
    (hx : x ∈ latticePoints (k + m)) (hk : prefixSum x k = (k : ℤ) ^ 2) :
    leftPart x ∈ latticePoints k ∧ rightPart x ∈ latticePoints m := by
  obtain ⟨hpartial, htotal, hadj⟩ := hx
  have hleft : (∑ i, leftPart x i) = (k : ℤ) ^ 2 := by
    rw [← prefix_total, ← prefix_left x le_rfl]
    exact hk
  constructor
  · refine ⟨?_, hleft, ?_⟩
    · intro t ht htk
      change (t : ℤ) ^ 2 ≤ prefixSum (leftPart x) t
      rw [← prefix_left x htk]
      exact hpartial t ht (by omega)
    · intro i j hij
      exact hadj (i.castAdd m) (j.castAdd m) hij
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht htm
      have hb : ((k + t : ℕ) : ℤ) ^ 2 ≤ prefixSum x (k + t) :=
        hpartial (k + t) (by omega) (by omega)
      rw [prefix_right x htm, hleft] at hb
      push_cast at hb
      change (t : ℤ) ^ 2 ≤ prefixSum (rightPart x) t
      nlinarith only [hb]
    · have he := prefix_right x (t := m) le_rfl
      rw [prefix_total, htotal, hleft, prefix_total] at he
      push_cast at he
      nlinarith only [he]
    · intro i j hij
      have h := hadj (i.natAdd k) (j.natAdd k) (by
        simp only [Fin.val_natAdd] at *
        omega)
      dsimp [rightPart]
      linarith only [h]

private def blockPerm {k m : ℕ} (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr a b)).trans finSumFinEquiv

private theorem blockPerm_left {k m : ℕ} (a : Equiv.Perm (Fin k))
    (b : Equiv.Perm (Fin m)) (i : Fin k) :
    blockPerm a b (i.castAdd m) = (a i).castAdd m := by
  simp [blockPerm]

private theorem blockPerm_right {k m : ℕ} (a : Equiv.Perm (Fin k))
    (b : Equiv.Perm (Fin m)) (i : Fin m) :
    blockPerm a b (i.natAdd k) = (b i).natAdd k := by
  simp [blockPerm]

private theorem shifted_block_left {k m : ℕ} (a : Equiv.Perm (Fin k))
    (b : Equiv.Perm (Fin m)) (i : Fin k) :
    shiftedSeq (blockPerm a b) (i.castAdd m) = shiftedSeq a i := by
  simp [shiftedSeq, blockPerm_left]

private theorem shifted_block_right {k m : ℕ} (a : Equiv.Perm (Fin k))
    (b : Equiv.Perm (Fin m)) (i : Fin m) :
    shiftedSeq (blockPerm a b) (i.natAdd k) = shiftedSeq b i + 2 * (k : ℤ) := by
  simp only [shiftedSeq, blockPerm_right, Fin.val_natAdd, Nat.cast_add]
  ring

private theorem strict_of_mem {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ latticePoints n) :
    StrictMono x := by
  cases n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := hx.2.2 i.castSucc i.succ rfl
    omega

/-- Combine the witness permutations for the two blocks. -/
private theorem glue {k m : ℕ} {x : Fin (k + m) → ℤ} (hx : x ∈ latticePoints (k + m))
    (hl : Realizable (leftPart x)) (hr : Realizable (rightPart x)) : Realizable x := by
  obtain ⟨a, _, _, σl, hσl⟩ := hl
  obtain ⟨b, _, _, σr, hσr⟩ := hr
  let w := blockPerm a b
  let σ := blockPerm σl σr
  have hσ (i : Fin (k + m)) : x i = shiftedSeq w (σ i) := by
    refine Fin.addCases (motive := fun j => x j = shiftedSeq w (σ j)) ?_ ?_ i
    · intro j
      simpa only [w, σ, blockPerm_left, shifted_block_left, leftPart] using hσl j
    · intro j
      simp only [w, σ, blockPerm_right, shifted_block_right]
      have h := hσr j
      unfold rightPart at h
      omega
  have hmono := strict_of_mem hx
  refine ⟨w, binary_of_inj ?_, hmono.monotone, σ, hσ⟩
  intro i j he
  apply σ.symm.injective
  apply hmono.injective
  simpa only [hσ (σ.symm i), hσ (σ.symm j), σ.apply_symm_apply] using he

/-- All score vectors with gaps of length at most four between tight prefixes
have binary X-ray realizations, in every dimension. -/
theorem of_short_blocks (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℤ)
    (hx : x ∈ latticePoints n)
    (cuts : ∀ t : ℕ, t < n → ∃ u : ℕ, t < u ∧ u ≤ t + 4 ∧ u ≤ n ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < u), x i) = (u : ℤ) ^ 2) :
    ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 4
    · exact small n hn hsmall x hx
    obtain ⟨k, hk, hk4, hkn, hcut⟩ := cuts 0 (by omega)
    change prefixSum x k = (k : ℤ) ^ 2 at hcut
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    obtain ⟨hl, hr⟩ := split_lattice hx hcut
    refine glue hx (small k (by omega) (by omega) _ hl) (ih m (by omega) (by omega) _ hr ?_)
    intro t htm
    obtain ⟨u, htu, hut, hun, hcu⟩ := cuts (k + t) (by omega)
    change prefixSum x u = (u : ℤ) ^ 2 at hcu
    let v := u - k
    have huv : u = k + v := by dsimp [v]; omega
    refine ⟨v, by dsimp [v]; omega, by dsimp [v]; omega, by dsimp [v]; omega, ?_⟩
    have hleft : (∑ i, leftPart x i) = (k : ℤ) ^ 2 := by
      rw [← prefix_total, ← prefix_left x le_rfl, hcut]
    rw [huv, prefix_right x (show v ≤ m by dsimp [v]; omega), hleft] at hcu
    push_cast at hcu
    change prefixSum (rightPart x) v = (v : ℤ) ^ 2
    nlinarith only [hcu]

/-- The strict-prefix cases from five to twelve vertices. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 12 → ∀ x ∈ latticePoints n,
    (∀ t : ℕ, 1 ≤ t → t < n → (t : ℤ) ^ 2 < prefixSum x t) → Realizable x

/-- The strict-prefix cases from thirteen vertices onward. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ x ∈ latticePoints n,
    (∀ t : ℕ, 1 ≤ t → t < n → (t : ℤ) ^ 2 < prefixSum x t) → Realizable x

theorem main : H1 → H2 → OMA.R_binary_xrays_of_permutations_score_sequences_R1.H2 := by
  intro h1 h2
  have surj : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ latticePoints n, Realizable x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x hx
      by_cases hs : ∀ t : ℕ, 1 ≤ t → t < n → (t : ℤ) ^ 2 < prefixSum x t
      · by_cases hsmall : n ≤ 4
        · exact small n hn hsmall x hx
        by_cases hfinite : n ≤ 12
        · exact h1 n (by omega) hfinite x hx hs
        · exact h2 n (by omega) x hx hs
      · push Not at hs
        obtain ⟨k, hk, hkn, hle⟩ := hs
        have hcut : prefixSum x k = (k : ℤ) ^ 2 := le_antisymm hle (hx.1 k hk hkn.le)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
        obtain ⟨hl, hr⟩ := split_lattice hx hcut
        exact glue hx (ih k (by omega) hk _ hl) (ih m (by omega) (by omega) _ hr)
  intro n hn x hx
  exact surj n (by omega) x hx

end OMA.R_binary_xrays_of_permutations_score_sequences_R1_H2_R1
