import OMAReductions.R_oeis_a317190_R1

-- Reduction oeis-a317190.R1.H1.R1 of step oeis-a317190.R1.H1
-- Credit: @thematthewdunlop-cpu

/-!
Count columns c ≤ x containing v strictly below the main diagonal (r>c),
and denote the result by U v x. No conjectural slope or two-sided
asymptotic formula is required. H2 only asks that U i x exceed U (i+1) x
by at most a sublinear amount. H1 is a finite propagation lemma.

To pass to the triangle r+c ≤ 2t, consider a point of gap d = r-c.
Each earlier occupied column outside the triangle has a larger gap.
Those distinct larger gaps can be subtracted from the column bound
without worsening its error. Finally even antidiagonals give distinct
positive even gaps.
-/

namespace OMA.R_oeis_a317190_R1_H1_R1

open Finset OMA.S_oeis_a317190
open scoped Classical

/-- Propagate a finite bound for adjacent column counts to a bound on gaps. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {w : ℕ | ¬ Forbidden a r c w} (a r c)) →
    let U := fun i x : ℕ => ((range (x+1)).filter (fun j => ∃ r > j, a r j = i)).card
    ∀ v t K : ℕ, (∀ i < v, ∀ x ≤ t, U i x ≤ U (i+1) x + K) →
      ∀ r c : ℕ, c ≤ t → c < r → a r c = v →
        r-c ≤ U v c + v*(K+1)

/-- One-sided asymptotic comparison of adjacent values in column prefixes. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {w : ℕ | ¬ Forbidden a r c w} (a r c)) →
    let U := fun i x : ℕ => ((range (x+1)).filter (fun j => ∃ r > j, a r j = i)).card
    ∀ i b : ℕ, 0 < b → ∃ T : ℕ, ∀ x ≥ T, U i x ≤ U (i+1) x + x/b

section

open OMA.R_oeis_a317190_R1

/-- Pass from a bound for column prefixes to one for a triangular cut.
Encode an earlier column by its antidiagonal inside the cut, and by its
gap in a disjoint interval outside the cut. -/
private lemma transfer {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {w : ℕ | ¬ Forbidden a r c w} (a r c))
    {v t D : ℕ} (W : Finset ℕ)
    (hw : ∀ r c, c < r → a r c = v → r+c ≤ 2*t → r+c ∈ W)
    (hg : ∀ r c : ℕ, c ≤ t → c < r → a r c = v →
      r-c ≤ ((range (c+1)).filter (fun j => ∃ i > j, a i j = v)).card + D)
    {r c : ℕ} (hr : c < r) (he : a r c = v) (ht : r+c ≤ 2*t) :
    r-c ≤ W.card + D := by
  let S := (range (c+1)).filter (fun j => ∃ i > j, a i j = v)
  have hS : ∀ j ∈ S, ∃ i, j < i ∧ a i j = v :=
    fun _ hj => (mem_filter.mp hj).2
  choose! R hR hval using hS
  let B := S.card + D
  have hB : r-c ≤ B := hg r c (by omega) hr he
  let f (j : ℕ) := if R j + j ≤ 2*t then R j + j else 2*t + (R j - j)
  have hc : S.card ≤ (W ∪ Ioc (2*t+(r-c)) (2*t+B)).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have hjc : j ≤ c := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
      have hrj := hR j hj
      have hvj := hval j hj
      change f j ∈ _
      unfold f
      split_ifs with hjt
      · exact mem_union_left _ (hw _ _ hrj hvj hjt)
      · have hjB : R j - j ≤ B := by
          refine (hg _ _ (by omega) hrj hvj).trans (Nat.add_le_add_right (card_le_card ?_) _)
          exact filter_subset_filter _ (range_mono (by omega))
        exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, by omega⟩)
    · intro i hi j hj hij
      have hi' := hR i hi
      have hj' := hR j hj
      have hh := (hval i hi).trans (hval j hj).symm
      unfold f at hij
      split_ifs at hij with h₁ h₂
      · exact (anti_inj ha hij hh).2
      · omega
      · omega
      · exact (diag_inj ha (by omega) hh).2
  have hcard := hc.trans (card_union_le _ _)
  rw [Nat.card_Ioc] at hcard
  unfold B at hB hcard
  omega

/-- An even antidiagonal gives a distinct positive half-gap. -/
private lemma parity {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {w : ℕ | ¬ Forbidden a r c w} (a r c))
    {v t D : ℕ}
    (hg : ∀ r c : ℕ, c ≤ t → c < r → a r c = v →
      r-c ≤ ((range (c+1)).filter (fun j => ∃ i > j, a i j = v)).card + D) :
    ((Icc 1 t).filter (fun m => ∃ c < m, a (2*m-c) c = v)).card ≤
      ((range t).filter (fun m => ∃ c ≤ m, a (2*m+1-c) c = v)).card + D := by
  let E := (Icc 1 t).filter (fun m => ∃ c < m, a (2*m-c) c = v)
  let O := (range t).filter (fun m => ∃ c ≤ m, a (2*m+1-c) c = v)
  let W := E.image (fun m => 2*m) ∪ O.image (fun m => 2*m+1)
  have hW : W.card ≤ E.card + O.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hw : ∀ r c, c < r → a r c = v → r+c ≤ 2*t → r+c ∈ W := by
    intro r c hrc he ht
    rcases Nat.even_or_odd' (r+c) with ⟨m, hm | hm⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        c, by omega, ?_⟩, hm.symm⟩
      rwa [show 2*m-c = r by omega]
    · apply mem_union_right
      refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega),
        c, by omega, ?_⟩, hm.symm⟩
      rwa [show 2*m+1-c = r by omega]
  have hE : ∀ m ∈ E, ∃ c, c < m ∧ a (2*m-c) c = v :=
    fun _ hm => (mem_filter.mp hm).2
  choose! C hC hc using hE
  have hcount : E.card ≤ (Icc 1 ((W.card + D)/2)).card := by
    apply card_le_card_of_injOn (fun m => m - C m)
    · intro m hm
      have := hC m hm
      have := (mem_Icc.mp (mem_filter.mp hm).1).2
      have := transfer ha W hw hg (by omega : C m < 2*m-C m) (hc m hm) (by omega)
      change m - C m ∈ Icc 1 ((W.card + D)/2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj hij
      have := hC i hi
      have := hC j hj
      change i - C i = j - C j at hij
      have hh := (hc i hi).trans (hc j hj).symm
      have := diag_inj ha (by omega) hh
      omega
  rw [Nat.card_Icc] at hcount
  change E.card ≤ O.card + D
  omega

private lemma uniform (U : ℕ → ℕ → ℕ) (hU : ∀ i x, U i x ≤ x+1)
    {b : ℕ} (hb : 0 < b)
    (h : ∀ i, ∃ T : ℕ, ∀ x ≥ T, U i x ≤ U (i+1) x + x/b) (v : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ i < v, ∀ x ≤ t, U i x ≤ U (i+1) x + t/b := by
  induction v with
  | zero => exact ⟨0, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ v ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨N, hN⟩ := h v
    refine ⟨max T (N*b), ?_⟩
    intro t ht i hi x hx
    obtain ⟨htT, htN⟩ := max_le_iff.mp ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hT t htT i hi x hx
    · by_cases hNx : N ≤ x
      · exact (hN x hNx).trans (Nat.add_le_add_left (Nat.div_le_div_right hx) _)
      · have := (Nat.le_div_iff_mul_le hb).mpr htN
        have := hU i x
        omega

private lemma error_bound {ε : ℝ} (he : 0 < ε) {v b t : ℕ}
    (hs : 2 * (v : ℝ) < b * ε) (hb : 0 < b) (ht : b ≤ t) :
    ((v * (t/b+1) : ℕ) : ℝ) ≤ ε * t := by
  have hq : 1 ≤ t/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using ht)
  have hm : (b : ℝ) * ↑(t/b) ≤ (t : ℝ) := by
    exact_mod_cast Nat.mul_div_le t b
  calc
    _ ≤ (((2*v) * (t/b) : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      rw [show 2*v*(t/b) = v*(2*(t/b)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (v : ℝ) * ↑(t/b) := by push_cast; rfl
    _ ≤ b * ε * ↑(t/b) := mul_le_mul_of_nonneg_right hs.le (by positivity)
    _ = ε * ((b : ℝ) * ↑(t/b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm he.le

end

theorem main : H1 → H2 → OMA.R_oeis_a317190_R1.H1 := by
  intro gap adj a ha v ε he
  let U := fun i x : ℕ => ((range (x+1)).filter (fun j => ∃ r > j, a r j = i)).card
  have hU (i x : ℕ) : U i x ≤ x+1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  obtain ⟨b, hb⟩ := exists_nat_gt (2 * (v : ℝ) / ε)
  have hs := (div_lt_iff₀ he).mp hb
  have hb' : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hs
    exact hs.not_ge (by positivity)
  obtain ⟨T, hT⟩ := uniform U hU hb' (fun i => adj a ha i b hb') v
  refine ⟨max T b, ?_⟩
  intro t ht
  obtain ⟨htT, htb⟩ := max_le_iff.mp ht
  have hpar := parity ha (gap a ha v t (t/b) (hT t htT))
  have hcast := (Nat.cast_le (α := ℝ)).mpr hpar
  rw [Nat.cast_add] at hcast
  exact hcast.trans (add_le_add_right (error_bound he hs hb' htb) _)

end OMA.R_oeis_a317190_R1_H1_R1
