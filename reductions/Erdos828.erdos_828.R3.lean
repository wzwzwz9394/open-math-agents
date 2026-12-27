import FormalConjectures.ErdosProblems.«828»

-- Reduction Erdos828.erdos_828.R3
-- Credit: @PythonProgrammer77

/-! For a nonzero shift, the repeated prime factors of n contribute a
single divisor of |a|. Infinitude is equivalent to infinitude in one
squarefree family indexed by that finite divisor set. -/

namespace OMA.R_Erdos828_erdos_828_R3

/-- Exact parametrization of every solution at a nonzero signed shift. -/
def H1 : Prop := ∀ a : ℤ, a ≠ 0 → ∀ n : ℕ,
    ((n.totient : ℤ) ∣ (n : ℤ) + a) ↔
    ∃ d ∈ a.natAbs.divisors, ∃ r : ℕ, n = d*r ∧ Squarefree r ∧
      d.primeFactors ⊆ r.primeFactors ∧ (r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ)

/-- The remaining existence question concerns squarefree inputs at a single
divisor of each prescribed shift. -/
def H2 : Prop := ∀ a : ℤ, a ≠ 0 → ∃ d ∈ a.natAbs.divisors,
    Set.Infinite {r : ℕ | Squarefree r ∧ d.primeFactors ⊆ r.primeFactors ∧
      (r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ)}

theorem infinite_iff_fixed_divisor (classify : H1) (a : ℤ) (ha : a ≠ 0) :
    Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a} ↔
    ∃ d ∈ a.natAbs.divisors, Set.Infinite {r : ℕ | Squarefree r ∧
      d.primeFactors ⊆ r.primeFactors ∧ (r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ)} := by
  let cores (d : ℕ) : Set ℕ := {r | Squarefree r ∧ d.primeFactors ⊆ r.primeFactors ∧
    (r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ)}
  let family (d : ℕ) := (fun r : ℕ => d*r) '' cores d
  have union_eq : {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a} =
      ⋃ d ∈ (a.natAbs.divisors : Set ℕ), family d := by
    ext n
    change ((n.totient : ℤ) ∣ (n : ℤ) + a) ↔ _
    rw [classify a ha n]
    simp only [Set.mem_iUnion, Finset.mem_coe, family, Set.mem_image, cores, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, r, hn, hr⟩
      exact ⟨d, hd, r, hr, hn.symm⟩
    · rintro ⟨d, hd, r, hr, hn⟩
      exact ⟨d, hd, r, hn.symm, hr⟩
  rw [union_eq]
  constructor
  · intro hinf
    by_contra! h
    apply hinf
    exact a.natAbs.divisors.finite_toSet.biUnion fun d hd => (h d hd).image _
  · rintro ⟨d, hd, h⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hlarge : (family d).Infinite :=
      Set.Infinite.image (s := cores d) (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hdpos eq) h
    exact hlarge.mono (Set.subset_iUnion₂_of_subset d hd Set.Subset.rfl)

/-- The classical zero-shift family also used in the project's R2 reduction. -/
private theorem zero_shift : Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ)} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
    (Nat.pow_right_injective (by norm_num)) ?_
  intro k
  rw [Set.mem_ofPred_eq, Int.natCast_dvd_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.totient_prime_pow Nat.prime_two hk]
    norm_num
    exact Nat.pow_dvd_pow 2 (Nat.sub_le k 1)

theorem main : H1 → H2 → type_of% @Erdos828.erdos_828 := by
  intro classify cores a
  by_cases ha : a = 0
  · subst a
    simpa using zero_shift
  · exact (infinite_iff_fixed_divisor classify a ha).2 (cores a ha)

end OMA.R_Erdos828_erdos_828_R3
