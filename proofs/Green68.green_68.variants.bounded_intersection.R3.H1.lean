import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R3

/-!
# Sampling and the minimum number of exceptions to a polynomial relation

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: Ben Green, 100 open problems, comments on Problem 68,
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33

The number of ordered independent r-tuples of evaluation rows is at
least b^r up to the dimension, if every nonzero functional is nonzero
on at least b rows. Use a nonzero functional annihilating the span
of the rows already selected. This supplies b choices for each step.
For the rectangular monomial array of side n, every such functional
gives a nonzero polynomial of degree at most 2n. No restriction on
collisions or on the characteristic is needed.
-/

section
open MvPolynomial Finset
open scoped Classical

/-- The polynomial with coefficient vector `c` on the monomials `x^i y^j` with `i, j < n`. -/
lemma g68_monomials {p n : ℕ} (c : Fin n × Fin n → ZMod p) (hc : c ≠ 0) :
    ∃ F, F ≠ 0 ∧ totalDegree F ≤ 2*n ∧
      ∀ x y : ZMod p, eval ![x,y] F = c ⬝ᵥ fun j => x ^ j.1.1 * y ^ j.2.1 := by
  let e : Fin n × Fin n → Fin 2 →₀ ℕ := fun j => Finsupp.single 0 j.1.1 + Finsupp.single 1 j.2.1
  have e₀ (j) : e j 0 = j.1.1 := by simp [e]
  have e₁ (j) : e j 1 = j.2.1 := by simp [e]
  have hi : e.Injective := fun i j h =>
    Prod.ext (Fin.ext (by rw [← e₀, h, e₀])) (Fin.ext (by rw [← e₁, h, e₁]))
  refine ⟨∑ j, monomial (e j) (c j), fun h => hc (funext fun i => ?_),
    totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_, fun x y => ?_⟩
  · simpa [coeff_sum, hi.eq_iff] using congrArg (coeff (e i)) h
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, e₀, e₁]
    simp only [id_eq]
    omega
  · rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, e₀, e₁]
    rfl

/-- Greedy count: a nonzero functional vanishing on the span of an independent tuple is
nonzero on at least `b` rows, each of which extends the tuple. -/
lemma g68_bases {I A K : Type} [Fintype I] [Fintype A] [Field K] (v : A → I → K) (b : ℕ)
    (h : ∀ c : I → K, c ≠ 0 → b ≤ #{a | c ⬝ᵥ v a ≠ 0}) (l : ℕ) (hl : l ≤ Fintype.card I) :
    b ^ l ≤ #{r : Fin l → A | LinearIndependent K (v ∘ r)} := by
  induction l with
  | zero => exact card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, linearIndependent_empty_type⟩⟩
  | succ l ih =>
    rw [pow_succ']
    refine (Nat.mul_le_mul_left _ (ih (by omega))).trans
      (mul_card_image_le_card_of_maps_to (f := (· ∘ Fin.succ)) (fun r hr => ?_) _ fun r hr => ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.comp _ (Fin.succ_injective _)⟩
    obtain ⟨c, hc, h₀⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun i j => v (r j) i).vecMulLinear) (by simp; omega))
    have hy : ∀ j, v (r j) ∈ LinearMap.ker (dotProductBilin K K c) :=
      fun j => congrFun (LinearMap.mem_ker.mp hc) j
    exact (h c h₀).trans (card_le_card_of_injOn (Fin.cons · r) (fun a ha => mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, Fin.comp_cons v a r ▸ (mem_filter.mp hr).2.finCons fun hw =>
        (mem_filter.mp ha).2 (Submodule.span_le.mpr (Set.range_subset_iff.mpr hy) hw)⟩, rfl⟩)
      fun _ _ _ _ h => congrFun h 0)

-- Take a nonzero polynomial of degree at most 2n with the fewest exceptions on the graph.
theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R3.H1 := by
  intro p _ n S f
  have hex : ∃ b, ∃ F, F ≠ 0 ∧ totalDegree F ≤ 2*n ∧ #{x ∈ S | eval ![x,f x] F ≠ 0} = b :=
    ⟨_, 1, one_ne_zero, by simp, rfl⟩
  obtain ⟨F, hF, hd, hb⟩ := Nat.find_spec hex
  refine ⟨F, hF, hd, hb ▸ g68_bases (fun (x : S) (j : Fin n × Fin n) => x.1 ^ j.1.1 * f x.1 ^ j.2.1)
    _ (fun c hc => ?_) _ (by simp)⟩
  obtain ⟨G, hG, hdG, he⟩ := g68_monomials c hc
  refine Nat.find_min' hex ⟨G, hG, hdG, ?_⟩
  simp_rw [← he]
  rw [univ_eq_attach, filter_attach (fun x => eval ![x,f x] G ≠ 0), card_map, card_attach]

end
