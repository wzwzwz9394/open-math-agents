import OMAStatements.S_harmonic_series_from_quarter_additive_triples

-- Reduction harmonic-series-from-quarter-additive-triples.R1 of Can the unit fractions 1/n, n >= 4, be partitioned into triples with x + y = z?
-- Credit: @micmor624
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_harmonic_series_from_quarter_additive_triples_R1

-- The divisor parametrization and the finite-cover idea are from the problem brief
-- (Philip Weiss, MathOverflow 519638). We allow repeated use of every denominator
-- larger than the cutoff. No choices at different cutoffs need to agree.
open Filter
open OMA.S_harmonic_series_from_quarter_additive_triples

/-- Local arithmetic of the candidate blocks, including the converse. -/
def H1 : Prop :=
  ∀ u v w : ℕ, 4 ≤ u →
    (u < v ∧ v < w ∧ v*w = u*(v+w) ↔
      ∃ d : ℕ, 0 < d ∧ d < u ∧ d ∣ u*u ∧ v = u+d ∧ w = u+u*u/d)

/-- At each cutoff, choose some of the finitely many blocks indexed by
    4 ≤ u ≤ N and positive divisors d of u² below u. Only the columns of the
    incidence matrix numbered 4 through N must have sum one. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ C : Finset (Finset ℕ),
    (∀ T ∈ C, ∃ u d : ℕ, 4 ≤ u ∧ u ≤ N ∧ 0 < d ∧ d < u ∧ d ∣ u*u ∧
      T = {u, u+d, u+u*u/d}) ∧
    ∀ n : ℕ, 4 ≤ n → n ≤ N → ∃! T : Finset ℕ, T ∈ C ∧ n ∈ T

lemma divisor_parametrization : H1 := by
  intro u v w hu
  constructor
  · rintro ⟨huv, hvw, he⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv.le
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ w by omega)
    have hd : 0 < d := by omega
    have hde : d < e := by omega
    have heq : d * e = u*u := by nlinarith
    have hdu : d < u := by
      by_contra! h
      have le := Nat.mul_le_mul h (show u ≤ d from h)
      have lt := (Nat.mul_lt_mul_left hd).2 hde
      omega
    exact ⟨d, hd, hdu, ⟨e, heq.symm⟩, rfl,
      congrArg (u + ·) (Nat.eq_div_of_mul_eq_right hd.ne' heq)⟩
  · rintro ⟨d, hd, hdu, hdiv, rfl, rfl⟩
    have he := Nat.mul_div_cancel' hdiv
    have lt : u < u*u/d := by
      apply (Nat.mul_lt_mul_left hd).1
      rw [he]
      exact Nat.mul_lt_mul_of_pos_right hdu (by omega)
    exact ⟨by omega, by omega, by nlinarith⟩

lemma denominator_bound (u v w : ℕ) (hu : 4 ≤ u) (hv : u < v)
    (hw : v < w) (h : v*w = u*(v+w)) : w ≤ u*(u+1) := by
  obtain ⟨d, _, _, _, _, rfl⟩ := (divisor_parametrization u v w hu).mp ⟨hv, hw, h⟩
  nlinarith [Nat.div_le_self (u*u) d]

/-- For any denominator n in a valid triple, every partner lies in [4,n(n+1)].
    In particular, this bound does not depend on which finite problem produced it. -/
lemma local_bound {T : Finset ℕ} {n : ℕ}
    (valid : ∃ u v w : ℕ, 4 ≤ u ∧ u < v ∧ v < w ∧ v*w = u*(v+w) ∧ T = {u,v,w})
    (hn : n ∈ T) : 4 ≤ n ∧ T ∈ (Finset.range (n*(n+1)+1)).powerset := by
  obtain ⟨u, v, w, hu, hv, hw, he, rfl⟩ := valid
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hun : u ≤ n := by omega
  have hbound : w ≤ n*(n+1) := (denominator_bound u v w hu hv hw he).trans
    (Nat.mul_le_mul hun (Nat.succ_le_succ hun))
  refine ⟨hu.trans hun, Finset.mem_powerset.mpr ?_⟩
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  exact Finset.mem_range.mpr (by omega)

/-- Compactness for exact covers of any locally finite family.
    Only uniqueness at vertices up to the current cutoff is required. -/
lemma compact_cover (A : Finset ℕ → Prop)
    (loc : ∀ n : ℕ, ∃ B : Finset (Finset ℕ), ∀ T, A T → n ∈ T → T ∈ B)
    (C : ℕ → Finset (Finset ℕ)) (ok : ∀ N, ∀ T ∈ C N, A T)
    (cover : ∀ N n : ℕ, 4 ≤ n → n ≤ N → ∃! T : Finset ℕ, T ∈ C N ∧ n ∈ T) :
    ∃ P : Set (Finset ℕ), (∀ T ∈ P, A T) ∧
      ∀ n : ℕ, 4 ≤ n → ∃! T : Finset ℕ, T ∈ P ∧ n ∈ T := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  let P := {T : Finset ℕ | ∀ᶠ N in L, T ∈ C N}
  refine ⟨P, ?_, ?_⟩
  · intro T hT
    obtain ⟨N, hN⟩ := Filter.Eventually.exists (show ∀ᶠ N in L, T ∈ C N from hT)
    exact ok N T hN
  intro n hn
  obtain ⟨B, hB⟩ := loc n
  have late : ∀ᶠ N in L, n ≤ N := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  have hits : ∀ᶠ N in L, ∃ T ∈ (B : Set (Finset ℕ)), T ∈ C N ∧ n ∈ T := by
    refine late.mono ?_
    intro N hN
    obtain ⟨T, ht, -⟩ := cover N n hn hN
    exact ⟨T, hB T (ok N T ht.1) ht.2, ht⟩
  obtain ⟨T, -, hT⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (f := L)
      (P := fun T N => T ∈ C N ∧ n ∈ T) B.finite_toSet).mp hits
  refine ⟨T, ⟨hT.mono (fun _ h => h.1), hT.exists.choose_spec.2⟩, ?_⟩
  rintro S ⟨hs, hnS⟩
  obtain ⟨N, ⟨hN, ht⟩, hsN⟩ :=
    ((late.and hT).and (show ∀ᶠ N in L, S ∈ C N from hs)).exists
  exact (cover N n hn hN).unique ⟨hsN, hnS⟩ ht

lemma reciprocal_inj : Function.Injective (fun n : ℕ => 1 / (n : ℚ)) := by
  intro a b h
  simp only [one_div] at h
  exact Nat.cast_inj.mp (inv_injective h)

lemma reciprocal_eq {u v w : ℕ} (hu : 4 ≤ u) (hv : u < v)
    (hw : v < w) (he : v*w = u*(v+w)) :
    1 / (v : ℚ) + 1 / (w : ℚ) = 1 / (u : ℚ) := by
  have nu : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have nv : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have nw : (w : ℚ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
  have e : (v : ℚ)*w = (u : ℚ)*(v+w) := by exact_mod_cast he
  field_simp
  nlinarith

lemma from_integer_blocks (P : Set (Finset ℕ))
    (ok : ∀ T ∈ P, ∃ u v w : ℕ, 4 ≤ u ∧ u < v ∧ v < w ∧ v*w = u*(v+w) ∧ T = {u,v,w})
    (cover : ∀ n : ℕ, 4 ≤ n → ∃! T : Finset ℕ, T ∈ P ∧ n ∈ T) :
    ∃ Q : Set (Set ℚ), Q.PairwiseDisjoint id ∧ ⋃₀ Q = U ∧
      ∀ T ∈ Q, ∃ x y z : ℚ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y = z ∧ T = {x, y, z} := by
  let f := fun n : ℕ => 1 / (n : ℚ)
  let F := fun T : Finset ℕ => f '' (T : Set ℕ)
  have hf : Function.Injective f := reciprocal_inj
  refine ⟨F '' P, Set.pairwiseDisjoint_iff.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨S, hs, rfl⟩ _ ⟨T, ht, rfl⟩ ⟨x, hx, hy⟩
    obtain ⟨n, hn, rfl⟩ := (show x ∈ F S from hx)
    obtain ⟨m, hm, heq⟩ := (show f n ∈ F T from hy)
    have e := hf heq
    subst m
    exact congrArg F ((cover n (local_bound (ok S hs) hn).1).unique ⟨hs, hn⟩ ⟨ht, hm⟩)
  · ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨T, ht, rfl⟩, hxT⟩ := Set.mem_sUnion.mp hx
      obtain ⟨n, hn, rfl⟩ := hxT
      exact ⟨n, (local_bound (ok T ht) hn).1, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨T, ⟨ht, hnT⟩, -⟩ := cover n hn
      exact Set.mem_sUnion.mpr ⟨F T, ⟨T, ht, rfl⟩, ⟨n, hnT, rfl⟩⟩
  · rintro _ ⟨T, ht, rfl⟩
    obtain ⟨u, v, w, hu, hv, hw, he, rfl⟩ := ok T ht
    refine ⟨f v, f w, f u, hf.ne hw.ne, hf.ne hv.ne', hf.ne (hv.trans hw).ne',
      reciprocal_eq hu hv hw he, ?_⟩
    ext q
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

theorem main : H1 → H2 → type_of% @OMA.S_harmonic_series_from_quarter_additive_triples.main := by
  intro arith packs
  classical
  unfold H2 at packs
  choose C hC using packs
  let A := fun T : Finset ℕ =>
    ∃ u v w : ℕ, 4 ≤ u ∧ u < v ∧ v < w ∧ v*w = u*(v+w) ∧ T = {u,v,w}
  have loc : ∀ n : ℕ, ∃ B : Finset (Finset ℕ), ∀ T, A T → n ∈ T → T ∈ B :=
    fun n => ⟨(Finset.range (n*(n+1)+1)).powerset, fun _ ht hn => (local_bound ht hn).2⟩
  have ok : ∀ N, ∀ T ∈ C N, A T := by
    intro N T ht
    obtain ⟨u, d, hu, -, hd, hd', hv, rfl⟩ := (hC N).1 T ht
    obtain ⟨hlt, hlt', heq⟩ := (arith u (u+d) (u+u*u/d) hu).mpr ⟨d, hd, hd', hv, rfl, rfl⟩
    exact ⟨u, u+d, u+u*u/d, hu, hlt, hlt', heq, rfl⟩
  obtain ⟨P, hp, hc⟩ := compact_cover A loc C ok (fun N => (hC N).2)
  exact from_integer_blocks P hp hc

end OMA.R_harmonic_series_from_quarter_additive_triples_R1
