import OMAStatements.S_mo_327550

open OMA.S_mo_327550
open CategoryTheory AlgebraicGeometry
open scoped Polynomial

namespace ChainLines

open Polynomial

noncomputable def R : Subring (ℕ → ℚ[X]) where
  carrier := {f | (∀ i, (f i).eval 1 = (f (i+1)).eval 0) ∧
    ∃ (n : ℕ) (c : ℚ), ∀ i ≥ n, f i = C c}
  zero_mem' := ⟨by simp, 0, 0, by simp⟩
  one_mem' := ⟨by simp, 0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, n, c, hc⟩ ⟨hb, m, d, hd⟩
    exact ⟨fun i => by simp [ha i, hb i], max n m, c+d, fun i hi => by
      change a i + b i = _
      rw [hc i (le_trans (le_max_left _ _) hi), hd i (le_trans (le_max_right _ _) hi), map_add]⟩
  mul_mem' := by
    rintro a b ⟨ha, n, c, hc⟩ ⟨hb, m, d, hd⟩
    exact ⟨fun i => by simp [ha i, hb i], max n m, c*d, fun i hi => by
      change a i * b i = _
      rw [hc i (le_trans (le_max_left _ _) hi), hd i (le_trans (le_max_right _ _) hi), map_mul]⟩
  neg_mem' := by
    rintro a ⟨ha, n, c, hc⟩
    exact ⟨fun i => by simp [ha i], n, -c, fun i hi => by
      change -a i = _
      rw [hc i hi, map_neg]⟩

noncomputable def coord (n : ℕ) : R →+* ℚ[X] :=
  (Pi.evalRingHom (fun _ : ℕ => ℚ[X]) n).comp R.subtype

noncomputable def const (c : ℚ) : R :=
  ⟨fun _ => C c, ⟨by simp, 0, c, by simp⟩⟩

noncomputable def cutoff (n : ℕ) : R :=
  ⟨fun i => if i < n then 1 else if i = n then 1-X else 0, by
    refine ⟨fun i => ?_, n+1, 0, fun i hi => ?_⟩
    · by_cases h : i+1 < n
      · simp [if_pos (show i < n by omega), h]
      by_cases h' : i+1 = n
      · simp [if_pos (show i < n by omega), h']
      by_cases h'' : i = n
      · simp [h'']
      · simp [h, h', h'', if_neg (show ¬ i < n by omega)]
    · simp [if_neg (show ¬ i < n by omega), if_neg (show i ≠ n by omega)]⟩

lemma coord_cutoff_lt {i n : ℕ} (h : i < n) : coord i (cutoff n) = 1 := if_pos h

lemma coord_cutoff_gt {i n : ℕ} (h : n < i) : coord i (cutoff n) = 0 := by
  change (if i < n then 1 else if i = n then 1-X else 0) = _
  rw [if_neg (by omega), if_neg (by omega)]

lemma coord_surj (n : ℕ) : Function.Surjective (coord n) := by
  intro p
  let f : ℕ → ℚ[X] := fun i =>
    if i < n then C (p.eval 0) else if i = n then p else C (p.eval 1)
  have hf : f ∈ R := by
    refine ⟨fun i => ?_, n+1, p.eval 1, fun i hi => ?_⟩
    · by_cases h : i+1 < n
      · simp [f, if_pos (show i < n by omega), h]
      by_cases h' : i+1 = n
      · simp [f, if_pos (show i < n by omega), h']
      by_cases h'' : i = n
      · simp [f, h'']
      · simp [f, h, h', h'', if_neg (show ¬ i < n by omega)]
    · simp [f, if_neg (show ¬ i < n by omega), if_neg (show i ≠ n by omega)]
  exact ⟨⟨f, hf⟩, by change f n = p; simp [f]⟩

lemma coord_ext {a b : R} (h : ∀ i, coord i a = coord i b) : a = b :=
  Subtype.ext (funext h)

lemma some_coord_ker_le (p : PrimeSpectrum R) {n : ℕ} (h : cutoff n ∉ p.asIdeal) :
    ∃ i, RingHom.ker (coord i) ≤ p.asIdeal := by
  classical
  by_contra! hh
  have hex (i : ℕ) : ∃ a : R, coord i a = 0 ∧ a ∉ p.asIdeal := by
    obtain ⟨a, ha, hp⟩ := Set.not_subset.mp (hh i)
    exact ⟨a, ha, hp⟩
  choose a ha hp using hex
  let s := Finset.range (n+1)
  have he : cutoff n * ∏ i ∈ s, a i = 0 := by
    apply coord_ext
    intro i
    rw [map_mul, map_prod, map_zero]
    by_cases hi : i ∈ s
    · have hz : (∏ j ∈ s, coord i (a j)) = 0 := Finset.prod_eq_zero hi (ha i)
      rw [hz, mul_zero]
    · rw [coord_cutoff_gt (by simpa [s] using hi), zero_mul]
  let := p.isPrime
  rcases p.isPrime.mem_or_mem (show cutoff n * ∏ i ∈ s, a i ∈ p.asIdeal by
    rw [he]; exact p.asIdeal.zero_mem) with h' | h'
  · exact h h'
  · obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h'
    exact hp i hi

lemma mem_iff_tail_zero (p : PrimeSpectrum R) (hp : ∀ n, cutoff n ∈ p.asIdeal)
    (a : R) {n : ℕ} {c : ℚ} (ha : ∀ i ≥ n, coord i a = C c) :
    a ∈ p.asIdeal ↔ c = 0 := by
  have he : (1 - cutoff n) * (a - const c) = 0 := by
    apply coord_ext
    intro i
    simp only [map_mul, map_sub, map_one, map_zero]
    by_cases hi : i < n
    · rw [coord_cutoff_lt hi, sub_self, zero_mul]
    · rw [ha i (by omega), show coord i (const c) = C c from rfl, sub_self, mul_zero]
  have h₁ : 1 - cutoff n ∉ p.asIdeal := by
    intro h
    apply p.isPrime.ne_top
    apply Ideal.eq_top_of_isUnit_mem p.asIdeal _ isUnit_one
    simpa using p.asIdeal.add_mem h (hp n)
  have hm : a - const c ∈ p.asIdeal := by
    exact (p.isPrime.mem_or_mem (show (1 - cutoff n) * (a - const c) ∈ p.asIdeal by
      rw [he]; exact p.asIdeal.zero_mem)).resolve_left h₁
  have hc : const c ∈ p.asIdeal ↔ c = 0 := by
    constructor
    · intro hc
      by_contra h
      have hh : const c⁻¹ * const c = 1 := by
        apply coord_ext
        intro i
        change C c⁻¹ * C c = 1
        rw [← map_mul, inv_mul_cancel₀ h, map_one]
      apply p.isPrime.ne_top
      apply Ideal.eq_top_of_isUnit_mem p.asIdeal _ isUnit_one
      rw [← hh]
      exact p.asIdeal.mul_mem_left _ hc
    · rintro rfl
      have hz : const 0 = 0 := coord_ext (fun _ => map_zero C)
      rw [hz]
      exact p.asIdeal.zero_mem
  rw [← hc]
  constructor
  · intro h
    simpa using p.asIdeal.sub_mem h hm
  · intro h
    simpa using p.asIdeal.add_mem hm h

lemma eq_of_cutoffs_mem {p q : PrimeSpectrum R} (hp : ∀ n, cutoff n ∈ p.asIdeal)
    (hq : ∀ n, cutoff n ∈ q.asIdeal) : p = q := by
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨n, c, ha⟩ := a.property.2
  exact (mem_iff_tail_zero p hp a ha).trans (mem_iff_tail_zero q hq a ha).symm

lemma lift_coord {p : PrimeSpectrum R} {i : ℕ} (h : RingHom.ker (coord i) ≤ p.asIdeal) :
    ∃ q, PrimeSpectrum.comap (coord i) q = p := by
  change p ∈ Set.range (PrimeSpectrum.comap (coord i))
  rw [← (PrimeSpectrum.isClosed_range_comap_of_surjective _ _ (coord_surj i)).closure_eq,
    PrimeSpectrum.closure_range_comap]
  exact h

lemma comap_le_iff (i : ℕ) {p q : PrimeSpectrum ℚ[X]} :
    PrimeSpectrum.comap (coord i) p ≤ PrimeSpectrum.comap (coord i) q ↔ p ≤ q := by
  constructor
  · intro h x hx
    obtain ⟨a, rfl⟩ := coord_surj i x
    exact h hx
  · intro h x hx
    exact h hx

lemma dim_poly : ringKrullDim ℚ[X] = 1 := by simp

lemma ring_dim : ringKrullDim R = 1 := by
  change Order.krullDim (PrimeSpectrum R) = 1
  apply le_antisymm
  · rw [Order.krullDim_le_one_iff]
    intro q
    by_cases hmin : IsMin q
    · exact Or.inl hmin
    right
    intro r hqr
    by_contra hn
    obtain ⟨p, hpq⟩ := not_isMin_iff.mp hmin
    have hqr' : q < r := lt_of_le_not_ge hqr hn
    by_cases h : ∀ n, cutoff n ∈ p.asIdeal
    · exact hpq.ne (eq_of_cutoffs_mem h (fun n => hpq.le (h n)))
    · push Not at h
      obtain ⟨n, hn⟩ := h
      obtain ⟨i, hi⟩ := some_coord_ker_le p hn
      obtain ⟨p', rfl⟩ := lift_coord hi
      obtain ⟨q', rfl⟩ := lift_coord (hi.trans hpq.le)
      obtain ⟨r', rfl⟩ := lift_coord (hi.trans (hpq.le.trans hqr))
      have hh : Order.krullDim (PrimeSpectrum ℚ[X]) ≤ 1 := dim_poly.le
      rcases Order.krullDim_le_one_iff.mp hh q' with hm | hm
      · exact hpq.not_ge ((comap_le_iff i).mpr (hm ((comap_le_iff i).mp hpq.le)))
      · exact hqr'.not_ge ((comap_le_iff i).mpr (hm ((comap_le_iff i).mp hqr)))
  · rw [← dim_poly]
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (coord 0))
      (fun p q h => lt_of_le_not_ge ((comap_le_iff 0).mpr h.le)
        (fun h' => h.not_ge ((comap_le_iff 0).mp h')))

def cutSet : Set (PrimeSpectrum R) := ⋃ n : ℕ, (PrimeSpectrum.basicOpen (cutoff n) : Set _)

lemma open_cutSet : IsOpen cutSet := isOpen_iUnion (fun n => (PrimeSpectrum.basicOpen (cutoff n)).isOpen)

lemma coord_point_mem (i : ℕ) (p : PrimeSpectrum ℚ[X]) :
    PrimeSpectrum.comap (coord i) p ∈ cutSet := by
  apply Set.mem_iUnion.mpr
  use i+1
  change coord i (cutoff (i+1)) ∉ p.asIdeal
  rw [coord_cutoff_lt (Nat.lt_succ_self i)]
  exact fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

lemma cutSet_eq : cutSet = ⋃ i : ℕ, Set.range (PrimeSpectrum.comap (coord i)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    obtain ⟨i, hi⟩ := some_coord_ker_le p hn
    exact Set.mem_iUnion.mpr ⟨i, lift_coord hi⟩
  · intro hp
    obtain ⟨i, q, rfl⟩ := Set.mem_iUnion.mp hp
    exact coord_point_mem i q

lemma connected_cutSet : _root_.IsConnected cutSet := by
  rw [cutSet_eq]
  apply _root_.IsConnected.iUnion_of_chain
  · intro n
    exact isConnected_range (PrimeSpectrum.continuous_comap _)
  · intro n
    let p : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨PrimeSpectrum.comap (coord n) (PrimeSpectrum.comap (evalRingHom 1) p),
      ⟨_, rfl⟩, PrimeSpectrum.comap (evalRingHom 0) p, ?_⟩
    apply PrimeSpectrum.ext
    ext a
    change (coord (n+1) a).eval 0 ∈ p.asIdeal ↔ (coord n a).eval 1 ∈ p.asIdeal
    have he : (coord n a).eval 1 = (coord (n+1) a).eval 0 := a.property.1 n
    rw [he]

lemma not_compact_cutSet : ¬ IsCompact cutSet := by
  intro hc
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun n : ℕ => (PrimeSpectrum.basicOpen (cutoff n) : Set _))
    (fun n => (PrimeSpectrum.basicOpen (cutoff n)).isOpen)
    (show cutSet ⊆ ⋃ n : ℕ, (PrimeSpectrum.basicOpen (cutoff n) : Set _) from le_rfl)
  let i := s.sup id + 1
  let p : PrimeSpectrum ℚ[X] := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs (coord_point_mem i p))
  obtain ⟨hns, hn'⟩ := Set.mem_iUnion.mp hn
  change coord i (cutoff n) ∉ p.asIdeal at hn'
  have hni : n < i := Nat.lt_succ_of_le (Finset.le_sup (f := id) hns)
  exact hn' (by rw [coord_cutoff_gt hni]; exact p.asIdeal.zero_mem)

universe u

lemma counterexample : ∃ (X Y : Scheme.{u}) (f : X ⟶ Y),
    IsAffine Y ∧ ringKrullDim Γ(Y, ⊤) = 1 ∧ Mono f ∧ ConnectedSpace X ∧ ¬ IsAffine X := by
  let A := CommRingCat.of (ULift.{u} R)
  let Y := Spec A
  let e : Y ≃ₜ PrimeSpectrum R :=
    PrimeSpectrum.homeomorphOfRingEquiv ULift.ringEquiv
  let U : Y.Opens := ⟨e ⁻¹' cutSet, open_cutSet.preimage e.continuous⟩
  let g : U.toScheme → PrimeSpectrum R := e ∘ U.ι
  have hg : Topology.IsEmbedding g := e.isEmbedding.comp (U.ι.isOpenEmbedding.isEmbedding)
  have hr : Set.range g = cutSet := by
    change Set.range (e ∘ U.ι) = _
    rw [Set.range_comp, Scheme.Opens.range_ι]
    exact e.surjective.image_preimage cutSet
  refine ⟨U.toScheme, Y, U.ι, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv,
      ringKrullDim_eq_of_ringEquiv (ULift.ringEquiv : ULift.{u} R ≃+* R)]
    exact ring_dim
  · let ee : U.toScheme ≃ₜ Set.range g := hg.toHomeomorph
    apply ee.connectedSpace_iff.mpr
    rw [hr]
    exact Subtype.connectedSpace connected_cutSet
  · intro h
    let : IsAffine U.toScheme := h
    apply not_compact_cutSet
    rw [← hr]
    exact isCompact_range hg.continuous

end ChainLines

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := by
  intro h
  obtain ⟨X, Y, f, hY, hd, hm, hc, hX⟩ := ChainLines.counterexample
  exact hX (h f hY hd hm hc)
