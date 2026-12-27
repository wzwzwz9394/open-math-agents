import OMAReductions.R_eisenbud_goto_smooth_projective_varieties_R1

-- Credit: @bigdegenenergy

open OMA.S_eisenbud_goto_smooth_projective_varieties
open MvPolynomial
open scoped BigOperators

namespace PlaneCech

private abbrev S := Coord 2
private abbrev K := Frac 2
private abbrev E := Fin 3 →₀ ℕ
private abbrev Face (p : ℕ) := Fin p ↪o Fin 3
private noncomputable abbrev A : S →+* K := algebraMap S K

private theorem degree_sum (e : E) : e.degree = ∑ j, e j := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
  simp

private theorem degree_three (e : E) : e.degree = e 0 + e 1 + e 2 := by
  rw [degree_sum, Fin.sum_univ_three]

private noncomputable def expo {p : ℕ} (s : Face p) (m : ℕ) : E :=
  ∑ j, Finsupp.single (s j) m

private theorem expo_apply {p : ℕ} (s : Face p) (m : ℕ) (j : Fin 3) :
    expo s m j = if j ∈ Set.range s then m else 0 := by
  classical
  simp only [expo, Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases h : j ∈ Set.range s
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos (Set.mem_range_self k), Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [show s b ≠ s k from fun he => hb (s.injective he)]
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    intro b _
    exact if_neg (fun he => h ⟨b, he⟩)

private theorem expo_degree {p : ℕ} (s : Face p) (m : ℕ) : (expo s m).degree = p * m := by
  simp [expo, map_sum, Finsupp.degree_single]

private def topFace : Face 3 := OrderEmbedding.ofStrictMono id strictMono_id
private noncomputable def full (m : ℕ) : E := expo topFace m
private noncomputable def pad {p : ℕ} (s : Face p) (m : ℕ) : E := full m - expo s m

private theorem full_apply (m : ℕ) (j : Fin 3) : full m j = m := by
  classical
  exact (expo_apply topFace m j).trans (if_pos ⟨j, rfl⟩)

private theorem pad_apply {p : ℕ} (s : Face p) (m : ℕ) (j : Fin 3) :
    pad s m j = if j ∈ Set.range s then 0 else m := by
  classical
  change full m j - expo s m j = _
  rw [full_apply, expo_apply]
  split <;> simp_all

private theorem pad_add {p : ℕ} (s : Face p) (m : ℕ) : pad s m + expo s m = full m := by
  classical
  ext j
  simp only [Finsupp.add_apply, pad_apply, expo_apply, full_apply]
  split <;> simp_all

private theorem pad_degree {p : ℕ} (s : Face p) (m : ℕ) :
    (pad s m).degree + p * m = 3 * m := by
  have h := congrArg Finsupp.degree (pad_add s m)
  simpa only [map_add, expo_degree, full] using h

private theorem coord_pow {p : ℕ} (s : Face p) (m : ℕ) :
    coordProd s ^ m = (monomial (expo s m) 1 : S) := by
  rw [coordProd, ← Finset.prod_pow, expo, monomial_sum_one]
  simp only [X_pow_eq_monomial]

private noncomputable def denom (m : ℕ) : S := monomial (full m) 1

private theorem denom_eq {p : ℕ} (s : Face p) (m : ℕ) :
    monomial (pad s m) 1 * coordProd s ^ m = denom m := by
  rw [coord_pow, monomial_mul, pad_add, one_mul, denom]

private theorem coord_hom {p : ℕ} (s : Face p) (m : ℕ) :
    (coordProd s ^ m).IsHomogeneous (p * m) := by
  rw [coord_pow]
  exact isHomogeneous_monomial _ (expo_degree s m)

private theorem hom_of_coeff {P : S} {q : ℕ}
    (h : ∀ e : E, e.degree ≠ q → coeff e P = 0) : P.IsHomogeneous q := by
  have heq : homogeneousComponent q P = P := by
    ext e
    rw [coeff_homogeneousComponent]
    split_ifs with he
    · rfl
    · exact (h e he).symm
  rw [← heq]
  exact homogeneousComponent_isHomogeneous _ _

private theorem hom_factor {f g : S} {d q : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (h : (f * g).IsHomogeneous (d + q)) : g.IsHomogeneous q := by
  have proj (t : ℕ) : homogeneousComponent (d + t) (f * g) = f * homogeneousComponent t g := by
    conv_lhs => rw [g.as_sum, Finset.mul_sum, map_sum]
    rw [homogeneousComponent_apply, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [homogeneousComponent_of_mem (hf.mul (isHomogeneous_monomial (coeff e g) rfl))]
    by_cases ht : e.degree = t <;> simp [ht, eq_comm (a := t)]
  apply hom_of_coeff
  intro e he
  have hz : homogeneousComponent (d + e.degree) (f * g) = 0 := by
    rw [homogeneousComponent_of_mem h, if_neg (by omega)]
  rw [proj, mul_eq_zero] at hz
  have hz' := congrArg (coeff e) (hz.resolve_left hf0)
  simpa [coeff_homogeneousComponent] using hz'

private def Bound {p : ℕ} (s : Face p) (m : ℕ) (P : S) : Prop :=
  ∀ (e : E) (j : Fin 3), j ∉ Set.range s → e j < m → coeff e P = 0

private theorem bound_mul {p : ℕ} (s : Face p) (m : ℕ) (P : S) :
    Bound s m (monomial (pad s m) 1 * P) := by
  intro e j hj hlt
  rw [coeff_monomial_mul', if_neg]
  intro h
  have hh : pad s m j ≤ e j := h j
  rw [pad_apply, if_neg hj] at hh
  omega

private theorem recover {p m q : ℕ} (s : Face p) (P : S) (hP : P.IsHomogeneous q)
    (hB : Bound s m P) : ∃ Q : S, Q.IsHomogeneous (q - (pad s m).degree) ∧
      monomial (pad s m) 1 * Q = P := by
  classical
  refine ⟨P.divMonomial (pad s m), hom_of_coeff ?_, ?_⟩
  · intro e he
    rw [coeff_divMonomial]
    apply hP.coeff_eq_zero
    rw [map_add]
    omega
  · ext e
    rw [coeff_monomial_mul']
    split_ifs with he
    · rw [one_mul, coeff_divMonomial, add_comm (pad s m) _, tsub_add_cancel_of_le he]
    · symm
      by_contra hz
      apply he
      intro j
      rw [pad_apply]
      split_ifs with hj
      · exact Nat.zero_le _
      · exact Nat.le_of_not_gt (fun hh => hz (hB e j hj hh))

private noncomputable def lift (f : S) (m : ℕ) (P : S) : K := A P * (A f / A (denom m))

private theorem map_ne {P : S} (h : P ≠ 0) : A P ≠ 0 :=
  fun hz => h ((IsFractionRing.injective S K) (hz.trans (map_zero A).symm))

private theorem mon_ne (e : E) : (monomial e (1 : ℂ) : S) ≠ 0 := by
  intro h
  have hz := congrArg (coeff e) h
  simpa using hz

private theorem lift_inj {f : S} (hf : f ≠ 0) (m : ℕ) : Function.Injective (lift f m) := by
  intro P Q h
  exact IsFractionRing.injective S K (mul_right_cancel₀ (div_ne_zero (map_ne hf)
    (map_ne (mon_ne (full m)))) h)

private theorem lift_zero (f : S) (m : ℕ) : lift f m 0 = 0 := by simp [lift]

private theorem lift_cancel {p : ℕ} (s : Face p) (m : ℕ) (f Q : S) :
    lift f m (monomial (pad s m) 1 * Q) * A (coordProd s) ^ m = A (f * Q) := by
  have hD : A (denom m) ≠ 0 := map_ne (mon_ne _)
  calc
    _ = (A (monomial (pad s m) 1 * Q) * A f * A (coordProd s) ^ m) / A (denom m) := by
      simp only [lift, div_eq_mul_inv]
      ring
    _ = A (f * Q) := by
      apply (div_eq_iff hD).mpr
      simp only [← denom_eq s m, map_mul, map_pow]
      ring

private theorem lift_sections {p m i d : ℕ} (s : Face p) (f P : S) (hf : f.IsHomogeneous d)
    (hm : i ≤ p * m) (hP : P.IsHomogeneous (3 * m - i)) (hB : Bound s m P) :
    lift f m P ∈ twistedSections (Ideal.span {f}) ((d : ℤ) - i) s := by
  obtain ⟨Q, hQ, hPQ⟩ := recover s P hP hB
  have hdeg := pad_degree s m
  have he : 3 * m - i - (pad s m).degree = p * m - i := by omega
  rw [he] at hQ
  refine ⟨m, d + (p * m - i), f * Q, Ideal.mem_span_singleton.mpr ⟨Q, rfl⟩,
    hf.mul hQ, ?_, ?_⟩
  · push_cast [Nat.cast_sub hm]
    ring
  · rw [← hPQ]
    exact lift_cancel s m f Q

private theorem clear_sections {p i d : ℕ} (s : Face p) (f : S) (z : K)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (m a e : ℕ) (g : S)
    (ha : a ≤ m) (hm : i ≤ p * m)
    (hg : g ∈ Ideal.span {f}) (hgh : g.IsHomogeneous e)
    (he : (e : ℤ) = (d : ℤ) - i + a * p)
    (hz : z * A (coordProd s) ^ a = A g) :
    ∃ P : S, P.IsHomogeneous (3 * m - i) ∧ Bound s m P ∧ lift f m P = z := by
  obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton.mp hg
  let Q := g' * coordProd s ^ (m - a)
  have hG : (f * Q).IsHomogeneous (d + (p * m - i)) := by
    have h := hgh.mul (coord_hom s (m - a))
    have hmul : p * (m - a) = p * m - p * a := Nat.mul_sub_left_distrib ..
    have hle : p * a ≤ p * m := Nat.mul_le_mul_left p ha
    have hcast : (e : ℤ) = (d : ℤ) - i + (↑(p * a) : ℤ) := by
      simpa [Nat.cast_mul, mul_comm] using he
    have hn : e + p * (m - a) = d + (p * m - i) := by omega
    rwa [hn, mul_assoc] at h
  have hQ : Q.IsHomogeneous (p * m - i) := hom_factor hf hf0 hG
  refine ⟨monomial (pad s m) 1 * Q, ?_, bound_mul s m Q, ?_⟩
  · have hdeg := pad_degree s m
    have h := (isHomogeneous_monomial (1 : ℂ) (rfl : (pad s m).degree = _)).mul hQ
    convert h using 1 <;> omega
  · have hpow : A (coordProd s) ^ m ≠ 0 := by
      rw [← map_pow, coord_pow]
      exact map_ne (mon_ne _)
    apply mul_right_cancel₀ hpow
    rw [lift_cancel, ← Nat.add_sub_of_le ha, pow_add]
    calc
      A (f * Q) = A (f * g') * A (coordProd s) ^ (m - a) := by
        simp [Q, map_mul, mul_assoc]
      _ = _ := by rw [← hz, mul_assoc]

private theorem clear_cochain {p i d : ℕ} (hp : 1 ≤ p) (f : S) (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (z : Face p → K)
    (hz : ∀ s, z s ∈ twistedSections (Ideal.span {f}) ((d : ℤ) - i) s) :
    ∃ (m : ℕ) (P : Face p → S), i ≤ m ∧
    (∀ s, (P s).IsHomogeneous (3 * m - i)) ∧ (∀ s, Bound s m (P s)) ∧
    (∀ s, lift f m (P s) = z s) := by
  classical
  letI : Finite (Face p) := Finite.of_injective (fun s : Face p => (s : Fin p → Fin 3))
    DFunLike.coe_injective
  letI := Fintype.ofFinite (Face p)
  choose a e g hg hgh he hz using hz
  let m := i + Finset.univ.sup a
  have hm : i ≤ m := Nat.le_add_right ..
  have hpm : i ≤ p * m := hm.trans (by simpa using Nat.mul_le_mul_right m hp)
  have hs (s : Face p) : a s ≤ m :=
    (Finset.le_sup (f := a) (Finset.mem_univ s)).trans (Nat.le_add_left ..)
  choose P hPh hPb hPz using fun s =>
    clear_sections s f (z s) hf hf0 m (a s) (e s) (g s) (hs s) hpm (hg s) (hgh s) (he s) (hz s)
  exact ⟨m, P, hm, hPh, hPb, hPz⟩

private noncomputable def delta {p : ℕ} (b : Face p → S) : Face (p + 1) → S :=
  fun s => ∑ j : Fin (p + 1), (-1) ^ (j : ℕ) * b ((Fin.succAboveOrderEmb j).trans s)

private theorem lift_delta {p : ℕ} (f : S) (m : ℕ) (b : Face p → S) (s : Face (p+1)) :
    cechDifferential (fun t => lift f m (b t)) s = lift f m (delta b s) := by
  simp only [cechDifferential, lift, delta, map_sum, map_mul, map_pow, map_neg, map_one,
    Finset.sum_mul, mul_assoc]

private abbrev edge (j : Fin 3) : Face 2 := Fin.succAboveOrderEmb j

private theorem edge_mem (j k : Fin 3) : k ∈ Set.range (edge j) ↔ k ≠ j := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Fin.succAbove_ne j a
  · intro h
    exact Fin.exists_succAbove_eq h

private theorem edge_surj (s : Face 2) : ∃ j, edge j = s := by
  have h := s.strictMono (show (0 : Fin 2) < 1 by decide)
  generalize h0 : s 0 = a at h
  generalize h1 : s 1 = b at h
  fin_cases a <;> fin_cases b <;> try (exfalso; revert h; decide)
  · refine ⟨2, DFunLike.ext _ _ ?_⟩
    intro j
    fin_cases j
    · exact h0.symm
    · exact h1.symm
  · refine ⟨1, DFunLike.ext _ _ ?_⟩
    intro j
    fin_cases j
    · exact h0.symm
    · exact h1.symm
  · refine ⟨0, DFunLike.ext _ _ ?_⟩
    intro j
    fin_cases j
    · exact h0.symm
    · exact h1.symm

private theorem edge_inj : Function.Injective edge := by
  intro j k h
  by_contra hn
  exact (edge_mem j j).mp (h ▸ (edge_mem k j).mpr hn) rfl

private noncomputable def missing (s : Face 2) : Fin 3 := (edge_surj s).choose

private theorem edge_missing (s : Face 2) : edge (missing s) = s := (edge_surj s).choose_spec
private theorem missing_edge (j : Fin 3) : missing (edge j) = j := edge_inj (edge_missing _)

private theorem top_unique (s : Face 3) : s = topFace := by
  have h (t : Face 3) := Finset.orderEmbOfFin_unique'
    (s := (Finset.univ : Finset (Fin 3))) (by simp : (Finset.univ : Finset (Fin 3)).card = 3)
    (f := t) (fun _ => Finset.mem_univ _)
  exact (h s).trans (h topFace).symm

private theorem vertex_mem (s : Face 1) (j : Fin 3) : j ∈ Set.range s ↔ j = s 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Subsingleton.elim k (0 : Fin 1)]
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem delta_top (b : Face 2 → S) :
    delta b topFace = b (edge 0) - b (edge 1) + b (edge 2) := by
  have h (j : Fin 3) : (edge j).trans topFace = edge j := DFunLike.ext _ _ (fun _ => rfl)
  simp [delta, Fin.sum_univ_three, h, sub_eq_add_neg]

private theorem delta_edge (b : Fin 3 → S) (j : Fin 3) :
    delta (fun s : Face 1 => b (s 0)) (edge j) =
      b ((edge j) 1) - b ((edge j) 0) := by
  unfold delta
  rw [Fin.sum_univ_two (f := fun j' : Fin 2 =>
    (-1 : S) ^ (j' : ℕ) * b (((Fin.succAboveOrderEmb j').trans (edge j)) 0))]
  change (-1 : S)^0 * b ((edge j) 1) + (-1 : S)^1 * b ((edge j) 0) = _
  simp [sub_eq_add_neg]

private noncomputable def mask (B : E → Prop) (P : S) : S := by
  classical
  exact ∑ e ∈ P.support.filter B, monomial e (coeff e P)

private theorem coeff_mask (B : E → Prop) (P : S) (e : E) :
    coeff e (mask B P) = @ite ℂ (B e) (Classical.propDecidable _) (coeff e P) 0 := by
  classical
  simp only [mask, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases h : B e
  · simp only [h, and_true, if_true]
    split_ifs with he
    · rfl
    · exact (notMem_support_iff.mp he).symm
  · simp [h]

private theorem mask_hom {P : S} {q : ℕ} (h : P.IsHomogeneous q) (B : E → Prop) :
    (mask B P).IsHomogeneous q := by
  classical
  apply hom_of_coeff
  intro e he
  simp [coeff_mask, h.coeff_eq_zero he]

-- Split the polynomial complex by Laurent exponent, using the first eligible
-- vertex as the anchor for the coefficient in that exponent.
private theorem exact_one (m q : ℕ) (P : Face 2 → S)
    (hP : ∀ s, (P s).IsHomogeneous q) (hB : ∀ s, Bound s m (P s))
    (hc : delta P topFace = 0) :
    ∃ T : Face 1 → S, (∀ s, (T s).IsHomogeneous q) ∧ (∀ s, Bound s m (T s)) ∧ delta T = P := by
  classical
  let lo (j : Fin 3) (e : E) := e j < m
  let B0 : E → Prop := fun e => ¬ lo 0 e
  let B1 : E → Prop := fun e => lo 0 e ∧ ¬ lo 1 e
  let B2 : E → Prop := fun e => lo 0 e ∧ lo 1 e
  let U := -mask B1 (P (edge 2)) - mask B2 (P (edge 1))
  let V := mask B0 (P (edge 2)) - mask B2 (P (edge 0))
  let W := mask B0 (P (edge 1)) + mask B1 (P (edge 0))
  let v : Fin 3 → S := ![U, V, W]
  have hrel : P (edge 0) - P (edge 1) + P (edge 2) = 0 := (delta_top P).symm.trans hc
  have hz (e : E) (j : Fin 3) (hj : lo j e) : coeff e (P (edge j)) = 0 :=
    hB _ e j (fun h => (edge_mem j j).mp h rfl) hj
  have hvh (j : Fin 3) : (v j).IsHomogeneous q := by
    fin_cases j
    · exact (mask_hom (hP _) _).neg.sub (mask_hom (hP _) _)
    · exact (mask_hom (hP _) _).sub (mask_hom (hP _) _)
    · exact (mask_hom (hP _) _).add (mask_hom (hP _) _)
  have hvb (k j : Fin 3) (e : E) (hjk : j ≠ k) (hj : lo j e) : coeff e (v k) = 0 := by
    have z0 := hz e 0
    have z1 := hz e 1
    have z2 := hz e 2
    fin_cases k <;> fin_cases j <;> try contradiction
    all_goals
      by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;> by_cases h2 : lo 2 e <;>
        simp_all [v, U, V, W, B0, B1, B2, coeff_mask, coeff_add, coeff_sub, coeff_neg]
  have hvd : V - U = P (edge 2) ∧ W - U = P (edge 1) ∧ W - V = P (edge 0) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext e
    all_goals
      have h := congrArg (coeff e) hrel
      simp only [coeff_add, coeff_sub, coeff_zero] at h
      by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;>
        simp [U, V, W, coeff_add, coeff_sub, coeff_neg, coeff_mask, B0, B1, B2, h0, h1] <;>
        first | (linear_combination (norm := ring) h; done) | linear_combination (norm := ring) -h
  refine ⟨fun s => v (s 0), fun s => hvh (s 0), ?_, ?_⟩
  · intro s e j hj hjm
    exact hvb (s 0) j e (fun h => hj ((vertex_mem s j).mpr h)) hjm
  · funext s
    obtain ⟨j, rfl⟩ := edge_surj s
    rw [delta_edge]
    fin_cases j
    · exact hvd.2.2
    · exact hvd.2.1
    · exact hvd.1

private theorem exact_two (m : ℕ) (P : Face 3 → S)
    (hP : ∀ s, (P s).IsHomogeneous (3 * m - 2)) :
    ∃ T : Face 2 → S, (∀ s, (T s).IsHomogeneous (3 * m - 2)) ∧
      (∀ s, Bound s m (T s)) ∧ delta T = P := by
  classical
  let lo (j : Fin 3) (e : E) := e j < m
  let B0 : E → Prop := fun e => ¬ lo 0 e
  let B1 : E → Prop := fun e => lo 0 e ∧ ¬ lo 1 e
  let B2 : E → Prop := fun e => lo 0 e ∧ lo 1 e ∧ ¬ lo 2 e
  let F := P topFace
  let v : Fin 3 → S := ![mask B0 F, -mask B1 F, mask B2 F]
  have hvh (j : Fin 3) : (v j).IsHomogeneous (3 * m - 2) := by
    fin_cases j
    · exact mask_hom (hP _) _
    · exact (mask_hom (hP _) _).neg
    · exact mask_hom (hP _) _
  have hvb (j : Fin 3) (e : E) (hj : lo j e) : coeff e (v j) = 0 := by
    fin_cases j
    · change lo 0 e at hj
      simp [v, B0, coeff_mask, hj]
    · change lo 1 e at hj
      simp [v, B1, coeff_neg, coeff_mask, hj]
    · change lo 2 e at hj
      simp [v, B2, coeff_mask, hj]
  refine ⟨fun s => v (missing s), fun s => hvh (missing s), ?_, ?_⟩
  · intro s e j hj hlt
    rw [← edge_missing s] at hj
    have h : j = missing s := by simpa [edge_mem] using hj
    subst j
    exact hvb _ _ hlt
  · funext s
    rw [top_unique s, delta_top]
    simp only [missing_edge]
    change mask B0 F - (-mask B1 F) + mask B2 F = F
    ext e
    by_cases h0 : lo 0 e <;> by_cases h1 : lo 1 e <;> by_cases h2 : lo 2 e <;>
      simp [coeff_add, coeff_sub, coeff_neg, coeff_mask, B0, B1, B2, h0, h1, h2]
    have hz := (hP topFace).coeff_eq_zero (d := e) (by
      rw [degree_three]
      dsimp [lo] at h0 h1 h2
      omega)
    exact hz.symm

private theorem plane_vanish (f : S) (d i : ℕ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (hi : 1 ≤ i) : CohomologyVanishes (Ideal.span {f}) ((d : ℤ) - i) i := by
  classical
  intro c hc hdc
  by_cases hsmall : i ≤ 2
  · obtain ⟨m, P, hm, hP, hB, hLift⟩ :=
      clear_cochain (p := i + 1) (by omega) f hf hf0 c hc
    have hzero (s : Face (i + 1 + 1)) : delta P s = 0 := by
      apply lift_inj hf0 m
      rw [← lift_delta, lift_zero, show (fun t => lift f m (P t)) = c from funext hLift]
      have h := congrFun hdc s
      change cechDifferential c s = 0 at h
      exact h
    have hx : ∃ T : Face i → S, (∀ s, (T s).IsHomogeneous (3 * m - i)) ∧
        (∀ s, Bound s m (T s)) ∧ delta T = P := by
      have h : i = 1 ∨ i = 2 := by omega
      rcases h with rfl | rfl
      · exact exact_one m _ P hP hB (hzero topFace)
      · exact exact_two m P hP
    obtain ⟨T, hT, hTB, hδ⟩ := hx
    refine ⟨fun s => lift f m (T s), fun s => lift_sections s f _ hf ?_ (hT s) (hTB s), ?_⟩
    · exact hm.trans (by simpa using Nat.mul_le_mul_right m hi)
    · funext s
      rw [lift_delta, hδ, hLift]
  · refine ⟨0, ?_, ?_⟩
    · intro s
      exact ⟨1, d, 0, Ideal.zero_mem _, isHomogeneous_zero _ _ _, by simp, by simp⟩
    · funext s
      have := Fin.le_of_embedding s.toEmbedding
      omega

end PlaneCech

theorem OMA.solution : OMA.R_eisenbud_goto_smooth_projective_varieties_R1.H1 := by
  intro I d _ _ _ _ _ _ h i hi
  obtain ⟨f, hf0, hf, rfl⟩ := h
  exact PlaneCech.plane_vanish f d i hf hf0 hi
