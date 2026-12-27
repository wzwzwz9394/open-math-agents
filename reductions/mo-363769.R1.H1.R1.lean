import OMAReductions.R_mo_363769_R1

/-!
A finite interpolation criterion for pluricanonical nonvanishing.

Separate the local analytic question (pointwise closedness of families
under a continuous envelope) from the geometric problem of fitting
finitely many gluing equations to arbitrary precision. The power,
normalizing point and envelope must be fixed before asking for the
finite approximations. The coordinates on different charts may vary
independently until the finite tests are imposed.
-/

-- Credit: @Falcury

namespace OMA.R_mo_363769_R1_H1_R1

open scoped ContDiff
open OMA.S_mo_363769

lemma compact_zero {Y I : Type} [TopologicalSpace Y]
    {s : Set Y} (hs : IsCompact s) (f : I → Y → ℂ) (hc : ∀ i, Continuous (f i))
    (fit : ∀ (k : ℕ) (u : Finset I), ∃ x ∈ s, ∀ i ∈ u, ‖f i x‖ ≤ 1 / (k + 1 : ℝ)) :
    ∃ x ∈ s, ∀ i, f i x = 0 := by
  classical
  let t : I × ℕ → Set Y := fun p => {x | ‖f p.1 x‖ ≤ 1 / (p.2 + 1 : ℝ)}
  have closed (p : I × ℕ) : IsClosed (t p) :=
    isClosed_le (hc p.1).norm continuous_const
  have finite (v : Finset (I × ℕ)) : (s ∩ ⋂ p ∈ v, t p).Nonempty := by
    obtain ⟨x, hx, bound⟩ := fit (v.sup Prod.snd) (v.image Prod.fst)
    refine ⟨x, hx, Set.mem_iInter₂.mpr ?_⟩
    intro p hp
    have le : p.2 ≤ v.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
    exact (bound p.1 (Finset.mem_image_of_mem _ hp)).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1))
  obtain ⟨x, hx, ht⟩ := hs.inter_iInter_nonempty t closed finite
  refine ⟨x, hx, fun i => ?_⟩
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
  exact (not_le_of_gt hk) (Set.mem_iInter.mp ht (i,k))

lemma compact_envelope {n : ℕ} (U : Set (Cn n)) (B : Cn n → ℝ)
    (hc : IsClosed {g : Cn n → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z}) :
    IsCompact {g : Cn n → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z} := by
  let D := fun z => Metric.closedBall (0 : ℂ) (B z)
  have hcpt : IsCompact {g : Cn n → ℂ | ∀ z, g z ∈ D z} :=
    isCompact_pi_infinite (s := D) (fun _ => isCompact_closedBall _ _)
  apply hcpt.of_isClosed_subset hc
  intro g hg z
  simpa only [D, Metric.mem_closedBall, dist_zero_right] using hg.2 z

/-- A local normal-family assertion in the product topology. Bounds
outside U constrain only the corresponding independent coordinates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Cn n)), IsOpen U → ∀ B : Cn n → ℝ, ContinuousOn B U →
    IsClosed {g : Cn n → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z}

/-- Uniformly controlled interpolation at finitely many overlap points. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (n m : ℕ) (e : Charts X n m), ComplexAtlas e →
  ∀ w h : Potentials n m, Kahler e w → CanonicalWeights e h → Nef e w h → ZeroTopIntegral e h →
  ∃ p : ℕ, 0 < p ∧ ∃ i₀, ∃ z₀ ∈ (e i₀).target, ∃ B : Potentials n m,
    (∀ i, ContinuousOn (B i) (e i).target) ∧
    ∀ (k : ℕ) (s : Finset {q : Fin m × Cn n × Fin m //
      q.2.1 ∈ (e q.1).target ∧ (e q.1).symm q.2.1 ∈ (e q.2.2).source}),
    ∃ G : Fin m → Cn n → ℂ,
      (∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧ ∀ z, ‖G i z‖ ≤ B i z) ∧ G i₀ z₀ = 1 ∧
      ∀ q ∈ s,
        let i := q.val.1
        let z := q.val.2.1
        let j := q.val.2.2
        ‖G i z - G j (e j ((e i).symm z)) *
          LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p‖ ≤ 1 / (k + 1 : ℝ)

theorem main : H1 → H2 → OMA.R_mo_363769_R1.H1 := by
  intro normal approx X _ _ _ _ n m e atlas w h kw ch nef zero
  obtain ⟨p,hp,i₀,z₀,hz₀,B,hB,fit⟩ := approx X n m e atlas w h kw ch nef zero
  let S := fun i => {g : Cn n → ℂ | ContDiffOn ℂ ω g (e i).target ∧ ∀ z, ‖g z‖ ≤ B i z}
  have compact (i : Fin m) : IsCompact (S i) :=
    compact_envelope _ _ (normal n _ (e i).open_target _ (hB i))
  let T := {G : Fin m → Cn n → ℂ | ∀ i, G i ∈ S i}
  have ct : IsCompact T := isCompact_pi_infinite (s := S) compact
  have ev (i : Fin m) (z : Cn n) : Continuous (fun G : Fin m → Cn n → ℂ => G i z) :=
    (continuous_apply z).comp (continuous_apply i)
  have anchor : IsClosed {G : Fin m → Cn n → ℂ | G i₀ z₀ = 1} :=
    isClosed_eq (ev i₀ z₀) continuous_const
  let I := {q : Fin m × Cn n × Fin m //
      q.2.1 ∈ (e q.1).target ∧ (e q.1).symm q.2.1 ∈ (e q.2.2).source}
  let f := fun (q : I) (G : Fin m → Cn n → ℂ) =>
    let i := q.val.1
    let z := q.val.2.1
    let j := q.val.2.2
    G i z - G j (e j ((e i).symm z)) *
      LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p
  have cont (q : I) : Continuous (f q) := by
    exact (ev _ _).sub ((ev _ _).mul continuous_const)
  obtain ⟨G, ⟨hG, hg⟩, glue⟩ := compact_zero (ct.inter_right anchor) f cont (by
    intro k s
    obtain ⟨g,ha,hb,hc⟩ := fit k s
    exact ⟨g,⟨ha,hb⟩,hc⟩)
  refine ⟨p,hp,G,fun i => ⟨(hG i).1,?_⟩,i₀,z₀,hz₀,?_⟩
  · intro z hz j hj
    exact sub_eq_zero.mp (glue ⟨(i,z,j),hz,hj⟩)
  · change G i₀ z₀ = 1 at hg
    rw [hg]
    exact one_ne_zero

end OMA.R_mo_363769_R1_H1_R1
