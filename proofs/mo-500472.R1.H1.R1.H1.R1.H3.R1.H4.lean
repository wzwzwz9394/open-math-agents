import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
-- mo-500472.R1.H1.R1.H1.R1.H3.R1.H4 (1 pt; unproved, 0 open PRs, 0 lease overlap)
-- Take E := q.SplittingField, pick a root t ∈ E of q, and set a := g(t), z := h(t).
-- Coprimality of q with d(g) gives d(a) ≠ 0, and divisibility q ∣ f(g, h) gives f(a, z) = 0.

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro F _ f d g h q _ _ hqSep hqDeg hqSol hDvd hCoprime
  have hGal : IsGalois F q.SplittingField := IsGalois.of_separable_splitting_field hqSep
  have hdeg : (q.map (algebraMap F q.SplittingField)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact Polynomial.degree_ne_of_natDegree_ne hqDeg.ne'
  obtain ⟨t, ht⟩ := Polynomial.Splits.exists_eval_eq_zero (Polynomial.SplittingField.splits q) hdeg
  have htq : aeval t q = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hcomp : (aeval (R := F) t).toRingHom.comp (aeval (R := F) g).toRingHom =
      (aeval (R := F) (aeval t g)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c; simp
    · simp
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, hGal, hqSol,
    aeval t g, aeval t h, ?_, ?_⟩
  · intro ha
    obtain ⟨u, v, huv⟩ := hCoprime
    have h1 := congrArg (aeval t) huv
    simp only [map_add, map_mul, map_one, htq, mul_zero, zero_add] at h1
    have hdg : aeval t (aeval g d) = aeval (aeval t g) d :=
      RingHom.congr_fun hcomp d
    rw [hdg, ha, mul_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨s, hs⟩ := hDvd
    have h0 := congrArg (aeval t) hs
    rw [map_mul, htq, zero_mul] at h0
    have heval : f.eval₂ (aeval (aeval t g)).toRingHom (aeval t h) =
        aeval t (f.eval₂ (aeval g).toRingHom h) := by
      change f.eval₂ (aeval (aeval t g)).toRingHom (aeval t h) =
        (aeval t).toRingHom (f.eval₂ (aeval g).toRingHom h)
      rw [Polynomial.hom_eval₂, hcomp]
      rfl
    rw [heval, h0]
