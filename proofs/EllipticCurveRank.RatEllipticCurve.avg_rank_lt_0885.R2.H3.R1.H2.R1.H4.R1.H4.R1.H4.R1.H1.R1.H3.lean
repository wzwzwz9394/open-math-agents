import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open NumberField

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro F L _ _ _ _ _ P hp hu a b ha hb
  letI := hu
  have he := ha.eq_of_isUnramifiedAt hb P.primeCompl_le_nonZeroDivisors
  apply AlgEquiv.ext
  intro x
  obtain ⟨r, s, _, hs⟩ := IsFractionRing.div_surjective (RingOfIntegers L) x
  have hmap (z : RingOfIntegers L) :
      a (algebraMap (RingOfIntegers L) L z) = b (algebraMap (RingOfIntegers L) L z) :=
    congrArg (fun t : RingOfIntegers L => (t : L)) (DFunLike.congr_fun he z)
  rw [← hs, map_div₀, map_div₀, hmap, hmap]
