import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro F E _ _ _ f d r s _ hr hs hr' hs' hd hc
  obtain ⟨a, ha⟩ := hr'.exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_map])).ne'
  rw [eval_map_algebraMap] at ha
  let φ := (aeval a : F[X] →ₐ[F] E).toRingHom
  have hzero : φ r = 0 := ha
  have hn := hc.map φ
  rw [hzero, isCoprime_zero_left] at hn
  have hres : φ (f.resultant (s.map C)) = 0 := by
    obtain ⟨q,hq⟩ := hd
    rw [hq, map_mul, hzero, zero_mul]
  have eq : φ.comp C = algebraMap F E := RingHom.ext fun x => aeval_C a x
  rw [← resultant_map_map, Polynomial.map_map, eq, natDegree_map, resultant_comm,
    ← natDegree_map (p := s) (algebraMap F E),
    resultant_eq_prod_eval _ _ _ (natDegree_map_le) hs',
    (hs.map (algebraMap F E)).leadingCoeff, one_pow, one_mul] at hres
  have hprod := (mul_eq_zero.mp hres).resolve_left (by simp)
  obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  exact ⟨a, z, hn.ne_zero, (eval_map φ z).symm.trans hz⟩
