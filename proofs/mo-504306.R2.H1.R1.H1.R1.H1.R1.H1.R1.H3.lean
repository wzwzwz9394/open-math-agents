import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField Module
open scoped BigOperators Polynomial NumberField Matrix

namespace OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H3

def twoGeneratorIdeal {K : Type} [Field K] (θ : 𝓞 K) (p : ℕ) (x : ℤ) : Ideal (𝓞 K) :=
  Ideal.span {(p : 𝓞 K), θ - (x : 𝓞 K)}

def normProductBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ℤ[X]) (θ : 𝓞 K),
    aeval θ f = 0 →
    ∀ x : ℤ, f.eval x ≠ 0 →
      Ideal.absNorm (Ideal.span {θ - (x : 𝓞 K)}).radical ≤
        ∏ p ∈ (f.eval x).natAbs.primeFactors, Ideal.absNorm (twoGeneratorIdeal θ p x)

theorem norm_bound : normProductBound := by
  intro K _ _ f θ hθ x hx
  let J : Ideal (𝓞 K) := Ideal.span {θ - (x : 𝓞 K)}
  let F := (f.eval x).natAbs.primeFactors
  have hle : (∏ p ∈ F, twoGeneratorIdeal θ p x) ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro Q ⟨hQ, hprime⟩
    letI : Q.IsPrime := hprime
    have hmem : θ - (x : 𝓞 K) ∈ Q := hQ (Ideal.subset_span (Set.mem_singleton _))
    let g : 𝓞 K →+* (𝓞 K ⧸ Q) := Ideal.Quotient.mk Q
    have heq : g θ = g (x : 𝓞 K) := by
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have hev : ((f.eval x : ℤ) : 𝓞 K) ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change g ((f.eval x : ℤ) : 𝓞 K) = 0
      have heval := congrArg g hθ
      rw [map_zero, aeval_def, Polynomial.hom_eval₂] at heval
      rw [heq] at heval
      change f.eval₂ (g.comp (algebraMap ℤ (𝓞 K)))
        ((g.comp (algebraMap ℤ (𝓞 K))) x) = 0 at heval
      rw [Polynomial.eval₂_hom] at heval
      exact heval
    have hQ₀ : Q ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hev
      exact hx (Int.cast_injective (hev.trans Int.cast_zero.symm))
    letI : Q.IsMaximal := hprime.isMaximal hQ₀
    obtain ⟨p, n, hn, hpQ, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    have hpm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by
          rw [ne_eq, Ideal.span_singleton_eq_bot]
          exact_mod_cast hp.ne_zero)
    have hcomap : Ideal.span {(p : ℤ)} = Q.comap (Int.castRingHom (𝓞 K)) :=
      hpm.eq_of_le (Ideal.comap_ne_top _ hprime.ne_top)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hpQ)))
    have hdvd : (p : ℤ) ∣ f.eval x := by
      apply Ideal.mem_span_singleton.mp
      rw [hcomap]
      exact hev
    have hpF : p ∈ F := Nat.mem_primeFactors.mpr
      ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hdvd, Int.natAbs_ne_zero.mpr hx⟩
    apply hprime.prod_le.mpr
    refine ⟨p, hpF, Ideal.span_le.mpr ?_⟩
    intro y hy
    rcases hy with rfl | hy
    · exact hpQ
    · rw [Set.mem_singleton_iff.mp hy]
      exact hmem
  have hne : (∏ p ∈ F, twoGeneratorIdeal θ p x) ≠ ⊥ := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpne := (Nat.prime_of_mem_primeFactors hp).ne_zero
    intro h
    have hm : (p : 𝓞 K) ∈ twoGeneratorIdeal θ p x :=
      Ideal.subset_span (Set.mem_insert _ _)
    change twoGeneratorIdeal θ p x = ⊥ at h
    rw [h, Ideal.mem_bot] at hm
    exact hpne (Nat.cast_eq_zero.mp hm)
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle
  have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  simpa only [map_prod] using Nat.le_of_dvd hpos hnorm

end OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H3.norm_bound
