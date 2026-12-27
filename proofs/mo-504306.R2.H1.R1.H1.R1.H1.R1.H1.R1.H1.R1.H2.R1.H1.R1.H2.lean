import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open NumberField UniqueFactorizationMonoid

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ n hn
  let I : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hI : I = Ideal.span {(n.natAbs : 𝓞 K)} := by
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun a : 𝓞 K => Ideal.span {a}) (by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : 𝓞 K)) h)
    · have he : (n : 𝓞 K) = -(n.natAbs : 𝓞 K) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun z : ℤ => (z : 𝓞 K)) h
      unfold I
      rw [he, Ideal.span_singleton_neg]
  have hpos : 0 < I.radical.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    intro h
    have hbot := eq_bot_iff.mpr (Ideal.le_radical.trans h.le : I ≤ ⊥)
    rw [hI, Ideal.span_singleton_eq_bot] at hbot
    exact hn (Int.natAbs_eq_zero.mp (by exact_mod_cast hbot))
  apply Nat.le_of_dvd hpos
  apply (exists_dvd_pow_iff_radical_dvd (Int.natAbs_ne_zero.mpr hn)).mp
  obtain ⟨e, he⟩ := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  have h := Ideal.absNorm_dvd_absNorm_of_le he
  rw [map_pow] at h
  refine ⟨e, dvd_trans ?_ h⟩
  rw [hI, Ideal.absNorm_span_natCast]
  exact dvd_pow_self _ Module.finrank_pos.ne'
