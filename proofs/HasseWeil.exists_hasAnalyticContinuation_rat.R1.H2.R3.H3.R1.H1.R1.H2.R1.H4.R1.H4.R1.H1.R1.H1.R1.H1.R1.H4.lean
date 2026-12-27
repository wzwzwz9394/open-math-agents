import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace PowerGen

open IsLocalRing
open scoped Padic

-- A subring containing the generators and representatives of the residue classes
-- maps onto every quotient by a positive power of the ideal.
private theorem approximate {R : Type} [CommRing R] (I : Ideal R) (s : Set R)
    (hspan : Ideal.span s = I) (hres : ∀ b : R, ∃ k : ℕ, b - k ∈ I)
    (T : Subring R) (hT : s ⊆ T) (n : ℕ) (hn : 1 ≤ n) :
    ∀ b : R, ∃ t ∈ T, b - t ∈ I ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro b
    obtain ⟨k, hk⟩ := hres b
    exact ⟨(k : R), natCast_mem T k, by rwa [pow_one]⟩
  | succ n _ ih =>
    have step (x : R) (hx : x ∈ Ideal.span s) :
        ∀ r : R, ∃ t ∈ T, r * x - t ∈ I ^ (n + 1) := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro r
        obtain ⟨t, ht, he⟩ := ih r
        refine ⟨t * x, T.mul_mem ht (hT hx), ?_⟩
        rw [← sub_mul, pow_succ]
        have hxI : x ∈ I := by rw [← hspan]; exact Ideal.subset_span hx
        exact Ideal.mul_mem_mul he hxI
      | zero =>
        intro r
        exact ⟨0, T.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        intro r
        obtain ⟨t, ht, he⟩ := hx r
        obtain ⟨u, hu, hf⟩ := hy r
        refine ⟨t + u, T.add_mem ht hu, ?_⟩
        rw [mul_add, add_sub_add_comm]
        exact (I ^ (n + 1)).add_mem he hf
      | smul a x _ hx =>
        intro r
        rw [smul_eq_mul, ← mul_assoc]
        exact hx (r * a)
    intro b
    obtain ⟨k, hk⟩ := hres b
    rw [← hspan] at hk
    obtain ⟨t, ht, he⟩ := step (b - k) hk 1
    rw [one_mul, sub_sub] at he
    exact ⟨(k : R) + t, T.add_mem (natCast_mem T k) ht, he⟩

private theorem generate (p : ℕ) [Fact p.Prime] (g n : ℕ) (hn : 0 < n) :
    let B := MvPowerSeries (Fin g) ℤ_[p]
    Ideal.span (insert (p : B) (Set.range (MvPowerSeries.X : Fin g → B))) = maximalIdeal B →
    (∀ b : B, ∃ k : ℕ, b - k ∈ maximalIdeal B) →
    ∀ S : Subring (B ⧸ maximalIdeal B ^ n),
      (∀ i : Fin g, Ideal.Quotient.mk (maximalIdeal B ^ n) (MvPowerSeries.X i) ∈ S) →
      S = ⊤ := by
  intro B hspan hres S hX
  let T : Subring B := S.comap (Ideal.Quotient.mk (maximalIdeal B ^ n))
  have hT : insert (p : B) (Set.range (MvPowerSeries.X : Fin g → B)) ⊆ (T : Set B) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact natCast_mem T p
    · exact hX i
  apply (Subring.eq_top_iff' S).mpr
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht, he⟩ := approximate (maximalIdeal B) _ hspan hres T hT n hn b
  rw [Ideal.Quotient.eq.mpr he]
  exact Subring.mem_comap.mp ht

end PowerGen

namespace PowerSurj

open IsLocalRing
open scoped Padic

private theorem power_mem {R : Type} [CommRing R] {I : Ideal R} {p : ℕ}
    (hp : (p : R) ∈ I) {x : R} (hx : x ∈ I) (n : ℕ) :
    (x + 1) ^ (p ^ n) - 1 ∈ I ^ n := by
  have hx' : Ideal.Quotient.mk I (x + 1) = 1 := by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_one, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p, pow_mul, ← mul_geom_sum, pow_succ I]
    refine Ideal.mul_mem_mul ih ?_
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_sum, map_pow, hx', one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem.mpr hp]

private theorem cover {R : Type} [CommRing R] (m g : ℕ) (hm : 1 < m)
    (hm0 : (m : R) = 0) (x : Fin g → R) (hx : ∀ i, (x i + 1) ^ m = 1)
    (gen : ∀ S : Subring R, (∀ i, x i ∈ S) → S = ⊤) :
    ∃ φ : MonoidAlgebra (ZMod m) (Fin g → Multiplicative (ZMod m)) →+* R,
      Function.Surjective φ := by
  haveI : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  haveI : Fact (1 < m) := ⟨hm⟩
  let ψ : (Fin g → Multiplicative (ZMod m)) →* R :=
    { toFun := fun a => ∏ i, (x i + 1) ^ (a i).toAdd.val
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [Pi.mul_apply, toAdd_mul, ZMod.val_add]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro i _
        rw [← pow_eq_pow_mod _ (hx i), pow_add] }
  let φ := MonoidAlgebra.liftNCRingHom (ZMod.castHom (ringChar.dvd hm0) R) ψ
    (fun _ _ => Commute.all _ _)
  refine ⟨φ, RingHom.range_eq_top.mp (gen φ.range ?_)⟩
  intro i
  let e : Fin g → Multiplicative (ZMod m) :=
    fun j => Multiplicative.ofAdd (if j = i then 1 else 0)
  have he : ψ e = x i + 1 := by
    change (∏ j, (x j + 1) ^ (if j = i then (1 : ZMod m) else 0).val) = x i + 1
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [ZMod.val_one]
    · intro j _ hj
      simp [hj]
  have h : x i + 1 ∈ φ.range := by
    refine ⟨MonoidAlgebra.single e 1, ?_⟩
    dsimp only [φ]
    rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, he]
  simpa only [add_sub_cancel_right] using φ.range.sub_mem h φ.range.one_mem

private theorem surject (p : ℕ) [Fact p.Prime] (g n : ℕ) (hn : 0 < n)
    (gen : ∀ S : Subring (MvPowerSeries (Fin g) ℤ_[p] ⧸
        maximalIdeal (MvPowerSeries (Fin g) ℤ_[p]) ^ n),
      (∀ i, Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin g) ℤ_[p]) ^ n)
        (MvPowerSeries.X i) ∈ S) → S = ⊤) :
    let B := MvPowerSeries (Fin g) ℤ_[p]
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    ∃ φ : MonoidAlgebra (ZMod (p ^ n)) G →+* B ⧸ maximalIdeal B ^ n,
      Function.Surjective φ := by
  let B := MvPowerSeries (Fin g) ℤ_[p]
  let I := maximalIdeal B
  let q := Ideal.Quotient.mk (I ^ n)
  have hp : (p : B) ∈ I := by
    change (p : MvPowerSeries (Fin g) ℤ_[p]) ∈ maximalIdeal _
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      map_natCast, ← mem_nonunits_iff, ← mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hm : ((p ^ n : ℕ) : B ⧸ I ^ n) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n)
  refine cover (p ^ n) g (one_lt_pow₀ ‹Fact p.Prime›.1.one_lt hn.ne') hm
    (fun i => q (MvPowerSeries.X i)) ?_ gen
  intro i
  have hx : (MvPowerSeries.X i : MvPowerSeries (Fin g) ℤ_[p]) ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have h : q ((MvPowerSeries.X i + 1) ^ (p ^ n)) = 1 :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (power_mem hp hx n)
  simpa only [map_pow, map_add, map_one] using h

end PowerSurj

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro p _ g n hn B G hspan hres
  exact PowerSurj.surject p g n hn (PowerGen.generate p g n hn hspan hres)
