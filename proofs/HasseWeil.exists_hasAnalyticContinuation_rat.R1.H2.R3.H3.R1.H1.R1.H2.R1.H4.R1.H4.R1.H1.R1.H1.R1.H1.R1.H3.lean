import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace GroupGen

private theorem generate (p : ℕ) [Fact p.Prime] (g n : ℕ) (hn : 0 < n) :
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    let S := MonoidAlgebra (ZMod (p ^ n)) G
    let Y := Set.range (fun a : G => MonoidAlgebra.of (ZMod (p ^ n)) G a - 1)
    Subring.closure Y = ⊤ ∧ ∀ x : S, ∃ k : ℕ, x - k ∈ Ideal.span Y := by
  intro G S Y
  letI : NeZero (p ^ n) :=
    ⟨(lt_trans Nat.zero_lt_one (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)).ne'⟩
  have hall (x : S) : x ∈ Subring.closure Y ∧ ∃ k : ℕ, x - k ∈ Ideal.span Y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨(Subring.closure Y).zero_mem, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx.2
      obtain ⟨j, hj⟩ := hy.2
      refine ⟨(Subring.closure Y).add_mem hx.1 hy.1, i + j, ?_⟩
      rw [Nat.cast_add, add_sub_add_comm]
      exact (Ideal.span Y).add_mem hi hj
    | single a r =>
      have ha : MonoidAlgebra.of (ZMod (p ^ n)) G a - 1 ∈ Y := ⟨a, rfl⟩
      have hu : MonoidAlgebra.of (ZMod (p ^ n)) G a ∈ Subring.closure Y := by
        simpa only [sub_add_cancel] using
          (Subring.closure Y).add_mem (Subring.subset_closure ha) (Subring.closure Y).one_mem
      have hr : algebraMap (ZMod (p ^ n)) S r = (r.val : S) := by
        rw [← map_natCast (algebraMap (ZMod (p ^ n)) S) r.val, ZMod.natCast_zmod_val]
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of, hr]
      refine ⟨(Subring.closure Y).mul_mem (natCast_mem _ _) hu, r.val, ?_⟩
      simpa only [mul_sub, mul_one] using
        (Ideal.span Y).mul_mem_left (r.val : S) (Ideal.subset_span ha)
  exact ⟨top_unique fun x _ => (hall x).1, fun x => (hall x).2⟩

end GroupGen

namespace DiamondLocal

open IsLocalRing

private theorem identify (p : ℕ) [Fact p.Prime] (g n : ℕ) (hn : 0 < n) :
    let G := Fin g → Multiplicative (ZMod (p ^ n))
    let S := MonoidAlgebra (ZMod (p ^ n)) G
    let Y := Set.range (fun a : G => MonoidAlgebra.of (ZMod (p ^ n)) G a - 1)
    ∃ (_ : IsLocalRing S) (_ : Finite S),
      maximalIdeal S = Ideal.span (insert (p : S) Y) ∧
      p ≤ Nat.card (ResidueField S) ∧ Subring.closure Y = ⊤ := by
  classical
  intro G S Y
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : Finite S := by
    refine Finite.of_injective (fun x : S => (x.coeff : G → ZMod (p ^ n))) ?_
    rintro ⟨x⟩ ⟨y⟩ h
    congr 1
    exact Finsupp.ext (congrFun h)
  obtain ⟨hgen,hnum⟩ := GroupGen.generate p g n hn
  have kill (a : G) : a ^ (p ^ n) = 1 := by
    funext i
    rw [Pi.pow_apply, Pi.one_apply]
    change Multiplicative.ofAdd (Multiplicative.toAdd (a i)) ^ (p ^ n) = 1
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hp : (p : S) ^ n = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ n)) S),
      ZMod.natCast_self, map_zero]
  let J : Ideal S := Ideal.span (insert (p : S) Y)
  have uniq (M : Ideal S) (hm : M.IsMaximal) : M = J := by
    letI : M.IsMaximal := hm
    let π := Ideal.Quotient.mk M
    have hpm : (p : S) ∈ M := hm.isPrime.mem_of_pow_mem n (hp ▸ M.zero_mem)
    haveI : CharP (S ⧸ M) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
    have hy : Ideal.span Y ≤ M := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, sub_eq_zero]
      apply iterateFrobenius_inj (S ⧸ M) p n
      change π (MonoidAlgebra.of (ZMod (p ^ n)) G a) ^ (p ^ n) = (1 : S ⧸ M) ^ (p ^ n)
      rw [← map_pow, ← map_pow, kill, map_one, map_one, one_pow]
    apply le_antisymm
    · intro x hx
      obtain ⟨k,hk⟩ := hnum x
      have hk' : (k : S) ∈ M := by
        simpa only [sub_sub_cancel] using M.sub_mem hx (hy hk)
      have hdiv : p ∣ k := by
        rw [← CharP.cast_eq_zero_iff (S ⧸ M) p, ← map_natCast π]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hk'
      have hjk : (k : S) ∈ J := J.mem_of_dvd (Nat.cast_dvd_cast hdiv)
        (Ideal.subset_span (Set.mem_insert _ _))
      have hj : Ideal.span Y ≤ J := Ideal.span_mono (Set.subset_insert _ _)
      simpa only [sub_add_cancel] using J.add_mem (hj hk) hjk
    · apply Ideal.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact hpm
      · exact hy (Ideal.subset_span h)
  obtain ⟨M,hM⟩ := Ideal.exists_maximal S
  letI : IsLocalRing S := IsLocalRing.of_unique_max_ideal
    ⟨M,hM,fun I hI => (uniq I hI).trans (uniq M hM).symm⟩
  have he := uniq (maximalIdeal S) (inferInstance)
  refine ⟨inferInstance,inferInstance,he,?_,hgen⟩
  haveI : Finite (ResidueField S) := Finite.of_surjective (residue S) residue_surjective
  haveI : CharP (ResidueField S) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (residue S), residue_eq_zero_iff, he]
      exact Ideal.subset_span (Set.mem_insert _ _))
  have h := Nat.card_le_card_of_injective (ZMod.castHom (dvd_refl p) (ResidueField S))
    (ZMod.castHom_injective (ResidueField S))
  rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h

end DiamondLocal

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  exact DiamondLocal.identify
