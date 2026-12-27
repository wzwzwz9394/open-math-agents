import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private noncomputable def aug {G : Type} [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : G →* ℤ) (fun _ _ => Commute.all _ _)

private lemma aug_single {G : Type} [Group G] (g : G) (c : ℤ) :
    aug (MonoidAlgebra.single g c) = c := by
  simp [aug, MonoidAlgebra.liftNCRingHom_single]

private lemma aug_eq_zero_of_mem_I {G : Type} [Group G] {x : MonoidAlgebra ℤ G}
    (hx : x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}) :
    aug x = 0 := by
  have hle :
      Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} ≤
        RingHom.ker (aug (G := G)) := by
    rw [Ideal.span_le]
    rintro z ⟨g, rfl⟩
    simp [RingHom.mem_ker, aug_single]
  exact hle hx

private lemma single_sub_two_not_mem_I {G : Type} [Group G] (y : G) :
    MonoidAlgebra.single y (1 : ℤ) - 2 ∉
      Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} := by
  intro hmem
  have h0 := aug_eq_zero_of_mem_I hmem
  rw [map_sub, aug_single, map_ofNat] at h0
  omega

private lemma coeff_mul_single_sub_two {G : Type} [Group G] (r : MonoidAlgebra ℤ G) (x g : G) :
    (r * (MonoidAlgebra.single x (1 : ℤ) - 2)).coeff g = r.coeff (g * x⁻¹) - 2 * r.coeff g := by
  rw [mul_sub, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    MonoidAlgebra.coeff_mul_single_apply, mul_one]
  have h2 : (r * (2 : MonoidAlgebra ℤ G)).coeff g = 2 * r.coeff g := by
    have : r * (2 : MonoidAlgebra ℤ G) = r + r := by
      rw [mul_two]
    rw [this, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    omega
  rw [h2]

private lemma right_nzd_single_sub_two {G : Type} [Group G] (x : G)
    (r : MonoidAlgebra ℤ G) (hr : r * (MonoidAlgebra.single x (1 : ℤ) - 2) = 0) :
    r = 0 := by
  classical
  have hcoeff : ∀ g : G, r.coeff (g * x⁻¹) = 2 * r.coeff g := by
    intro g
    have h0 : (r * (MonoidAlgebra.single x (1 : ℤ) - 2)).coeff g = 0 := by
      rw [hr]
      simp
    rw [coeff_mul_single_sub_two] at h0
    omega
  let S : ℕ := r.coeff.support.sum (fun g => (r.coeff g).natAbs)
  have hmem_iff : ∀ g : G, g * x⁻¹ ∈ r.coeff.support ↔ g ∈ r.coeff.support := by
    intro g
    simp only [Finsupp.mem_support_iff, hcoeff]
    omega
  have himg : r.coeff.support.image (· * x⁻¹) = r.coeff.support := by
    ext h
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hmem_iff g).mpr hg
    · intro hh
      refine ⟨h * x, ?_, by group⟩
      have := (hmem_iff (h * x)).mp
      rw [mul_assoc, mul_inv_cancel, mul_one] at this
      exact this hh
  have hsum_eq : r.coeff.support.sum (fun g => (r.coeff (g * x⁻¹)).natAbs) = S := by
    have hinj : Set.InjOn (· * x⁻¹) (r.coeff.support : Set G) := by
      intro a _ b _ hab
      exact mul_right_cancel hab
    calc
      r.coeff.support.sum (fun g => (r.coeff (g * x⁻¹)).natAbs)
          = (r.coeff.support.image (· * x⁻¹)).sum (fun h => (r.coeff h).natAbs) := by
            rw [Finset.sum_image hinj]
      _ = S := by rw [himg]
  have hsum_two : r.coeff.support.sum (fun g => (r.coeff (g * x⁻¹)).natAbs) = 2 * S := by
    calc
      r.coeff.support.sum (fun g => (r.coeff (g * x⁻¹)).natAbs)
          = r.coeff.support.sum (fun g => 2 * (r.coeff g).natAbs) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hcoeff g, Int.natAbs_mul]
            rfl
      _ = 2 * S := by rw [← Finset.mul_sum]
  have hS0 : S = 0 := by omega
  ext g
  by_contra hne
  have hg : g ∈ r.coeff.support := Finsupp.mem_support_iff.mpr hne
  have hpos : 0 < (r.coeff g).natAbs := Int.natAbs_pos.mpr hne
  have hle : (r.coeff g).natAbs ≤ S :=
    Finset.single_le_sum (f := fun h => (r.coeff h).natAbs) (fun _ _ => Nat.zero_le _) hg
  omega

private lemma reduce_append_singleton_of_ne_last :
    ∀ (L : List (Bool × Bool)) (p : Bool × Bool),
      FreeGroup.reduce L = L →
      L.getLast? ≠ some (p.1, !p.2) →
      FreeGroup.reduce (L ++ [p]) = L ++ [p] := by
  intro L
  induction L with
  | nil =>
    intro p _ _
    rfl
  | cons a tl ih =>
    intro p hred hlast
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
      simp only [List.cons_append, List.nil_append, FreeGroup.reduce.cons]
      have hcond : ¬ (a.1 = p.1 ∧ a.2 = !p.2) := by
        intro h
        apply hlast
        exact Prod.ext h.1 h.2
      simp [hcond]
    | cons b tl' =>
      have hred_btl : FreeGroup.reduce (b :: tl') = b :: tl' := by
        have hsub : FreeGroup.IsReduced (a :: b :: tl') :=
          FreeGroup.isReduced_iff_reduce_eq.mpr hred
        exact FreeGroup.isReduced_iff_reduce_eq.mp (FreeGroup.isReduced_cons_cons.mp hsub).2
      have hne_ab : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
        intro h
        have hstep := hred
        rw [FreeGroup.reduce.cons, hred_btl] at hstep
        simp [h] at hstep
        have hlen := congrArg List.length hstep
        simp at hlen
        omega
      have hlast_btl : (b :: tl').getLast? ≠ some (p.1, !p.2) := by
        simpa using hlast
      have hih := ih p hred_btl hlast_btl
      change FreeGroup.reduce (a :: ((b :: tl') ++ [p])) = a :: ((b :: tl') ++ [p])
      rw [FreeGroup.reduce.cons, hih]
      simp [hne_ab]

private lemma toWord_mul_mk_singleton (u : FreeGroup Bool) (b sign : Bool)
    (h : u.toWord.getLast? ≠ some (b, !sign)) :
    (u * FreeGroup.mk [(b, sign)]).toWord = u.toWord ++ [(b, sign)] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  exact reduce_append_singleton_of_ne_last u.toWord (b, sign) (FreeGroup.reduce_toWord u) h

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ I hore x y hφ
  classical
  let φ : FreeGroup Bool →* G := FreeGroup.lift (fun b : Bool => if b then x else y)
  let a : MonoidAlgebra ℤ G := MonoidAlgebra.single x (1 : ℤ) - 2
  let b : MonoidAlgebra ℤ G := MonoidAlgebra.single y (1 : ℤ) - 2
  have ha_nzd : ∀ r : MonoidAlgebra ℤ G, r * a = 0 → r = 0 :=
    OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.right_nzd_single_sub_two x
  have hb_notI : b ∉ I :=
    OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.single_sub_two_not_mem_I y
  have hne : Ideal.span {a} ⊓ Ideal.span {b} ≠ ⊥ := hore a b ha_nzd hb_notI
  have hex_z : ∃ z ∈ Ideal.span {a} ⊓ Ideal.span {b}, z ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_bot_iff]
    intro z hz
    change z = 0
    exact h z hz
  rcases hex_z with ⟨z, ⟨hza, hzb⟩, hz0⟩
  change z ∈ Submodule.span (MonoidAlgebra ℤ G) {a} at hza
  change z ∈ Submodule.span (MonoidAlgebra ℤ G) {b} at hzb
  rw [Submodule.mem_span_singleton] at hza hzb
  rcases hza with ⟨r, hr⟩
  rcases hzb with ⟨s, hs⟩
  rw [smul_eq_mul] at hr hs
  have hmul_eq : r * a = s * b := hr.trans hs.symm
  have hne_coeff : ∃ g₀ : G, (r * a).coeff g₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [← hr]
    ext g
    exact h g
  rcases hne_coeff with ⟨g₀, hg₀⟩
  let r' : FreeGroup Bool → ℤ := fun w => r.coeff (g₀ * φ w)
  let s' : FreeGroup Bool → ℤ := fun w => s.coeff (g₀ * φ w)
  let X : FreeGroup Bool := FreeGroup.of true
  let Y : FreeGroup Bool := FreeGroup.of false
  have hφX : φ X = x := by simp [φ, X]
  have hφY : φ Y = y := by simp [φ, Y]
  have heq : ∀ w : FreeGroup Bool, r' (w * X⁻¹) - 2 * r' w = s' (w * Y⁻¹) - 2 * s' w := by
    intro w
    have hcoeff_eq := congrArg (fun f : MonoidAlgebra ℤ G => f.coeff (g₀ * φ w)) hmul_eq
    have hL : (r * a).coeff (g₀ * φ w) = r' (w * X⁻¹) - 2 * r' w := by
      dsimp only [a, r']
      rw [OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.coeff_mul_single_sub_two]
      congr 2
      rw [map_mul, map_inv, hφX, mul_assoc]
    have hR : (s * b).coeff (g₀ * φ w) = s' (w * Y⁻¹) - 2 * s' w := by
      dsimp only [b, s']
      rw [OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.coeff_mul_single_sub_two]
      congr 2
      rw [map_mul, map_inv, hφY, mul_assoc]
    rw [hL, hR] at hcoeff_eq
    exact hcoeff_eq
  have hinj_shift : Function.Injective (fun w : FreeGroup Bool => g₀ * φ w) :=
    (mul_right_injective g₀).comp hφ
  have hfin_r : ({w : FreeGroup Bool | r' w ≠ 0}).Finite := by
    have hsub : {w : FreeGroup Bool | r' w ≠ 0} ⊆ (fun w => g₀ * φ w) ⁻¹' (r.coeff.support : Set G) := by
      intro w hw
      exact Finsupp.mem_support_iff.mpr hw
    exact (r.coeff.support.finite_toSet.preimage hinj_shift.injOn).subset hsub
  have hfin_s : ({w : FreeGroup Bool | s' w ≠ 0}).Finite := by
    have hsub : {w : FreeGroup Bool | s' w ≠ 0} ⊆ (fun w => g₀ * φ w) ⁻¹' (s.coeff.support : Set G) := by
      intro w hw
      exact Finsupp.mem_support_iff.mpr hw
    exact (s.coeff.support.finite_toSet.preimage hinj_shift.injOn).subset hsub
  let S : Finset (FreeGroup Bool) := hfin_r.toFinset ∪ hfin_s.toFinset
  have hmem_S : ∀ w : FreeGroup Bool, w ∈ S ↔ r' w ≠ 0 ∨ s' w ≠ 0 := by
    intro w
    simp [S]
  have hS_nonempty : S.Nonempty := by
    by_contra hneS
    rw [Finset.not_nonempty_iff_eq_empty] at hneS
    have hr0 : ∀ w, r' w = 0 := by
      intro w
      by_contra hw
      have : w ∈ S := (hmem_S w).mpr (Or.inl hw)
      rw [hneS] at this
      exact Finset.notMem_empty w this
    have h1 : (r * a).coeff g₀ = r' (1 * X⁻¹) - 2 * r' 1 := by
      have : g₀ = g₀ * φ 1 := by simp
      conv_lhs => rw [this]
      dsimp only [a, r']
      rw [OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.coeff_mul_single_sub_two]
      congr 2
      rw [map_mul, map_inv, hφX, mul_assoc]
    rw [h1, hr0, hr0] at hg₀
    exact hg₀ (by ring)
  rcases Finset.exists_max_image S (fun w => w.toWord.length) hS_nonempty with ⟨w, hwS, hwmax⟩
  have hzero_of_gt : ∀ u : FreeGroup Bool, w.toWord.length < u.toWord.length → r' u = 0 ∧ s' u = 0 := by
    intro u hu
    have huS : u ∉ S := by
      intro hmem
      have hle := hwmax u hmem
      omega
    rw [hmem_S] at huS
    push Not at huS
    exact huS
  have hcaseA : r' w ≠ 0 → w.toWord.getLast? ≠ some (true, false) → False := by
    intro hrw hlast
    have hwX : (w * X).toWord = w.toWord ++ [(true, true)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w true true hlast
    have hlen1 : w.toWord.length < (w * X).toWord.length := by
      rw [hwX]; simp
    have hlast1 : (w * X).toWord.getLast? ≠ some (false, true) := by
      rw [hwX, List.getLast?_concat]
      simp
    have hwXY : (w * X * Y⁻¹).toWord = (w * X).toWord ++ [(false, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton (w * X) false false hlast1
    have hlen2 : w.toWord.length < (w * X * Y⁻¹).toWord.length := by
      rw [hwXY, hwX]; simp
    have hz1 := hzero_of_gt (w * X) hlen1
    have hz2 := hzero_of_gt (w * X * Y⁻¹) hlen2
    have hstep := heq (w * X)
    simp only [mul_inv_cancel_right] at hstep
    rw [hz1.1, hz1.2, hz2.2] at hstep
    omega
  have hcaseB : s' w ≠ 0 → w.toWord.getLast? ≠ some (false, false) → False := by
    intro hsw hlast
    have hwY : (w * Y).toWord = w.toWord ++ [(false, true)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w false true hlast
    have hlen1 : w.toWord.length < (w * Y).toWord.length := by
      rw [hwY]; simp
    have hlast1 : (w * Y).toWord.getLast? ≠ some (true, true) := by
      rw [hwY, List.getLast?_concat]
      simp
    have hwYX : (w * Y * X⁻¹).toWord = (w * Y).toWord ++ [(true, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton (w * Y) true false hlast1
    have hlen2 : w.toWord.length < (w * Y * X⁻¹).toWord.length := by
      rw [hwYX, hwY]; simp
    have hz1 := hzero_of_gt (w * Y) hlen1
    have hz2 := hzero_of_gt (w * Y * X⁻¹) hlen2
    have hstep := heq (w * Y)
    simp only [mul_inv_cancel_right] at hstep
    rw [hz1.1, hz1.2, hz2.1] at hstep
    omega
  rcases (hmem_S w).mp hwS with hrw | hsw
  · have hlast : w.toWord.getLast? = some (true, false) := by
      by_contra hne_last
      exact hcaseA hrw hne_last
    have hsw0 : s' w = 0 := by
      by_contra hsw_ne
      exact hcaseB hsw_ne (by rw [hlast]; simp)
    have hXinv : (w * X⁻¹).toWord = w.toWord ++ [(true, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w true false (by rw [hlast]; simp)
    have hYinv : (w * Y⁻¹).toWord = w.toWord ++ [(false, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w false false (by rw [hlast]; simp)
    have hzX := hzero_of_gt (w * X⁻¹) (by rw [hXinv]; simp)
    have hzY := hzero_of_gt (w * Y⁻¹) (by rw [hYinv]; simp)
    have hstep := heq w
    rw [hzX.1, hzY.2, hsw0] at hstep
    omega
  · have hlast : w.toWord.getLast? = some (false, false) := by
      by_contra hne_last
      exact hcaseB hsw hne_last
    have hrw0 : r' w = 0 := by
      by_contra hrw_ne
      exact hcaseA hrw_ne (by rw [hlast]; simp)
    have hXinv : (w * X⁻¹).toWord = w.toWord ++ [(true, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w true false (by rw [hlast]; simp)
    have hYinv : (w * Y⁻¹).toWord = w.toWord ++ [(false, false)] :=
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.toWord_mul_mk_singleton w false false (by rw [hlast]; simp)
    have hzX := hzero_of_gt (w * X⁻¹) (by rw [hXinv]; simp)
    have hzY := hzero_of_gt (w * Y⁻¹) (by rw [hYinv]; simp)
    have hstep := heq w
    rw [hzX.1, hzY.2, hrw0] at hstep
    omega
