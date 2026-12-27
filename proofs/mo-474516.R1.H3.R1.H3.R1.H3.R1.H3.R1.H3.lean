import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

private noncomputable def aug {G : Type} [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : G →* ℤ) (fun _ _ => Commute.all _ _)

private lemma aug_single {G : Type} [Group G] (g : G) (c : ℤ) :
    aug (MonoidAlgebra.single g c) = c := by
  simp [aug, MonoidAlgebra.liftNCRingHom_single]

private lemma zsmul_mem_ideal {G : Type} [Group G] (U : Ideal (MonoidAlgebra ℤ G))
    (k : ℤ) {a : MonoidAlgebra ℤ G} (ha : a ∈ U) : k • a ∈ U := by
  rw [zsmul_eq_mul]
  exact U.smul_mem (k : MonoidAlgebra ℤ G) ha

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

private lemma mem_I_of_aug_eq_zero {G : Type} [Group G] {x : MonoidAlgebra ℤ G}
    (hx : aug x = 0) :
    x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} := by
  classical
  let I : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
  have hsum : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
    ext g
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  have haug_sum : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
    have h := congrArg aug hsum
    rw [hx, map_sum] at h
    simpa [aug_single] using h.symm
  have hrew :
      x = ∑ g ∈ x.coeff.support,
        (x.coeff g) • (MonoidAlgebra.single g (1 : ℤ) - 1) := by
    calc
      x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := hsum
      _ = ∑ g ∈ x.coeff.support, (x.coeff g) • MonoidAlgebra.single g (1 : ℤ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      _ = (∑ g ∈ x.coeff.support, (x.coeff g) • MonoidAlgebra.single g (1 : ℤ)) -
          (∑ g ∈ x.coeff.support, x.coeff g) • (1 : MonoidAlgebra ℤ G) := by
        rw [haug_sum, zero_smul, sub_zero]
      _ = ∑ g ∈ x.coeff.support,
            ((x.coeff g) • MonoidAlgebra.single g (1 : ℤ) -
              (x.coeff g) • (1 : MonoidAlgebra ℤ G)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_smul]
      _ = ∑ g ∈ x.coeff.support,
            (x.coeff g) • (MonoidAlgebra.single g (1 : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun g _ => (smul_sub _ _ _).symm
  rw [hrew]
  refine Submodule.sum_mem I fun g _ => ?_
  have hgen : MonoidAlgebra.single g (1 : ℤ) - 1 ∈ I := Ideal.subset_span ⟨g, rfl⟩
  exact zsmul_mem_ideal I (x.coeff g) hgen

private lemma I_mul_right {G : Type} [Group G] {r : MonoidAlgebra ℤ G}
    (hr : r ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1})
    (t : MonoidAlgebra ℤ G) :
    r * t ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} := by
  apply mem_I_of_aug_eq_zero
  rw [map_mul, aug_eq_zero_of_mem_I hr, zero_mul]

private lemma mono_of_lt {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) : Monotone H := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hlt _).le

private lemma mem_exists_L {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) (hsup : ⨆ n, H n = ⊤) :
    ∀ x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1},
      ∃ n : ℕ, x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H n, z = MonoidAlgebra.single h (1 : ℤ) - 1} := by
  let L : ℕ → Ideal (MonoidAlgebra ℤ G) := fun n =>
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H n, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  have hH_mono : Monotone H := mono_of_lt hlt
  have hL_mono : Monotone L := by
    intro a b hab
    apply Ideal.span_mono
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, hH_mono hab hh, rfl⟩
  have hle :
      Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} ≤
        ⨆ n, L n := by
    rw [Ideal.span_le]
    rintro z ⟨g, rfl⟩
    have hg : g ∈ ⨆ n, H n := by rw [hsup]; trivial
    rw [Subgroup.mem_iSup_of_directed hH_mono.directed_le] at hg
    rcases hg with ⟨n, hn⟩
    exact Submodule.mem_iSup_of_mem n (Ideal.subset_span ⟨g, hn, rfl⟩)
  intro x hx
  have hx' : x ∈ ⨆ n, L n := hle hx
  exact (Submodule.mem_iSup_of_directed L hL_mono.directed_le).mp hx'

private def zSat {G : Type} [Group G] (U : Ideal (MonoidAlgebra ℤ G)) :
    Ideal (MonoidAlgebra ℤ G) where
  carrier := {z | ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • z ∈ U}
  add_mem' := by
    rintro a b ⟨m1, hm1, h1⟩ ⟨m2, hm2, h2⟩
    refine ⟨m1 * m2, mul_ne_zero hm1 hm2, ?_⟩
    rw [smul_add]
    have ha : ((m1 * m2 : ℕ) : ℤ) • a = (m2 : ℤ) • ((m1 : ℤ) • a) := by
      push_cast
      rw [mul_comm, mul_smul]
    have hb : ((m1 * m2 : ℕ) : ℤ) • b = (m1 : ℤ) • ((m2 : ℤ) • b) := by
      push_cast
      rw [mul_smul]
    rw [ha, hb]
    exact U.add_mem (zsmul_mem_ideal U (m2 : ℤ) h1) (zsmul_mem_ideal U (m1 : ℤ) h2)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro r a ⟨m, hm, ha⟩
    refine ⟨m, hm, ?_⟩
    have hcomm : (m : ℤ) • (r • a) = r • ((m : ℤ) • a) := by
      rw [smul_eq_mul, smul_eq_mul, mul_smul_comm]
    rw [hcomm]
    exact U.smul_mem r ha

private lemma mem_mul_zSat {G : Type} [Group G] (I U : Ideal (MonoidAlgebra ℤ G))
    {v : MonoidAlgebra ℤ G} (hv : v ∈ I * zSat U) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • v ∈ I * U := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · rintro r hr y ⟨m, hm, hy⟩
    refine ⟨m, hm, ?_⟩
    rw [← mul_smul_comm]
    exact Submodule.mul_mem_mul hr hy
  · rintro a b ⟨m1, hm1, h1⟩ ⟨m2, hm2, h2⟩
    refine ⟨m1 * m2, mul_ne_zero hm1 hm2, ?_⟩
    rw [smul_add]
    have ha : ((m1 * m2 : ℕ) : ℤ) • a = (m2 : ℤ) • ((m1 : ℤ) • a) := by
      push_cast
      rw [mul_comm, mul_smul]
    have hb : ((m1 * m2 : ℕ) : ℤ) • b = (m1 : ℤ) • ((m2 : ℤ) • b) := by
      push_cast
      rw [mul_smul]
    rw [ha, hb]
    exact (I * U).add_mem (zsmul_mem_ideal (I * U) (m2 : ℤ) h1) (zsmul_mem_ideal (I * U) (m1 : ℤ) h2)

private lemma mem_I_mul_span_singleton {G : Type} [Group G] (a : MonoidAlgebra ℤ G)
    {w : MonoidAlgebra ℤ G}
    (hw : w ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
      Ideal.span {a}) :
    ∃ r ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1},
      w = r * a := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro r hr y hy
    change y ∈ Submodule.span (MonoidAlgebra ℤ G) {a} at hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨t, rfl⟩
    exact ⟨r * t, I_mul_right hr t, by rw [smul_eq_mul, mul_assoc]⟩
  · rintro x y ⟨r1, hr1, rfl⟩ ⟨r2, hr2, rfl⟩
    exact ⟨r1 + r2, Submodule.add_mem _ hr1 hr2, by rw [add_mul]⟩

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro G _ H I L hlt hsup hsat
  classical
  have hH_mono : Monotone H := OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.mono_of_lt hlt
  have hL_mono : ∀ {a b}, a ≤ b → L (H a) ≤ L (H b) := by
    intro a b hab
    apply Ideal.span_mono
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, hH_mono hab hh, rfl⟩
  by_contra hnot
  push Not at hnot
  have hstep : ∀ s : Finset (MonoidAlgebra ℤ G), (∀ z ∈ s, z ∈ I) →
      ∃ a ∈ I, ∀ (m : ℕ) (r : MonoidAlgebra ℤ G),
        m ≠ 0 → r - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈ I →
        r * a ∉ Ideal.span (s : Set (MonoidAlgebra ℤ G)) := by
    intro s hs
    have hex : ∀ z : s, ∃ n : ℕ, (z : MonoidAlgebra ℤ G) ∈ L (H n) :=
      fun z => OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.mem_exists_L hlt hsup z.1 (hs z.1 z.2)
    choose idx hidx using hex
    let N : ℕ := s.attach.sup idx
    have hs_le : Ideal.span (s : Set (MonoidAlgebra ℤ G)) ≤ L (H N) := by
      rw [Ideal.span_le]
      intro z hz
      have hle : idx ⟨z, hz⟩ ≤ N := Finset.le_sup (f := idx) (Finset.mem_attach s ⟨z, hz⟩)
      exact hL_mono hle (hidx ⟨z, hz⟩)
    rcases hnot N with ⟨a, haI, ha⟩
    refine ⟨a, haI, fun m r hm hr hmem => ha m r hm hr (hs_le hmem)⟩
  let nextPair : {s : Finset (MonoidAlgebra ℤ G) // ∀ z ∈ s, z ∈ I} →
      {s : Finset (MonoidAlgebra ℤ G) // ∀ z ∈ s, z ∈ I} := fun p =>
    let a := Classical.choose (hstep p.1 p.2)
    have haI : a ∈ I := (Classical.choose_spec (hstep p.1 p.2)).1
    ⟨insert a p.1, by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact haI
      · exact p.2 z hz⟩
  let seq : ℕ → {s : Finset (MonoidAlgebra ℤ G) // ∀ z ∈ s, z ∈ I} :=
    fun n => Nat.rec ⟨∅, by simp⟩ (fun _ p => nextPair p) n
  let U : ℕ → Ideal (MonoidAlgebra ℤ G) := fun n => Ideal.span ((seq n).1 : Set (MonoidAlgebra ℤ G))
  let J : ℕ → Ideal (MonoidAlgebra ℤ G) := fun n => OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.zSat (U n)
  have hU_mono : ∀ n, U n ≤ U (n + 1) := by
    intro n
    apply Ideal.span_mono
    exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
  have hJ_mono : ∀ n, J n ≤ J (n + 1) := by
    intro n z hz
    rcases hz with ⟨m, hm, hmz⟩
    exact ⟨m, hm, hU_mono n hmz⟩
  have hJ_sat : ∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n := by
    intro n m hm x hx
    rcases hx with ⟨k, hk, hkx⟩
    refine ⟨k * m, mul_ne_zero hk hm, ?_⟩
    have hmul : ((k * m : ℕ) : ℤ) • x = (k : ℤ) • ((m : ℤ) • x) := by
      push_cast
      rw [mul_smul]
    rwa [hmul]
  rcases hsat J hJ_mono hJ_sat with ⟨N, hN⟩
  have hNstep := hN N le_rfl
  let a : MonoidAlgebra ℤ G := Classical.choose (hstep (seq N).1 (seq N).2)
  have ha_spec := Classical.choose_spec (hstep (seq N).1 (seq N).2)
  have ha_mem_U : a ∈ U (N + 1) := by
    apply Ideal.subset_span
    change a ∈ ((nextPair (seq N)).1 : Set (MonoidAlgebra ℤ G))
    simp [nextPair, a]
  have ha_mem_J : a ∈ J (N + 1) := ⟨1, one_ne_zero, by simpa using ha_mem_U⟩
  have ha_split := hNstep ha_mem_J
  rw [Submodule.mem_sup] at ha_split
  rcases ha_split with ⟨u, hu, v, hv, huv⟩
  rcases hu with ⟨m1, hm1, hm1u⟩
  rcases OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.mem_mul_zSat I (U (N + 1)) hv with ⟨m2, hm2, hm2v⟩
  have hU_succ : U (N + 1) = U N ⊔ Ideal.span {a} := by
    change Ideal.span ((insert a (seq N).1 : Finset (MonoidAlgebra ℤ G)) : Set (MonoidAlgebra ℤ G)) = _
    rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, sup_comm]
  have hmul_le : I * U (N + 1) ≤ U N ⊔ (I * Ideal.span {a}) := by
    rw [hU_succ]
    refine Submodule.mul_le.mpr ?_
    intro r hr x hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨x1, hx1, x2, hx2, rfl⟩
    rw [mul_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ((U N).smul_mem r hx1))
      (Submodule.mem_sup_right (Submodule.mul_mem_mul hr hx2))
  have hm2v' : (m2 : ℤ) • v ∈ U N ⊔ (I * Ideal.span {a}) := hmul_le hm2v
  rw [Submodule.mem_sup] at hm2v'
  rcases hm2v' with ⟨u', hu', w, hw, hvw⟩
  rcases OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.mem_I_mul_span_singleton a hw with ⟨r, hrI, rfl⟩
  let m : ℕ := m1 * m2
  have hm : m ≠ 0 := mul_ne_zero hm1 hm2
  let s : MonoidAlgebra ℤ G := (m : ℤ) • (1 : MonoidAlgebra ℤ G) - (m1 : ℤ) • r
  have hsI : s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈ I := by
    have hsub : s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) = -((m1 : ℤ) • r) := by
      simp [s]
    rw [hsub]
    exact I.neg_mem (OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.zsmul_mem_ideal I (m1 : ℤ) hrI)
  have hsa : s * a ∈ U N := by
    have h1 : (m : ℤ) • a = (m2 : ℤ) • ((m1 : ℤ) • u) + (m1 : ℤ) • ((m2 : ℤ) • v) := by
      rw [← huv, smul_add]
      have ha1 : (m : ℤ) • u = (m2 : ℤ) • ((m1 : ℤ) • u) := by
        rw [← mul_smul]
        congr 1
        dsimp only [m]
        push_cast
        ring
      have ha2 : (m : ℤ) • v = (m1 : ℤ) • ((m2 : ℤ) • v) := by
        rw [← mul_smul]
        simp [m]
      rw [ha1, ha2]
    have h2 : s * a = (m : ℤ) • a - (m1 : ℤ) • (r * a) := by
      dsimp only [s]
      rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
    have h3 : (m1 : ℤ) • ((m2 : ℤ) • v) = (m1 : ℤ) • u' + (m1 : ℤ) • (r * a) := by
      rw [← hvw, smul_add]
    have h4 : s * a = (m2 : ℤ) • ((m1 : ℤ) • u) + (m1 : ℤ) • u' := by
      rw [h2, h1, h3]
      abel
    rw [h4]
    exact (U N).add_mem
      (OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.zsmul_mem_ideal (U N) (m2 : ℤ) hm1u)
      (OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.zsmul_mem_ideal (U N) (m1 : ℤ) hu')
  exact ha_spec.2 m s hm hsI hsa
