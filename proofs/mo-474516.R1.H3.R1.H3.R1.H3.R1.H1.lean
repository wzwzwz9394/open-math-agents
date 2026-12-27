import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1

private lemma sat {G : Type} [Group G] (K : Subgroup G) (m : ℕ) (hm : m ≠ 0) (x : MonoidAlgebra ℤ G) :
    let L := Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1}
    (m : ℤ) • x ∈ L → x ∈ L := by
  intro L hx
  let σ := MonoidAlgebra.mapDomainLinearMap ℤ ℤ fun g : G => (g : G ⧸ K).out
  have h1 : ∀ r, σ (r * ((m : ℤ) • x)) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb r => by simp [mul_add, ha, hb])
      (fun c a _ ha r => by simpa [mul_assoc] using ha (r * c)) hx
    rintro _ ⟨h, hh, rfl⟩ r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [add_mul, ha, hb]
    | single g c => simp [σ, mul_sub, QuotientGroup.mk_mul_of_mem g hh]
  have h2 : ∀ y, y - σ y ∈ L := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_sub_add_comm]; exact add_mem ha hb
    | single g c =>
      simpa [σ, mul_sub] using L.mul_mem_left (.single (g : G ⧸ K).out c)
        (Ideal.subset_span ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ K)), rfl⟩)
  have h3 := h1 1
  rw [one_mul, map_smul] at h3
  simpa [(smul_eq_zero_iff_right (Int.natCast_ne_zero.2 hm)).1 h3] using h2 x

private lemma step {G : Type} [Group G] (N : Subgroup G) (g₀ : G)
    (hnorm : ∀ h : G, g₀ * h * g₀⁻¹ ∈ N ↔ h ∈ N) (hg₀ : g₀ ∉ N) :
    let K : Subgroup G := Subgroup.closure ((N : Set G) ∪ {g₀})
    ¬ (Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1} ≤
        Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ N, z = MonoidAlgebra.single h (1 : ℤ) - 1} ⊔
          (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
            Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1})) := by
  intro K hle
  have hNK : N ≤ K := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hg₀K : g₀ ∈ K := Subgroup.subset_closure (Or.inr rfl)
  let N' := N.subgroupOf K
  have : N'.Normal := Subgroup.normal_subgroupOf_of_le_normalizer <| (Subgroup.closure_le _).2 <| by
    rintro y (hy | rfl)
    exacts [Subgroup.le_normalizer hy, fun h => (hnorm h).symm]
  have hz : ∀ q : K ⧸ N', ∃ n : ℤ, q = ((⟨g₀, hg₀K⟩ : K) : K ⧸ N') ^ n := fun q =>
    QuotientGroup.induction_on q fun ⟨x, hx⟩ => by
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hy | rfl
        exacts [⟨0, by rw [zpow_zero]; exact (QuotientGroup.eq_one_iff _).2 hy⟩, ⟨1, (zpow_one _).symm⟩]
      | one => exact ⟨0, (zpow_zero _).symm⟩
      | mul a b _ _ ha hb =>
        obtain ⟨i, hi⟩ := ha
        obtain ⟨j, hj⟩ := hb
        exact ⟨i + j, by rw [zpow_add, ← hi, ← hj]; try rfl⟩
      | inv a _ ha =>
        obtain ⟨i, hi⟩ := ha
        exact ⟨-i, by rw [zpow_neg, ← hi]; try rfl⟩
  let _ : CommGroup (K ⧸ N') := { (inferInstance : Group (K ⧸ N')) with
    mul_comm := fun a b => by
      obtain ⟨i, rfl⟩ := hz a
      obtain ⟨j, rfl⟩ := hz b
      exact zpow_mul_comm _ _ _ }
  let ε := MonoidAlgebra.lift ℤ ℤ G 1
  let u : G → K := fun x => ⟨(x : G ⧸ K).out⁻¹ * x, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
  have hu : ∀ x (k : K), u (x * k) = u x * k := fun x k =>
    Subtype.ext (by simp [u, QuotientGroup.mk_mul_of_mem x k.2, mul_assoc])
  let Ψ := (Finsupp.liftAddHom fun x => zmultiplesHom _ (Additive.ofMul (u x : K ⧸ N'))).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hΨs : ∀ x c, Ψ (.single x c) = c • Additive.ofMul (u x : K ⧸ N') := fun x c => by simp [Ψ]
  have hΨ : ∀ r (k : K), Ψ (r * (.single k.1 1 - 1)) = ε r • Additive.ofMul (k : K ⧸ N') := fun r k => by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [add_mul, add_smul, ha, hb]
    | single x c => simp [ε, mul_sub, hΨs, hu]
  let T : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {y | ∀ r, Ψ (r * y) = 0}
      add_mem' := fun ha hb r => by simp [mul_add, ha r, hb r]
      zero_mem' := by simp
      smul_mem' := fun c _ ha r => by simpa [mul_assoc] using ha (r * c) }
  suffices h : MonoidAlgebra.single g₀ (1 : ℤ) - 1 ∈ T by
    have := h 1
    rw [hΨ 1 ⟨g₀, hg₀K⟩, map_one, one_smul] at this
    exact hg₀ ((QuotientGroup.eq_one_iff (N := N') ⟨g₀, hg₀K⟩).1 (Additive.ofMul.injective this))
  refine (sup_le (Ideal.span_le.2 ?_) (Ideal.mul_le.2 ?_) : _ ≤ T) (hle (Ideal.subset_span ⟨g₀, hg₀K, rfl⟩))
  · rintro _ ⟨h, hh, rfl⟩ r
    rw [hΨ r ⟨h, hNK hh⟩, (QuotientGroup.eq_one_iff (N := N') ⟨h, hNK hh⟩).2 hh, ofMul_one, smul_zero]
  · intro a ha b hb r
    suffices ∀ s, ε s = 0 → Ψ (s * b) = 0 by
      simpa [mul_assoc] using this (r * a) (by
        rw [map_mul, RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker ε)).2
          (by rintro _ ⟨g, rfl⟩; simp [ε]) ha), mul_zero])
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy s hs => by simp [mul_add, hx s hs, hy s hs])
      (fun c x _ hx s hs => by simpa [mul_assoc] using hx (s * c) (by simp [hs])) hb
    rintro _ ⟨h, hh, rfl⟩ s hs
    rw [hΨ s ⟨h, hh⟩, hs, zero_smul]

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ H hlt hsup hsat
  by_contra! hnot
  have hmono : Monotone H := monotone_nat_of_le_succ fun n => (hlt n).le
  choose n hn g hg using hnot
  choose m hm using fun x =>
    (Subgroup.mem_iSup_of_directed hmono.directed_le).1 (hsup.ge (Subgroup.mem_top x))
  let c : ℕ → ℕ := fun k => Nat.rec 0 (fun _ p => n p + m (g p)) k
  let T : ℕ → Subgroup G := fun k => Subgroup.closure ((H (n (c k)) : Set G) ∪ {g (c k)})
  have hT : ∀ k, T k ≤ H (n (c (k + 1))) := fun k => (Subgroup.closure_le _).2 <| by
    rintro x (hx | rfl)
    exacts [hmono ((Nat.le_add_right _ _).trans (hn _)) hx,
      hmono ((Nat.le_add_left _ _).trans (hn _)) (hm _)]
  obtain ⟨N, hN⟩ := hsat (fun k => Ideal.span {z | ∃ h ∈ T k, z = MonoidAlgebra.single h (1 : ℤ) - 1})
    (fun k => Ideal.span_mono fun z ⟨h, hh, e⟩ => ⟨h, Subgroup.subset_closure (Or.inl (hT k hh)), e⟩)
    fun k => OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1.sat (T k)
  refine OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1.step _ _ (hg (c (N + 1))).1 (hg _).2
    ((hN N le_rfl).trans (sup_le_sup_right ?_ _))
  exact Ideal.span_mono fun z ⟨h, hh, e⟩ => ⟨h, hT N hh, e⟩
