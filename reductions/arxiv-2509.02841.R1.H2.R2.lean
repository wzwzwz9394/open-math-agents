import OMAReductions.R_arxiv_2509_02841_R1

/-!
# Individual inverse coefficients and a divisibility constraint

This concerns Conjecture 1.3 in https://arxiv.org/abs/2509.02841.
The simultaneous system for all coloring multiplicities has a unique
integral solution before the nonnegative slack requirement is imposed.
A partition indexes the monomial whose exponent at i counts parts of
size i+1. Reconstruct the expansion by projecting elementary substitution
onto degree n. The substitution is an isomorphism onto symmetric polynomials.

For every finite poset, automorphisms act freely on each coloring fiber
and on each set of strong tableaux. Reduction modulo the group order
commutes with elementary substitution, which is still injective there.
Consequently the signed gap is a multiple of the group order. H2 is the
remaining estimate, one partition at a time. On a rigid poset the tolerance
is exactly one, so strictness matters.
-/

-- Reduction arxiv-2509.02841.R1.H2.R2 of step arxiv-2509.02841.R1.H2
-- Credit: @kumagi

namespace OMA.R_arxiv_2509_02841_R1_H2_R2

open OMA.S_arxiv_2509_02841 OMA.R_arxiv_2509_02841_R1
open Finset MvPolynomial
open scoped Classical

/-- Integral reconstruction in degree n, using the coefficients of the
polynomial before substituting elementary symmetric functions. -/
def H1 : Prop := ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ),
    ∃ a : n.Partition → (Fin n →₀ ℕ),
      (∀ μ, (a μ).toMultiset.map (fun i => i.val+1) = μ.parts) ∧
      homogeneousComponent n (esymmAlgHom (Fin n) ℤ n P).val =
        ∑ μ, C (coeff (a μ) P) * esymmPart (Fin n) ℤ μ

/-- One-sided estimates for the inverse coefficients, with error strictly
less than the order of the automorphism group. -/
def H2 : Prop := ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
    (10 < Fintype.card V ∧ ∃ x y z : V, x < y ∧ y < z) →
    let n := Fintype.card V
    ∀ P : MvPolynomial (Fin n) ℤ,
      (esymmAlgHom (Fin n) ℤ n P).val = chromaticPolynomial V →
      ∀ (μ : n.Partition) (d : Fin n →₀ ℕ),
        d.toMultiset.map (fun i => i.val+1) = μ.parts →
        (Nat.card {T : Cells μ ≃ V // IsStrong T} : ℤ) < coeff d P + (Nat.card (V ≃o V) : ℤ)

/-- The positive parts correspond to indices from zero through n-1. -/
theorem encode {n : ℕ} (μ : n.Partition) :
    ∃ d : Fin n →₀ ℕ, d.toMultiset.map (fun i => i.val+1) = μ.parts := by
  let f : {x // x ∈ μ.parts} → Fin n := fun x =>
    ⟨x.val-1, by
      have := μ.parts_pos x.property
      have := Nat.Partition.le_of_mem_parts x.property
      omega⟩
  have e : (fun i : Fin n => i.val+1) ∘ f = Subtype.val := by
    funext x
    exact Nat.sub_add_cancel (μ.parts_pos x.property)
  refine ⟨(μ.parts.attach.map f).toFinsupp,?_⟩
  rw [Multiset.toFinsupp_toMultiset, Multiset.map_map, e, Multiset.attach_map_val]

theorem code_injective {n : ℕ} {d t : Fin n →₀ ℕ}
    (eq : d.toMultiset.map (fun i => i.val+1) = t.toMultiset.map (fun i => i.val+1)) :
    d = t := by
  have h : Function.Injective (fun i : Fin n => i.val+1) :=
    fun i j e => Fin.ext (Nat.add_right_cancel e)
  simpa using congrArg Multiset.toFinsupp (Multiset.map_injective h eq)

private lemma elem_hom (n r : ℕ) : (esymm (Fin n) ℤ r).IsHomogeneous r := by
  rw [esymm_eq_sum_subtype]
  apply IsHomogeneous.sum
  intro s _
  simpa [s.property] using
    IsHomogeneous.prod s.val (fun i => X i : Fin n → MvPolynomial (Fin n) ℤ)
      (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)

private lemma substitution {n : ℕ} (d : Fin n →₀ ℕ) (z : ℤ) :
    esymmAlgHomMonomial (Fin n) d z =
      C z * ((d.toMultiset.map (fun i => i.val+1)).map (esymm (Fin n) ℤ)).prod := by
  induction d using Finsupp.induction₂ with
  | zero => simp [esymmAlgHom_zero]
  | add_single i b d _ _ ih =>
    rw [esymmAlgHomMonomial_add, esymmAlgHomMonomial_single_one, ih]
    simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul, mul_assoc]

private lemma sub_degree {n : ℕ} (d : Fin n →₀ ℕ) (z : ℤ) :
    (esymmAlgHomMonomial (Fin n) d z).IsHomogeneous
      (d.toMultiset.map (fun i => i.val+1)).sum := by
  induction d using Finsupp.induction₂ with
  | zero => simpa [esymmAlgHom_zero] using isHomogeneous_C (Fin n) z
  | add_single i b d _ _ ih =>
    rw [esymmAlgHomMonomial_add, esymmAlgHomMonomial_single_one]
    simpa [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, mul_comm] using
      ih.mul ((elem_hom n (i.val+1)).pow b)

theorem reconstruction : H1 := by
  intro n P
  choose a ha using (fun μ : n.Partition => encode μ)
  refine ⟨a,ha,?_⟩
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, map_add, hp, hq]
    simp only [coeff_add, map_add, add_mul, sum_add_distrib]
  | monomial d z =>
    let l := d.toMultiset.map (fun i => i.val+1)
    have hom := (mem_homogeneousSubmodule l.sum _).mpr (sub_degree d z)
    change homogeneousComponent n (esymmAlgHomMonomial (Fin n) d z) = _
    rw [homogeneousComponent_of_mem hom]
    by_cases h : l.sum = n
    · let μ : n.Partition := ⟨l, by
        intro i hi
        obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
        exact Nat.succ_pos _,h⟩
      have code : d = a μ := code_injective (ha μ).symm
      rw [if_pos h.symm, sum_eq_single μ]
      · rw [coeff_monomial, if_pos code, substitution]
        rfl
      · intro ν _ ne
        have neq : d ≠ a ν := by
          intro eq
          exact ne (Nat.Partition.ext ((ha ν).symm.trans (by rw [← eq])))
        rw [coeff_monomial, if_neg neq, map_zero, zero_mul]
      · simp
    · rw [if_neg (Ne.symm h)]
      symm
      apply sum_eq_zero
      intro μ _
      have neq : d ≠ a μ := by
        intro eq
        apply h
        unfold l
        rw [eq,ha μ,μ.parts_sum]
      rw [coeff_monomial, if_neg neq, map_zero, zero_mul]

theorem chrom_sym (V : Type) [PartialOrder V] [Fintype V] :
    (chromaticPolynomial V).IsSymmetric := by
  intro e
  unfold chromaticPolynomial
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e)
  intro c
  simp [Equiv.arrowCongr_apply, apply_ite, map_prod]
  split <;> grind

theorem chrom_degree (V : Type) [PartialOrder V] [Fintype V] :
    (chromaticPolynomial V).IsHomogeneous (Fintype.card V) := by
  unfold chromaticPolynomial
  apply IsHomogeneous.sum
  intro c _
  split
  · simpa using IsHomogeneous.prod (univ : Finset V)
      (fun x => X (c x) : V → MvPolynomial (Fin (Fintype.card V)) ℤ)
      (fun _ => 1) (fun x _ => isHomogeneous_X ℤ _)
  · exact isHomogeneous_zero _ _ _

theorem inverse_exists_unique (V : Type) [PartialOrder V] [Fintype V] :
    let n := Fintype.card V
    ∃! P : MvPolynomial (Fin n) ℤ,
      (esymmAlgHom (Fin n) ℤ n P).val = chromaticPolynomial V := by
  intro n
  obtain ⟨P,hP⟩ := esymmAlgHom_surjective ℤ (Fintype.card_fin n).le
    ⟨chromaticPolynomial V,chrom_sym V⟩
  refine ⟨P,congrArg Subtype.val hP,?_⟩
  intro Q hQ
  apply esymmAlgHom_injective ℤ (Fintype.card_fin n).ge
  rw [hP]
  exact Subtype.ext hQ

private lemma free_count {G X : Type} [Group G] [Finite G] [Finite X]
    (act : G → X → X) (one : ∀ x, act 1 x = x)
    (comp : ∀ g h x, act (g*h) x = act g (act h x))
    (free : ∀ g x, act g x = x → g = 1) : Nat.card G ∣ Nat.card X := by
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype X := Fintype.ofFinite _
  let _ : MulAction G X := { smul := act, one_smul := one, mul_smul := comp }
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer G X]
  apply Finset.dvd_sum
  intro w _
  have eq : Fintype.card (MulAction.stabilizer G w.out) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨1,fun g => Subtype.ext ?_⟩
    exact free g.val w.out (MulAction.mem_stabilizer_iff.mp g.property)
  rw [eq,Nat.div_one]

private lemma moved {V : Type} [PartialOrder V] [Fintype V] (e : V ≃o V)
    (x : V) (ne : e x ≠ x) : Incomparable (e x) x := by
  let down (a : V) := univ.filter fun u => u ≤ a
  have same : (down x).card = (down (e x)).card := by
    apply card_bij (fun u _ => e u)
    · intro u h
      simpa [down] using h
    · exact fun _ _ _ _ h => e.injective h
    · intro u h
      refine ⟨e.symm u,?_,e.apply_symm_apply _⟩
      exact mem_filter.mpr ⟨mem_univ _,(e.symm_apply_le).mpr (mem_filter.mp h).2⟩
  have lt (a b : V) (h : a < b) : (down a).card < (down b).card := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hy).2 h.le⟩
    · intro sub
      exact h.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ b,le_rfl⟩))).2
  exact ⟨fun h => (lt _ _ (lt_of_le_of_ne h ne)).ne same.symm,
    fun h => (lt _ _ (lt_of_le_of_ne h ne.symm)).ne same⟩

private lemma aut_finite (V : Type) [PartialOrder V] [Fintype V] : Finite (V ≃o V) :=
  Finite.of_injective (fun e : V ≃o V => (e : V → V)) (by
    intro f g h
    ext x
    exact congrFun h x)

theorem coloring_divides (V : Type) [PartialOrder V] [Fintype V]
    (d : Fin (Fintype.card V) →₀ ℕ) :
    (Nat.card (V ≃o V) : ℤ) ∣ coeff d (chromaticPolynomial V) := by
  rw [coloringEntry]
  let X := {c : V → Fin (Fintype.card V) //
    (∀ x y, Incomparable x y → c x ≠ c y) ∧ (∑ x, Finsupp.single (c x) 1) = d}
  let act (e : V ≃o V) (c : X) : X := ⟨fun x => c.val (e.symm x), by
    constructor
    · intro x y h
      apply c.property.1
      simpa [Incomparable] using h
    · exact (Equiv.sum_comp e.symm.toEquiv (fun x => Finsupp.single (c.val x) 1)).trans
        c.property.2⟩
  suffices Nat.card (V ≃o V) ∣ Nat.card X by exact_mod_cast this
  let _ := aut_finite V
  apply free_count act (fun _ => rfl) (fun _ _ _ => rfl)
  intro e c eq
  ext x
  by_contra ne
  have h := congrFun (congrArg Subtype.val eq) (e x)
  change c.val (e.symm (e x)) = c.val (e x) at h
  rw [e.symm_apply_apply] at h
  exact c.property.1 _ _ (moved e x ne) h.symm

theorem tableau_divides (V : Type) [PartialOrder V] [Fintype V]
    {n : ℕ} (μ : n.Partition) :
    Nat.card (V ≃o V) ∣ Nat.card {T : Cells μ ≃ V // IsStrong T} := by
  let X := {T : Cells μ ≃ V // IsStrong T}
  let act (e : V ≃o V) (t : X) : X := ⟨t.val.trans e.toEquiv, by
    refine ⟨fun x y a b => e.strictMono (t.property.1 x y a b),?_,?_⟩
    · exact fun x y a b h => t.property.2.1 x y a b (e.lt_iff_lt.mp h)
    · intro j
      obtain ⟨f,hf⟩ := t.property.2.2 j
      exact ⟨f,fun x => by simpa [Incomparable] using hf x⟩⟩
  let _ := aut_finite V
  apply free_count act (fun _ => rfl) (fun _ _ _ => rfl)
  intro e t eq
  ext x
  obtain ⟨y,rfl⟩ := t.val.surjective x
  exact DFunLike.congr_fun (congrArg Subtype.val eq) y

/-- Elementary substitution reflects coefficient divisibility, also for
composite moduli, by injectivity over the residue ring. -/
theorem reflect_dvd {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (h : ∀ t, (m : ℤ) ∣ coeff t (esymmAlgHom (Fin n) ℤ n P).val) :
    ∀ t, (m : ℤ) ∣ coeff t P := by
  let f : ℤ →+* ZMod m := Int.castRingHom _
  have commute (Q : MvPolynomial (Fin n) ℤ) :
      (esymmAlgHom (Fin n) (ZMod m) n (MvPolynomial.map f Q)).val =
        MvPolynomial.map f (esymmAlgHom (Fin n) ℤ n Q).val := by
    simp only [esymmAlgHom_apply]
    induction Q using MvPolynomial.induction_on' with
    | monomial d z =>
      simp only [map_monomial, aeval_monomial, algebraMap_eq, map_mul, map_C, Finsupp.prod,
        map_prod, map_pow, map_esymm]
    | add p q hp hq => simp only [map_add, hp, hq]
  have zero : MvPolynomial.map f P = 0 := by
    apply esymmAlgHom_injective (ZMod m) (Fintype.card_fin n).ge
    apply Subtype.ext
    rw [commute,map_zero]
    ext t
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h t) |>.trans (coeff_zero _).symm
  intro t
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f (coeff t P) = _
  rw [← coeff_map,zero,coeff_zero]

/-- No freeness condition on the poset itself is needed for this congruence. -/
theorem gap_divisible (V : Type) [PartialOrder V] [Fintype V]
    (P : MvPolynomial (Fin (Fintype.card V)) ℤ)
    (hP : (esymmAlgHom (Fin (Fintype.card V)) ℤ (Fintype.card V) P).val =
      chromaticPolynomial V) (d : Fin (Fintype.card V) →₀ ℕ) (μ : (Fintype.card V).Partition) :
    (Nat.card (V ≃o V) : ℤ) ∣
      coeff d P - (Nat.card {T : Cells μ ≃ V // IsStrong T} : ℤ) := by
  apply dvd_sub
  · apply reflect_dvd
    intro t
    rw [hP]
    exact coloring_divides V t
  · exact_mod_cast tableau_divides V μ

private lemma remove_error {a b m : ℤ} (ha : m ∣ a) (hb : m ∣ b) (h : a < b + m) :
    a ≤ b := by
  by_contra! lt
  have le := Int.le_of_dvd (by omega : 0 < a-b) (dvd_sub ha hb)
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2509_02841_R1.H2 := by
  intro recov lower V _ _ free size n table entry
  obtain ⟨P,hP,_⟩ := inverse_exists_unique V
  obtain ⟨a,ha,exp⟩ := recov n P
  rw [hP, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (chrom_degree V)),
    if_pos rfl] at exp
  let slack (μ : n.Partition) := (coeff (a μ) P - (table μ : ℤ)).toNat
  have sum (μ : n.Partition) : (table μ : ℤ) + slack μ = coeff (a μ) P := by
    have le : (table μ : ℤ) ≤ coeff (a μ) P := by
      apply remove_error _ _ (lower V free size P hP μ _ (ha μ))
      · exact_mod_cast tableau_divides V μ
      · apply reflect_dvd
        intro t
        rw [hP]
        exact coloring_divides V t
    unfold slack
    omega
  refine ⟨slack,?_⟩
  intro d
  rw [← coloringEntry V d,exp,coeff_sum]
  apply sum_congr rfl
  intro μ _
  rw [coeff_C_mul, sum μ]
  exact congrArg (fun z : ℤ => coeff (a μ) P * z) (elementaryEntry μ d)

/-- Any solution of the counting equations fixes every inverse coefficient. -/
theorem equivalence : OMA.R_arxiv_2509_02841_R1.H2 ↔ H2 := by
  refine ⟨?_, main reconstruction⟩
  intro sys V _ _ free size n P hP μ d hd
  obtain ⟨slack,hs⟩ := sys V free size
  let c (ν : n.Partition) := (Nat.card {T : Cells ν ≃ V // IsStrong T} : ℤ) + slack ν
  have expansion : chromaticPolynomial V = ∑ ν, C (c ν) * esymmPart (Fin n) ℤ ν := by
    ext t
    rw [coloringEntry V t, hs t, coeff_sum]
    apply sum_congr rfl
    intro ν _
    rw [coeff_C_mul]
    exact congrArg (fun z : ℤ => c ν * z) (elementaryEntry ν t).symm
  choose a ha using (fun ν : n.Partition => encode ν)
  have polynomial : P = ∑ ν, monomial (a ν) (c ν) := by
    apply esymmAlgHom_injective ℤ (Fintype.card_fin n).ge
    apply Subtype.ext
    rw [hP, expansion, esymmAlgHom_apply, map_sum]
    apply sum_congr rfl
    intro ν _
    rw [← esymmAlgHom_apply]
    change _ = esymmAlgHomMonomial (Fin n) (a ν) (c ν)
    rw [substitution, ha ν]
    rfl
  let _ := aut_finite V
  have hp : 0 < (Nat.card (V ≃o V) : ℤ) := by exact_mod_cast Nat.card_pos
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ hp)
  rw [polynomial,coeff_sum,sum_eq_single μ]
  · rw [coeff_monomial, if_pos (code_injective ((ha μ).trans hd.symm))]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · intro ν _ ne
    have neq : a ν ≠ d := by
      intro e
      exact ne (Nat.Partition.ext ((ha ν).symm.trans (by rw [e,hd])))
    rw [coeff_monomial, if_neg neq]
  · simp


end OMA.R_arxiv_2509_02841_R1_H2_R2
