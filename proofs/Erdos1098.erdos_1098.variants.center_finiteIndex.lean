import FormalConjectures.ErdosProblems.«1098»
import Mathlib.GroupTheory.CosetCover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e1f5cda9194ebad544c26575a89b5d15655f835/proofs/Erdos1098.erdos_1098.variants.center_finiteIndex.lean (via LTS Wiki)
-- Source: https://doi.org/10.1017/S1446788700019303 (Neumann, 1976)

/-!
We keep the finite-index cover, the quotient argument for virtually
abelian groups and the final transversal from the previous LTS proof.

Inside the FC-centre maximize a clique s which can still be enlarged
by one point p. This is possible for any side condition on a clique,
since a nonempty chain has finite union and thus a greatest member.
The common centralizer of s and p inside the FC-centre is abelian.
Otherwise two noncommuting x,y in it let us add px to s while still
reserving py for the next enlargement.
-/

section
open Subgroup
open scoped Pointwise Classical

private abbrev C {G : Type*} [Group G] (x : G) := centralizer ({x} : Set G)

private def fC (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (C x).FiniteIndex}
  one_mem' := by
    have : C (1 : G) = ⊤ := by ext z; simp [C, mem_centralizer_singleton_iff]
    show (C (1 : G)).FiniteIndex; rw [this]; infer_instance
  mul_mem' := fun {x y} hx hy => by
    have : (C x).FiniteIndex := hx; have : (C y).FiniteIndex := hy
    exact finiteIndex_of_le (H := C x ⊓ C y) fun z hz => mem_centralizer_singleton_iff.2 (Commute.mul_right (mem_centralizer_singleton_iff.1 hz.1) (mem_centralizer_singleton_iff.1 hz.2)).eq
  inv_mem' := fun {x} hx => by
    have : C x⁻¹ = C x := by ext z; simp only [C, mem_centralizer_singleton_iff]; exact ⟨fun h => (Commute.inv_right_iff.1 h).eq, fun h => (Commute.inv_right_iff.2 h).eq⟩
    show (C x⁻¹).FiniteIndex; rwa [this]

private lemma maxc {G : Type*} [Group G]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (P : Set G → Prop) (h0 : P ∅) :
    ∃ s, Maximal (fun s => P s ∧ (Erdos1098.nonCommutingGraph G).IsClique s) s := by
  refine (zorn_subset_nonempty {s | P s ∧ (Erdos1098.nonCommutingGraph G).IsClique s}
    ?_ ∅ ⟨h0, by simp⟩).imp fun _ h => h.2
  intro c hc chain ne
  have hd := chain.directedOn
  have fin := h (⋃₀ c) ((SimpleGraph.isClique_sUnion hd).2 fun _ ht => (hc ht).2)
  obtain ⟨s, hs, sub⟩ := hd.exists_mem_subset_of_finite_of_subset_sUnion ne fin le_rfl
  exact ⟨s, hc hs, fun _ ht => Set.subset_sUnion_of_mem ht |>.trans sub⟩

private lemma fCI {G : Type*} [Group G] (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) : (fC G).FiniteIndex := by
  let F := fC G
  obtain ⟨s, hs⟩ := maxc h (fun s => s ⊆ (F : Set G)ᶜ) (Set.empty_subset _)
  have hcov (x : G) : x ∈ F ∨ ∃ y ∈ s, x ∈ C y := by
    by_contra! hn
    have hcl : (Erdos1098.nonCommutingGraph G).IsClique (insert x s) := hs.1.2.insert fun y hy _ =>
      (Erdos1098.nonCommutingGraph_adj x y).2 fun heq => hn.2 y hy (mem_centralizer_singleton_iff.2 heq)
    exact hn.2 x (hs.2 ⟨Set.insert_subset_iff.2 ⟨hn.1, hs.1.1⟩, hcl⟩ (Set.subset_insert x s) (Set.mem_insert x s)) (mem_centralizer_singleton_iff.2 rfl)
  let H : Option G → Subgroup G := Option.elim' F C; let I := insert none ((h s hs.1.2).toFinset.image some)
  have hc : (⋃ i ∈ I, (1 : G) • (H i : Set G)) = Set.univ := Set.eq_univ_of_forall fun x =>
    (hcov x).elim (fun hx => Set.mem_iUnion₂.2 ⟨none, by simp [I], by simpa [H] using hx⟩) fun ⟨y, hy, hxy⟩ => Set.mem_iUnion₂.2 ⟨some y, by simp [I, hy], by simpa [H] using hxy⟩
  obtain ⟨i, hi, hfi⟩ := exists_finiteIndex_of_leftCoset_cover hc
  cases i with | none => exact hfi | some y => exact (hs.1.1 (by simpa [I] using hi) hfi).elim

private lemma eaI {G : Type*} [Group G] [(fC G).FiniteIndex]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ D : Subgroup G, D.FiniteIndex ∧ ∀ a b : D, Commute (a : G) (b : G) := by
  obtain ⟨s, hs⟩ := maxc h (fun s => s ⊆ (fC G : Set G) ∧
    ∃ p ∈ fC G, ∀ z ∈ s, ¬ Commute z p) ⟨Set.empty_subset _, 1, one_mem _, by simp⟩
  obtain ⟨sf,p,hp,sep⟩ := hs.1.1
  let t := ((h s hs.1.2).insert p).toFinset
  have ht (z) : z ∈ t ↔ z ∈ insert p s := by simp [t]
  have : (⨅ z ∈ t, C z).FiniteIndex := finiteIndex_iInf' _
    fun z hz => (Set.insert_subset_iff.2 ⟨hp,sf⟩ : insert p s ⊆ (fC G : Set G)) ((ht z).1 hz)
  let D := fC G ⊓ ⨅ z ∈ t, C z
  refine ⟨D, inferInstance, fun x y => by_contra fun hxy => ?_⟩
  have cm (z : G) (hz : z ∈ insert p s) (a : D) : Commute (a : G) z :=
    mem_centralizer_singleton_iff.1 (mem_iInf.1 (mem_iInf.1 a.2.2 z) ((ht z).2 hz))
  have nc (a : D) (z : G) (hz : z ∈ s) (hc : Commute z (p*a)) : False :=
    sep z hz (by simpa [mul_assoc] using hc.mul_right (cm z (Or.inr hz) a).symm.inv_right)
  have f (a : D) : p * a ∈ fC G := mul_mem hp a.2.1
  suffices hh : p * x ∈ s from nc x _ hh (Commute.refl _)
  refine hs.2 ⟨⟨Set.insert_subset_iff.2 ⟨f x,sf⟩, p*y, f y, ?_⟩,
    hs.1.2.insert fun z hz _ hc => nc x z hz (Eq.symm hc)⟩
    (Set.subset_insert _ _) (Set.mem_insert _ _)
  rintro z (rfl | hz) hc
  · have eq := hc.eq
    rw [mul_assoc, mul_assoc p (y : G), (cm p (Or.inl rfl) x).left_comm,
      (cm p (Or.inl rfl) y).left_comm] at eq
    exact hxy (mul_left_cancel (mul_left_cancel eq))
  exact nc y z hz hc

private lemma cIA {G : Type*} [Group G] (D : Subgroup G) [D.FiniteIndex] (hD : ∀ a b : D, Commute (a : G) (b : G))
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) (g : G) : (C g).FiniteIndex := by
  let K := (C g).subgroupOf D; by_contra hn
  have hnot : ¬ K.FiniteIndex := fun hK => hn <|
    have : (K.map D.subtype).FiniteIndex := ⟨by rw [index_map_subtype]; exact mul_ne_zero hK.index_ne_zero ‹D.FiniteIndex›.index_ne_zero⟩
    finiteIndex_of_le (H := K.map D.subtype) fun _ ⟨_, hx, hx'⟩ => hx' ▸ hx
  have : Infinite (D ⧸ K) := not_finite_iff_infinite.1 fun _ => hnot K.finiteIndex_of_finite_quotient
  let f (q : D ⧸ K) := g * (q.out : G)
  have hsep (i j : D ⧸ K) (hc : Commute (f i) (f j)) : i = j := by
    let a := i.out; let b := j.out
    have hab : (a : G) * g * b = b * g * a := mul_left_cancel (a := g) (by simpa [f, a, b, mul_assoc] using hc.eq)
    have hcomm : g * ((a : G)⁻¹ * b) = (a : G)⁻¹ * b * g := calc
      g * ((a : G)⁻¹ * b) = g * (b * (a : G)⁻¹) := congrArg (g * ·) (hD a b).symm.inv_right.eq.symm
      _ = (a : G)⁻¹ * (a * g * b) * (a : G)⁻¹ := by group
      _ = (a : G)⁻¹ * (b * g * a) * (a : G)⁻¹ := congrArg (fun w : G => (a : G)⁻¹ * w * (a : G)⁻¹) hab
      _ = (a : G)⁻¹ * b * g := by group
    simpa [a, b] using (QuotientGroup.eq.2 (mem_centralizer_singleton_iff.2 hcomm.symm) : QuotientGroup.mk (s := K) a = QuotientGroup.mk (s := K) b)
  exact (Set.infinite_range_of_injective (f := f) fun i j hij => hsep i j (by rw [hij])) (h _ fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hne hc => hne (hi ▸ hj ▸ congrArg f (hsep i j (hi ▸ hj ▸ hc))))

theorem OMA.solution : type_of% @Erdos1098.erdos_1098.variants.center_finiteIndex := fun G _ =>
  ⟨fun h => by
    have := fCI h; obtain ⟨D, hDfi, hD⟩ := eaI h; have := hDfi
    obtain ⟨t, _, ht⟩ := exists_leftTransversal_of_FiniteIndex (D := D) (H := ⊤) le_top
    have : (⨅ i ∈ t, C (i : G)).FiniteIndex := finiteIndex_iInf' _ fun i _ => cIA D hD h i
    refine finiteIndex_of_le (H := D ⊓ ⨅ i ∈ t, C (i : G)) fun x hx => mem_center_iff.2 fun g => ?_
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 (show g ∈ ⋃ i ∈ t, (i : G) • (D : Set G) from ht.symm ▸ mem_top g)
    obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.1 hgi
    exact (Commute.mul_right (mem_centralizer_singleton_iff.1 ((mem_iInf.1 ((mem_iInf.1 hx.2) i)) hi)) (hD ⟨x, hx.1⟩ ⟨d, hd⟩)).eq.symm,
  fun h s hs => by
    have := h
    refine Set.Finite.of_finite_image (f := QuotientGroup.mk (s := center G)) (Set.toFinite _) fun x hx y hy hxy => by_contra fun hne => ?_
    exact (Erdos1098.nonCommutingGraph_adj x y).1 (hs hx hy hne) (by simpa using ((Commute.refl x).mul_right (mem_center_iff.1 (QuotientGroup.eq.1 hxy) x)).eq)⟩

end
