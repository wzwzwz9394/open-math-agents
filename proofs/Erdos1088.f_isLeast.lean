import FormalConjectures.ErdosProblems.«1088»

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/184806
-- Credit: @JHFYZ for the dimension induction and geometric bounds.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0d97c12a9535acee375e6bfb1407b9826c6d029/proofs/Erdos1088.f_isLeast.lean (via LTS Wiki)

/-!
Use one dimension induction for both kinds of forbidden sets.
In homogeneous coordinates on the paraboloid, squared distances are linear.
Each bad equation is a hyperplane missing the lifted center. Thus there
is no need for a second greedy argument inside a sphere.
The greedy union count and the insertion identity are from the preceding proof.
-/

open Finset Erdos1088
open scoped RealInnerProductSpace EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1088.f_isLeast := by
  intro d n
  suffices h : (cardSet d n).Nonempty from ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩
  classical
  have hg {T : Finset (ℝ^d)} {M B}
      (hb : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (T.filter fun y => dist y a = dist y b).card ≤ M)
      (hs : ∀ a ∈ T, ∀ r > 0, (T.filter fun y => dist y a = r).card ≤ B) :
      ∀ m, m + m ^ 3 * (M + B) ≤ T.card → ∃ u ⊆ T, u.card = m ∧ PairwiseDistancesDistinct u := fun m => by
    induction m with
    | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp [PairwiseDistancesDistinct, distinctDistances, distanceSet]⟩
    | succ m ih =>
      intro hT
      have hlt : m + m ^ 3 * (M + B) < T.card := by
        have := Nat.mul_le_mul_right (M + B) (Nat.pow_le_pow_left (by omega : m ≤ m + 1) 3); omega
      obtain ⟨u, hu, huc, hup⟩ := ih hlt.le
      let F (p : ℝ^d × ℝ^d × ℝ^d) :=
        (if p.1 ≠ p.2.1 then T.filter fun y => dist y p.1 = dist y p.2.1 else ∅) ∪
        (if p.2.1 ≠ p.2.2 then T.filter fun y => dist y p.1 = dist p.2.1 p.2.2 else ∅)
      have hF : ((u ×ˢ (u ×ˢ u)).biUnion F).card ≤ m ^ 3 * (M + B) :=
        (card_biUnion_le.trans (sum_le_card_nsmul _ _ (M + B) fun ⟨a, b, c⟩ hp => by
          simp only [mem_product] at hp
          refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · split_ifs with e; exact hb a (hu hp.1) b (hu hp.2.1) e; simp
          · split_ifs with e; exact hs a (hu hp.1) _ (dist_pos.mpr e); simp)).trans_eq
          (by simp [huc, pow_succ, mul_assoc])
      obtain ⟨y, hyT, hyb⟩ := exists_mem_notMem_of_card_lt_card
        ((card_union_le u _).trans_lt (by omega) : (u ∪ (u ×ˢ (u ×ˢ u)).biUnion F).card < T.card)
      have hy : y ∉ u := fun h => hyb (mem_union_left _ h)
      have hinj : Set.InjOn (dist y) u := fun a ha b hb h =>
        by_contra fun e => hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, a), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, ha⟩⟩,
            mem_union_left _ (by simp [e, hyT, h])⟩))
      have hd : Disjoint (distanceSet u) (u.image (dist y)) := by
        refine disjoint_right.mpr ?_
        rintro _ hx hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨⟨b, c⟩, hbc, eq⟩ := mem_image.mp hz
        obtain ⟨hb, hc, e⟩ := mem_offDiag.mp hbc
        exact hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, c), by simp [ha, hb, hc], mem_union_right _ (by simp [e, hyT, ← eq])⟩))
      have hnew : distanceSet (insert y u) = distanceSet u ∪ u.image (dist y) := by
        simp [distanceSet, offDiag_insert hy, image_union, singleton_product, product_singleton,
          map_eq_image, image_image, Function.comp_def, union_assoc,
          show (fun a => dist a y) = dist y from
            funext fun a => dist_comm a y]
      refine ⟨insert y u, insert_subset hyT hu, by rw [card_insert_of_notMem hy, huc], ?_⟩
      unfold PairwiseDistancesDistinct distinctDistances at hup ⊢
      rw [hnew, card_union_of_disjoint hd, card_image_of_injOn hinj, hup, card_insert_of_notMem hy,
        Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

  let lift (y : ℝ^d) := (y, ‖y‖ ^ 2, (1 : ℝ))
  let D (a : ℝ^d) : ((ℝ^d) × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.2.1 - 2 * ⟪a, x.1⟫ + ‖a‖ ^ 2 * x.2.2
      map_add' := by intros; simp [inner_add_right]; ring
      map_smul' := by intros; simp [inner_smul_right]; ring }
  have sq (a y) : D a (lift y) = dist y a ^ 2 := by
    simp [D, lift, dist_comm y a, dist_eq_norm, norm_sub_sq_real]
    ring
  have hd : ∀ k, ∃ N, ∀ U : Submodule ℝ ((ℝ^d) × ℝ × ℝ), Module.finrank ℝ U ≤ k →
      ∀ S : Finset (ℝ^d), (∀ y ∈ S, lift y ∈ U) → N ≤ S.card → HasSubsetWithDistinctDistances n S := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, fun U h S e hS => ?_⟩
      obtain ⟨y, hy⟩ := card_pos.mp hS
      have := e y hy
      simp [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h), lift] at this
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨n + n ^ 3 * (M + M), fun U h S e hS => ?_⟩
      by_contra hn
      have cut {a} (ha : a ∈ S) {p : (ℝ^d) → Prop} [DecidablePred p]
          (L : ((ℝ^d) × ℝ × ℝ) →ₗ[ℝ] ℝ) (ne : L (lift a) ≠ 0)
          (hL : ∀ y, p y → L (lift y) = 0) : (S.filter p).card ≤ M := by
        by_contra! hgt
        have lt : U ⊓ L.ker < U := lt_of_le_of_ne inf_le_left fun h => ne (h ▸ e a ha).2
        obtain ⟨u, hu, hc, hp⟩ := hM _ (Nat.lt_succ_iff.mp
          ((Submodule.finrank_lt_finrank_of_lt lt).trans_le h)) _
          (fun y hy => ⟨e y (mem_filter.mp hy).1, hL y (mem_filter.mp hy).2⟩) hgt.le
        exact hn ⟨u, hu.trans (filter_subset _ _), hc, hp⟩
      apply hn
      refine hg (fun a ha b _ ab => cut ha (D a - D b) ?_ ?_)
        (fun a ha r hr => cut ha (D a - r^2 • LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ (ℝ^d) (ℝ × ℝ)) ?_ ?_) n hS
      · simp [sq, ab]
      · intro y hy; simp [sq, hy]
      · simp [sq, hr.ne', show (lift a).2.2 = 1 from rfl]
      · intro y hy; simp [sq, hy, show (lift y).2.2 = 1 from rfl]
  obtain ⟨N, hN⟩ := hd (Module.finrank ℝ ((ℝ^d) × ℝ × ℝ))
  exact ⟨max n N, le_max_left _ _, fun S hS => hN ⊤ (by simp) S (by simp) (by omega)⟩
