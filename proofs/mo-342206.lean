import OMAStatements.S_mo_342206
-- The vertex x_0 of a compatible family satisfies x_0 = l (r x_0), by testing leastness at the 1-simplex (l r x_0, x_0).
-- For the counterexample: every s ⊆ Bool or its complement is a lower set, and g s = g s * h s = h s once g, h agree on the complement.
open OMA.S_mo_342206
section
variable {U X : Type} [CompleteLattice U] [CompleteLattice X] {l : X → U} {r : U → X}
theorem T (h : GaloisConnection l r) (x : Tot r) n i : (x.1 n).1 i = l (r ((x.1 0).1 0)) := by
  have a n i : (x.1 0).1 0 ≤ (x.1 n).1 i := (x.2 0 n ⟨fun _ => i, fun _ _ _ => le_rfl⟩).1 0
  have g n i (w : Cech r n) (k : (x.1 0).1 0 ≤ w.1 i) : x.1 n ≤ w := (x.2 0 n ⟨fun _ => i, fun _ _ _ => le_rfl⟩).2 fun j => by rwa [Fin.fin_one_eq_zero j]
  exact (g n i ⟨fun _ => _, fun _ _ => rfl⟩ ((a 1 0).trans (g 1 1 ⟨![l (r ((x.1 0).1 0)), (x.1 0).1 0], by simp [Fin.forall_fin_two, h.u_l_u_eq_u]⟩ le_rfl 0)) i).antisymm ((h.l_u_le _).trans (a n i))
theorem I (h : GaloisConnection l r) : IsEffectiveEpi l r ↔ Function.Surjective r := by
  refine ⟨fun ⟨e, k⟩ y => ⟨l y, e.injective (Subtype.ext (funext fun n => Subtype.ext (funext fun i => by rw [k, k, h.l_u_l_eq_l])))⟩, fun s => ?_⟩
  have s y : r (l y) = y := by
    obtain ⟨u, rfl⟩ := s y
    exact h.u_l_u_eq_u u
  exact ⟨{ toFun y := ⟨fun n => ⟨fun _ => l y, fun _ _ => rfl⟩, fun m n φ => ⟨fun _ => le_rfl, fun w k i => (h ..).2 (w.2 (φ 0) i ▸ (h ..).1 (k 0))⟩⟩
           invFun x := r ((x.1 0).1 0)
           left_inv := s
           right_inv x := Subtype.ext (funext fun n => Subtype.ext (funext fun i => (T h x n i).symm))
           map_rel_iff' := ⟨fun k => ((h ..).1 (k 0 0)).trans_eq (s _), fun k _ _ => h.monotone_l k⟩ }, fun _ _ _ => rfl⟩
end
theorem E {Q : Type} [CompleteLattice Q] [CommMonoid Q] [IsQuantale Q] {g h : Set Bool → Q} (G : IsQuantaleHom g) (H : IsQuantaleHom h) {s} (e : g sᶜ = h sᶜ) : g s = g s * h s := by
  have b := G.map_sSup ∅
  conv_lhs => rw [← mul_one (g s), ← H.map_one, ← sup_compl_eq_top (x:=s), ← sSup_pair, H.map_sSup, Set.image_pair, mul_sSup_distrib, iSup_pair, ← e, ← G.map_mul, inf_compl_eq_bot]
  simp_all
theorem OMA.solution : type_of% @OMA.S_mo_342206.main := by
  refine ⟨fun U X _ _ l r h => ⟨fun m n φ => ⟨fun x => ⟨fun i => ⨅ w : {w // x ≤ Cech.pull r φ w}, w.1.1 i, fun i j => by simp only [h.u_iInf, fun w : Cech r n => w.2 i j]⟩, fun x w => ⟨fun k i => (le_iInf fun v => v.2 i).trans (k (φ i)), fun k i => iInf_le_of_le ⟨w, k⟩ le_rfl⟩⟩, fun x => ⟨_, T h x⟩, (I h).trans ⟨fun s => ?_, fun c y => ⟨l y, (c _ _ (h.le_u_l y) (h.l_u_l_eq_l y).symm).symm⟩⟩, I h, fun c => (I h).2 fun y => ⟨l y, (c _ _ (h.l_u_l_eq_l y).le).antisymm (h.le_u_l y)⟩⟩, LowerSet Bool, Set Bool, inferInstance, inferInstance, ⟨⟨⟨(↑), LowerSet.coe_inf⟩, LowerSet.coe_top⟩, fun S => by simp [LowerSet.coe_sSup, Set.sSup_eq_sUnion, Set.sUnion_image]⟩, fun _ _ _ e => SetLike.coe_injective e, fun s => ?_, fun Q _ _ _ g h G H e => funext fun s => ?_⟩
  · intro x y _ e
    obtain ⟨u, rfl⟩ := s x
    obtain ⟨v, rfl⟩ := s y
    rw [← h.u_l_u_eq_u u, e, h.u_l_u_eq_u]
  · have ⟨a, e⟩ := s {true}
    simpa using e.le (a.lower (Bool.false_le true) (e.ge rfl))
  · have : IsLowerSet s ∨ IsLowerSet sᶜ := by
      simp [IsLowerSet]
      tauto
    obtain a|a := this
    · exact e ⟨s, a⟩
    · have e := e ⟨_, a⟩
      rw [E G H e, mul_comm, ← E H G e.symm]
