import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1


open scoped BigOperators ENNReal

private abbrev Regular (Q : Type) := lp (fun _ : Q => ℝ) 2

private theorem mem_regular_iff {Q : Type} (f : Q → ℝ) :
    Memℓp f 2 ↔ Summable (fun x => (f x) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp [sq_abs]

private theorem regular_norm_sq {Q : Type} (f : Regular Q) :
    ‖f‖ ^ 2 = ∑' x : Q, (f x) ^ 2 := by
  simpa [Real.rpow_natCast, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

private def shift {Q : Type} [Group Q] (s : Q) (f : Regular Q) : Regular Q :=
  ⟨fun x => f (s⁻¹ * x), (mem_regular_iff _).mpr <|
    (Equiv.mulLeft s⁻¹).summable_iff.mpr ((mem_regular_iff _).mp f.2)⟩

private theorem shift_apply {Q : Type} [Group Q] (s : Q) (f : Regular Q) (x : Q) :
    shift s f x = f (s⁻¹ * x) := rfl

private noncomputable def regularRep (Q : Type) [Group Q] :
    Q →* (Regular Q ≃ₗᵢ[ℝ] Regular Q) where
  toFun s :=
    { toLinearEquiv :=
        { toFun := shift s
          invFun := shift s⁻¹
          left_inv := by intro f; ext x; simp [shift_apply]
          right_inv := by intro f; ext x; simp [shift_apply]
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      norm_map' := by
        intro f
        change ‖shift s f‖ = ‖f‖
        have h : ‖shift s f‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [regular_norm_sq, regular_norm_sq]
          exact (Equiv.mulLeft s⁻¹).tsum_eq (fun x : Q => (f x) ^ 2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  map_one' := by
    ext f x
    change f ((1 : Q)⁻¹ * x) = f x
    simp
  map_mul' s t := by
    ext f x
    change f ((s * t)⁻¹ * x) = f (t⁻¹ * (s⁻¹ * x))
    simp [mul_assoc]

private def HasKazhdanPair (Q : Type) [Group Q] : Prop :=
  ∃ (K : Finset Q) (δ : ℝ), 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (π : Q →* (E ≃ₗᵢ[ℝ] E)),
      (∃ v : E, v ≠ 0 ∧ ∀ s ∈ K, ‖π s v - v‖ < δ * ‖v‖) →
      ∃ v : E, v ≠ 0 ∧ ∀ q, π q v = v

private theorem spectral_of_kazhdan {Q : Type} [Group Q] [DecidableEq Q] (h : HasKazhdanPair Q) :
    ∃ (K : Finset Q) (ε : ℝ), 0 < ε ∧
      ((∃ f : Q →₀ ℝ, f ≠ 0 ∧
        ∀ s ∈ K, ∑ x ∈ f.support ∪ f.support.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 <
          ε * ∑ x ∈ f.support, (f x) ^ 2) →
      ∃ v : Q → ℝ, v ≠ 0 ∧ Summable (fun x => (v x) ^ 2) ∧ ∀ q x, v (q * x) = v x) := by
  obtain ⟨K, δ, hδ, hK⟩ := h
  refine ⟨K, δ ^ 2, sq_pos_of_pos hδ, ?_⟩
  rintro ⟨f, hf, hsmall⟩
  let u : Regular Q := ⟨fun x => f x, (mem_regular_iff (fun x => f x)).mpr <|
    summable_of_ne_finset_zero (s := f.support) fun x hx => by
      simp [Finsupp.notMem_support_iff.mp hx]⟩
  have hu : u ≠ 0 := fun hzero => hf (Finsupp.ext fun x => congrArg (fun g : Regular Q => g x) hzero)
  have hnorm : ‖u‖ ^ 2 = ∑ x ∈ f.support, (f x) ^ 2 := by
    rw [regular_norm_sq]
    change (∑' x : Q, (f x) ^ 2) = ∑ x ∈ f.support, (f x) ^ 2
    exact tsum_eq_sum fun x hx => by simp [Finsupp.notMem_support_iff.mp hx]
  have hshift (s : Q) :
      ‖regularRep Q s u - u‖ ^ 2 =
        ∑ x ∈ f.support ∪ f.support.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 := by
    rw [regular_norm_sq]
    change (∑' x : Q, (f (s⁻¹ * x) - f x) ^ 2) =
      ∑ x ∈ f.support ∪ f.support.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2
    apply tsum_eq_sum
    intro x hx
    have hx₁ : x ∉ f.support := fun hm => hx (Finset.mem_union_left _ hm)
    have hx₂ : s⁻¹ * x ∉ f.support := by
      intro hm
      exact hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s⁻¹ * x, hm, by simp⟩))
    change (f (s⁻¹ * x) - f x) ^ 2 = 0
    simp [Finsupp.notMem_support_iff.mp hx₁, Finsupp.notMem_support_iff.mp hx₂]
  obtain ⟨v, hv, hinv⟩ := hK (Regular Q) (regularRep Q) ⟨u, hu, fun s hs => by
    have hlt := hsmall s hs
    rw [← hshift, ← hnorm, ← mul_pow] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt⟩
  refine ⟨v, fun hzero => hv (by ext x; exact congrFun hzero x), (mem_regular_iff _).mp v.2, ?_⟩
  intro q x
  have heq := congrArg (fun g : Regular Q => g x) (hinv q⁻¹)
  change v ((q⁻¹)⁻¹ * x) = v x at heq
  simpa using heq

open Function Equiv Subgroup

private theorem orbit_subset_of_dense {L W : Type} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] (a : L →* Perm W)
    {D : Set L} (hD : Dense D) (b : L) (w : W) (hopen : IsOpen {b : L | a b w = w}) :
    ∃ d ∈ D, a d w = a b w := by
  let U : Set L := (fun e : L => b⁻¹ * e) ⁻¹' {e : L | a e w = w}
  have hU : IsOpen U := hopen.preimage (continuous_const.mul continuous_id)
  have hb : b ∈ U := by simp [U]
  obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty U hU ⟨b, hb⟩
  change a (b⁻¹ * d) w = w at hdU
  refine ⟨d, hdD, ?_⟩
  have h := congrArg (a b) hdU
  simpa [map_mul, map_inv, Perm.mul_apply] using h

private theorem compact_coset_space {L W : Type} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] (a : L →* Perm W) (P : Subgroup L) (w : W)
    (hstab : IsCompact {b : L | a b w = w}) (F : Finset W)
    (hF : ∀ b : L, ∃ p ∈ P, a p (a b w) ∈ F) :
    CompactSpace (L ⧸ P) := by
  classical
  let R : Finset W := F.filter (fun v => ∃ r : L, a r w = v)
  let r (v : R) : L := Classical.choose (Finset.mem_filter.mp v.2).2
  have hr (v : R) : a (r v) w = v := Classical.choose_spec (Finset.mem_filter.mp v.2).2
  let V : Set (L ⧸ P) :=
    ⋃ v : R, (fun k : L => ((k * (r v)⁻¹ : L) : L ⧸ P)) '' {b : L | a b w = w}
  have hV : IsCompact V := isCompact_iUnion fun v =>
    hstab.image (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
  have hcover : Set.univ ⊆ V := by
    intro q _
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p, hp, hmem⟩ := hF b⁻¹
    let v : R := ⟨a p (a b⁻¹ w), Finset.mem_filter.mpr ⟨hmem, p * b⁻¹, by
      rw [map_mul, Perm.mul_apply]⟩⟩
    let k : L := b * p⁻¹ * r v
    have hk : a k w = w := by
      rw [show k = b * p⁻¹ * r v from rfl, map_mul, Perm.mul_apply, hr v]
      change a (b * p⁻¹) (a p (a b⁻¹ w)) = w
      simp [map_mul, map_inv, Perm.mul_apply]
    apply Set.mem_iUnion.mpr
    refine ⟨v, k, hk, ?_⟩
    change ((k * (r v)⁻¹ : L) : L ⧸ P) = (b : L ⧸ P)
    apply QuotientGroup.eq.mpr
    have heq : (k * (r v)⁻¹)⁻¹ * b = p := by dsimp [k]; group
    rwa [heq]
  exact isCompact_univ_iff.mp (Set.eq_univ_of_univ_subset hcover ▸ hV)

private theorem discrete_of_finite_stabilizer {G L W : Type} [Group G] [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    (p : G →* L) (a : L →* Perm W) (w : W)
    (hopen : IsOpen {b : L | a b w = w})
    (hfin : Finite {g : G | a (p g) w = w}) :
    DiscreteTopology p.range := by
  let S : Set L := (fun g : {g : G | a (p g) w = w} => p g.1) '' Set.univ
  have hS : S.Finite := (Set.toFinite _).image _
  let U := {b : L | a b w = w} \ (S \ {1})
  have hU : IsOpen U := hopen.sdiff ((hS.subset Set.sdiff_subset).isClosed)
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have heq : Subtype.val ⁻¹' U = ({1} : Set p.range) := by
    ext b
    constructor
    · intro hb
      obtain ⟨g, hg⟩ := b.2
      have hbU : b.1 ∈ U := hb
      have hfix : a (p g) w = w := by
        rw [hg]
        exact hbU.1
      have hbS : b.1 ∈ S := ⟨⟨g, hfix⟩, Set.mem_univ _, hg⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by
        by_contra h
        exact hbU.2 ⟨hbS, h⟩))
    · rintro rfl
      change (1 : L) ∈ U
      simp [U]
  rw [← heq]
  exact hU.preimage continuous_subtype_val

private def productPerm {A B X Y : Type} [Group A] [Group B]
    (a : A →* Perm X) (b : B →* Perm Y) : A × B →* Perm (X × Y) where
  toFun p := (a p.1).prodCongr (b p.2)
  map_one' := by ext z <;> simp
  map_mul' p q := by ext z <;> simp [Perm.mul_apply]

private def vertexStabilizer {G W : Type} [Group G] (ρ : G →* Perm W) (w : W) :
    Subgroup G :=
  (MulAction.stabilizer (Perm W) w).comap ρ

private theorem edge_stabilizers_generate {G W : Type} [Group G] {T : SimpleGraph W}
    (ρ : G →* Perm W) (c : W → Bool) (hc : T.Connected)
    (hproper : ∀ u v, T.Adj u v → c u ≠ c v)
    (hAdj : ∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v))
    (hColor : ∀ g w, c (ρ g w) = c w)
    (hLocal : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
        T.Adj v a' → T.Adj v b' → a' ≠ b' →
        ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b')
    (x y : W) (hxy : T.Adj x y) :
    vertexStabilizer ρ x ⊔ vertexStabilizer ρ y = ⊤ := by
  let P := vertexStabilizer ρ x ⊔ vertexStabilizer ρ y
  let e (i : Bool) := if i then y else x
  have hEdge (i : Bool) : T.Adj (e i) (e (!i)) := by
    cases i
    · exact hxy
    · exact hxy.symm
  have hLe (i : Bool) : vertexStabilizer ρ (e i) ≤ P := by
    cases i
    · exact le_sup_left
    · exact le_sup_right
  let Covered (w : W) := ∃ p ∈ P, ∃ i, ρ p (e i) = w
  have hStep {u v} (huv : T.Adj u v) (hu : Covered u) : Covered v := by
    obtain ⟨p, hp, i, rfl⟩ := hu
    have h : T.Adj (ρ p (e i)) (ρ p (e (!i))) := hAdj p _ _ (hEdge i)
    by_cases heq : ρ p (e (!i)) = v
    · exact ⟨p, hp, !i, heq⟩
    obtain ⟨r, hr, hr' , _⟩ := hLocal _ _ _ _ _ h huv heq huv h (Ne.symm heq)
    have hs : p⁻¹ * r * p ∈ vertexStabilizer ρ (e i) := by
      change ρ (p⁻¹ * r * p) (e i) = e i
      simp [map_mul, map_inv, Perm.mul_apply, hr]
    have hrp : r * p ∈ P := by
      have hmem := P.mul_mem hp (hLe i hs)
      simpa [mul_assoc] using hmem
    exact ⟨r * p, hrp, !i, by simpa [map_mul, Perm.mul_apply] using hr'⟩
  have hWalk {u v} (p : T.Walk u v) : Covered u → Covered v := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hStep h hu)
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨p⟩ := hc.preconnected x (ρ g x)
  obtain ⟨k, hk, i, he⟩ := hWalk p ⟨1, P.one_mem, false, by simp [e]⟩
  have hColor' : c (e i) = c x := by
    rw [← hColor k (e i), he, hColor]
  have hi : i = false := by
    cases i
    · rfl
    · exact False.elim ((hproper x y hxy) hColor'.symm)
  subst i
  have hfix : k⁻¹ * g ∈ vertexStabilizer ρ x := by
    change ρ (k⁻¹ * g) x = x
    rw [map_mul, Perm.mul_apply, ← he]
    simp [map_inv, e]
  have hmem := P.mul_mem hk (hLe false hfix)
  simpa [mul_assoc] using hmem

private theorem compact_stabilizers_generate {G L W : Type} [Group G] [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] (p : G →* L) (hp : DenseRange p)
    (a : L →* Perm W) (ρ : G →* Perm W) (ha : a.comp p = ρ) (x y : W)
    (hx : IsOpen {l : L | a l x = x} ∧ IsCompact {l : L | a l x = x})
    (hy : IsCompact {l : L | a l y = y})
    (hGenerators : vertexStabilizer ρ x ⊔ vertexStabilizer ρ y = ⊤) :
    ∃ U V : Subgroup L, IsCompact (U : Set L) ∧ IsCompact (V : Set L) ∧ U ⊔ V = ⊤ := by
  let U := vertexStabilizer a x
  let V := vertexStabilizer a y
  refine ⟨U, V, hx.2, hy, eq_top_iff.mpr ?_⟩
  intro l _
  have hsub (w : W) : vertexStabilizer ρ w ≤ (vertexStabilizer a w).comap p := by
    intro g hg
    change (a.comp p) g w = w
    rw [ha]
    exact hg
  have hgmem (g : G) : p g ∈ U ⊔ V := by
    have hle : vertexStabilizer ρ x ⊔ vertexStabilizer ρ y ≤ (U ⊔ V).comap p :=
      sup_le ((hsub x).trans (Subgroup.comap_mono le_sup_left))
        ((hsub y).trans (Subgroup.comap_mono le_sup_right))
    apply hle
    rw [hGenerators]
    trivial
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := orbit_subset_of_dense a hp l x hx.1
  have hfix : (p g)⁻¹ * l ∈ U := by
    change a ((p g)⁻¹ * l) x = x
    simp [map_mul, map_inv, Perm.mul_apply, ← hg]
  have hmem := (U ⊔ V).mul_mem (hgmem g) ((show U ≤ U ⊔ V from le_sup_left) hfix)
  simpa [mul_assoc] using hmem

private theorem neighbor_exists {W : Type} {T : SimpleGraph W} (w : W)
    (h : 6 ≤ Nat.card (T.neighborSet w)) : ∃ v, T.Adj w v := by
  by_contra hn
  have hempty : T.neighborSet w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hn ⟨v, hv⟩
  have hzero : Nat.card (T.neighborSet w) = 0 := by rw [hempty]; simp
  omega

private theorem compact_normal_projection {G L W : Type} [Group G] [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] (p : G →* L)
    (a : L →* Perm W) (ρ : G →* Perm W) (ha : a.comp p = ρ)
    (N : Subgroup G) (w : W) (hstab : IsCompact {l : L | a l w = w})
    (E : Finset W) (hE : ∀ v : W, ∃ n ∈ N, ρ n v ∈ E) :
    CompactSpace (L ⧸ (N.map p).topologicalClosure) := by
  apply compact_coset_space a _ w hstab E
  intro l
  obtain ⟨n, hn, hne⟩ := hE (a l w)
  have hm : p n ∈ N.map p := ⟨n, hn, rfl⟩
  exact ⟨p n, (N.map p).le_topologicalClosure hm, by
    change (a.comp p) n (a l w) ∈ E
    rwa [ha]⟩

/-- Shalom's quotient theorem for a uniform lattice with dense projections.
Compact generation by compact subgroups rules out continuous real characters.
The two quotients by the projected normal closures are compact. -/
def H1 : Prop :=
  ∀ (G A B : Type) [Group G] [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B]
    [T2Space A] [T2Space B] [LocallyCompactSpace A] [LocallyCompactSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    (f : G →* A) (g : G →* B),
    Function.Injective (f.prod g) → DenseRange f → DenseRange g →
    DiscreteTopology (f.prod g).range → CompactSpace ((A × B) ⧸ (f.prod g).range) →
    (∃ U V : Subgroup A, IsCompact (U : Set A) ∧ IsCompact (V : Set A) ∧ U ⊔ V = ⊤) →
    (∃ U V : Subgroup B, IsCompact (U : Set B) ∧ IsCompact (V : Set B) ∧ U ⊔ V = ⊤) →
    ∀ (N : Subgroup G) [N.Normal],
      CompactSpace (A ⧸ (N.map f).topologicalClosure) →
      CompactSpace (B ⧸ (N.map g).topologicalClosure) →
      ∃ (K : Finset (G ⧸ N)) (δ : ℝ), 0 < δ ∧
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
          (π : (G ⧸ N) →* (E ≃ₗᵢ[ℝ] E)),
          (∃ v : E, v ≠ 0 ∧ ∀ s ∈ K, ‖π s v - v‖ < δ * ‖v‖) →
          ∃ v : E, v ≠ 0 ∧ ∀ q, π q v = v

/-- Complete a graph action in the topology of pointwise convergence.
This gives a dense map to a Hausdorff second countable group whose
vertex stabilizers are compact and open. -/
def H2 : Prop :=
  ∀ (G W : Type) [Group G] (T : SimpleGraph W) (ρ : G →* Perm W),
    T.Connected → (∀ w, (T.neighborSet w).Finite) →
    (∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v)) →
    ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L),
      IsTopologicalGroup L ∧ T2Space L ∧ SecondCountableTopology L ∧
      ∃ (p : G →* L) (a : L →* Perm W),
        DenseRange p ∧ Function.Injective a ∧ a.comp p = ρ ∧
        ∀ w : W, IsOpen {l : L | a l w = w} ∧ IsCompact {l : L | a l w = w}

theorem main : H1 → H2 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  classical
  intro h1 h2 G hG hFG V T c ρ hTree hFaith hStab hCoc N hN hNe hNormal dQ
  obtain ⟨A, hA, tA, topA, sepA, scA, f, a, hf, ha, ea, Ka⟩ :=
    h2 G (V 0) (T 0) (ρ 0) (hTree 0).1.connected
      (fun v => ((hTree 0).2.2.2.2.1 v).1) (hTree 0).2.2.1
  obtain ⟨B, hB, tB, topB, sepB, scB, g, b, hg, hb, eb, Kb⟩ :=
    h2 G (V 1) (T 1) (ρ 1) (hTree 1).1.connected
      (fun v => ((hTree 1).2.2.2.2.1 v).1) (hTree 1).2.2.1
  obtain ⟨x⟩ := (hTree 0).1.connected.nonempty
  obtain ⟨y⟩ := (hTree 1).1.connected.nonempty
  let α := productPerm a b
  have e0 (u : G) (v : V 0) : a (f u) v = ρ 0 u v :=
    congrArg (fun m : G →* Perm (V 0) => m u v) ea
  have e1 (u : G) (v : V 1) : b (g u) v = ρ 1 u v :=
    congrArg (fun m : G →* Perm (V 1) => m u v) eb
  have hinj : Injective (f.prod g) := by
    apply (MonoidHom.ker_eq_bot_iff (f.prod g)).mp
    refine le_antisymm (fun u hu => ?_) bot_le
    have hu' : (f u, g u) = 1 := hu
    have hf1 : f u = 1 := congrArg Prod.fst hu'
    have hg1 : g u = 1 := congrArg Prod.snd hu'
    apply hFaith u
    intro i
    fin_cases i
    · have he : (a.comp f) u = a (1 : A) := congrArg a hf1
      simpa [ea] using he
    · have he : (b.comp g) u = b (1 : B) := congrArg b hg1
      simpa [eb] using he
  have hstab_eq : {l : A × B | α l (x, y) = (x, y)} =
      {l : A | a l x = x} ×ˢ {l : B | b l y = y} := by
    ext l
    simp [α, productPerm, Prod.ext_iff]
  have hkOpen : IsOpen {l : A × B | α l (x, y) = (x, y)} := by
    rw [hstab_eq]
    exact (Ka x).1.prod (Kb y).1
  have hkCompact : IsCompact {l : A × B | α l (x, y) = (x, y)} := by
    rw [hstab_eq]
    exact (Ka x).2.prod (Kb y).2
  have hdiscrete : DiscreteTopology (f.prod g).range := by
    apply discrete_of_finite_stabilizer (f.prod g) α (x, y) hkOpen
    exact Finite.of_injective (fun u : {u : G | α ((f.prod g) u) (x, y) = (x, y)} =>
      (⟨u.1, by
        have he := Prod.mk.inj u.2
        exact ⟨(e0 u.1 x).symm.trans he.1, (e1 u.1 y).symm.trans he.2⟩⟩ :
        {u : G | ρ 0 u x = x ∧ ρ 1 u y = y})) (fun u v h =>
          Subtype.ext (congrArg (fun z : {u : G | ρ 0 u x = x ∧ ρ 1 u y = y} => z.1) h))
  obtain ⟨F, hF⟩ := hCoc
  have hcompact : CompactSpace ((A × B) ⧸ (f.prod g).range) := by
    apply compact_coset_space α _ (x, y) hkCompact F
    intro l
    obtain ⟨u, hu⟩ := hF (α l (x, y))
    exact ⟨(f.prod g) u, ⟨u, rfl⟩, by simpa [α, productPerm, e0, e1] using hu⟩
  have : LocallyCompactSpace A := (Ka x).2.locallyCompactSpace_of_mem_nhds_of_group
    ((Ka x).1.mem_nhds (show a 1 x = x by simp))
  have : LocallyCompactSpace B := (Kb y).2.locallyCompactSpace_of_mem_nhds_of_group
    ((Kb y).1.mem_nhds (show b 1 y = y by simp))
  obtain ⟨E0, hE0⟩ := (hNormal 0).2.1
  obtain ⟨E1, hE1⟩ := (hNormal 1).2.1
  obtain ⟨x', hx'⟩ := neighbor_exists x ((hTree 0).2.2.2.2.1 x).2
  obtain ⟨y', hy'⟩ := neighbor_exists y ((hTree 1).2.2.2.2.1 y).2
  have hgen (i : Fin 2) (u v : V i) (h : (T i).Adj u v) :
      vertexStabilizer (ρ i) u ⊔ vertexStabilizer (ρ i) v = ⊤ :=
    edge_stabilizers_generate (ρ i) (c i) (hTree i).1.connected (hTree i).2.1
      (hTree i).2.2.1 (hTree i).2.2.2.1 (hTree i).2.2.2.2.2.2 u v h
  exact spectral_of_kazhdan (h1 G A B f g hinj hf hg hdiscrete hcompact
    (compact_stabilizers_generate f hf a (ρ 0) ea x x' (Ka x) (Ka x').2 (hgen 0 x x' hx'))
    (compact_stabilizers_generate g hg b (ρ 1) eb y y' (Kb y) (Kb y').2 (hgen 1 y y' hy')) N
    (compact_normal_projection f a (ρ 0) ea N x (Ka x).2 E0 hE0)
    (compact_normal_projection g b (ρ 1) eb N y (Kb y).2 E1 hE1))

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
