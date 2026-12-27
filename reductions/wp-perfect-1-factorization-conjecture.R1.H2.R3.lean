import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1

/-!
# From cuts to a binary polynomial for perfect one-factorizations

For each rooted matching erase just the root row of its permutation
matrix. For two such matrices A and B, a common closed cut away from the
root gives an indicator fixed by AB. Conversely, the support of a nonzero
fixed vector is permuted by two successive matching steps. Adjoining the
intermediate vertices gives a common closed cut. This works over any field.

Over the binary field the determinant of 1 - AB thus takes the values 0
and 1. Theorem determinant_expansion expresses the original integer sum
as a sum of these products lifted to integers, with no negative terms.
Lifting before summation matters when the number of solutions is even.

L selects symmetric, loopless permutation matrices with the prescribed
root edges. D tests the pairs. The question left open is whether L * D
survives modulo the Boolean relations. Theorem boolean_cube proves H1
and equivalence also establishes necessity of H2. Nonvanishing in the
ordinary polynomial ring alone would not suffice.

The matching enumeration is reproduced locally with credit below, since
a reduction may import its parent but not a sibling or a separate proof.
-/
namespace OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R3
open SimpleGraph Finset
open scoped Classical

open MvPolynomial

/-- A separation lemma for the Boolean cube. -/
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι (ZMod 2)),
  P ∉ Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι (ZMod 2))^2 - X i) ↔
    ∃ f : ι → ZMod 2, eval f P ≠ 0

/-- The remaining question is a polynomial nonmembership over the binary field.
There are no matching variables indexed by subsets or cuts. -/
def H2 : Prop := ∀ n : ℕ,
  let m := 2*n+1
  let V := Fin (m+1)
  let I := Fin m × V × V
  let R := MvPolynomial I (ZMod 2)
  let t := fun (c : Fin m) (x y : V) => (X (c,x,y) : R)
  let A := fun c => Matrix.of fun x y => if x = Fin.last m then 0 else t c x y
  let L := ∏ c, t c (Fin.last m) c.castSucc *
    ∏ x, ∑ y ∈ univ.erase x, t c x y * t c y x *
      ∏ z ∈ univ.erase y, (1 - t c x z)
  let D := ∏ i, ∏ j ∈ univ.filter (i < ·), (1 - A i * A j).det
  L * D ∉ Ideal.span (Set.range fun i : I => (X i : R)^2 - X i)

lemma bit (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have := ZMod.val_lt a
  have h : (0 : ZMod 2).val = 0 := by decide
  have k : (1 : ZMod 2).val = 1 := by decide
  exact or_iff_not_imp_left.mpr fun ne => ZMod.val_injective 2 (by
    have na : a.val ≠ (0 : ZMod 2).val := fun e => ne (ZMod.val_injective 2 e)
    omega)

theorem boolean_cube : H1 := by
  classical
  intro ι _ P
  let J := Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι (ZMod 2))^2 - X i)
  constructor
  · intro hp
    have make (s : Finset ι) : ∃ Q : MvPolynomial ι (ZMod 2), Q*P ∉ J ∧
        ∀ i ∈ s, Q * X i ∈ J ∨ Q * (X i - 1) ∈ J := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by simpa [J], by simp⟩
      | @insert i s _ ih =>
        obtain ⟨Q,hQ,h⟩ := ih
        have lift (u : MvPolynomial ι (ZMod 2)) (j : ι) (hj : j ∈ s) :
            u * Q * X j ∈ J ∨ u * Q * (X j - 1) ∈ J := by
          simp only [mul_assoc]
          exact (h j hj).imp (J.mul_mem_left _) (J.mul_mem_left _)
        have rel : (X i : MvPolynomial ι (ZMod 2))^2 - X i ∈ J :=
          Ideal.subset_span (Set.mem_range_self i)
        by_cases t : X i * Q * P ∈ J
        · refine ⟨(X i - 1) * Q, fun no => hQ ?_, ?_⟩
          · convert J.sub_mem t no using 1
            ring
          intro j hj
          rcases mem_insert.mp hj with rfl | rest
          · left
            convert J.mul_mem_left Q rel using 1
            ring
          exact lift _ _ rest
        · refine ⟨X i * Q, t, ?_⟩
          intro j hj
          rcases mem_insert.mp hj with rfl | rest
          · right
            convert J.mul_mem_left Q rel using 1
            ring
          exact lift _ _ rest
    obtain ⟨Q,hQ,h⟩ := make univ
    let f := fun i => if Q * X i ∈ J then (0 : ZMod 2) else 1
    have eq (p : MvPolynomial ι (ZMod 2)) : Q * (p - C (eval f p)) ∈ J := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q ih jh =>
        rw [map_add, map_add]
        convert J.add_mem ih jh using 1
        ring
      | mul_X p i ih =>
        have v : Q * (X i - C (f i)) ∈ J := by
          unfold f
          split
          · simpa
          · rw [map_one]; exact (h i (mem_univ _)).resolve_left (by assumption)
        rw [map_mul, map_mul, eval_X]
        convert J.add_mem (J.mul_mem_left (X i) ih) (J.mul_mem_left (C (eval f p)) v) using 1
        ring
    refine ⟨f, fun no => hQ ?_⟩
    simpa [no] using eq P
  · rintro ⟨f,ne⟩ hp
    have sub : J ≤ RingHom.ker (eval f) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      rw [map_sub, map_pow, eval_X]
      rcases bit (f i) with h | h <;> simp [h]
    exact ne (RingHom.mem_ker.mp (sub hp))

open Matrix in
lemma cut_matrix {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Field K]
    (r : V) (a b : V → V) (ia : Function.Involutive a) (ib : Function.Involutive b) :
    let A := fun (p : V → V) => Matrix.of fun x y => if x ≠ r ∧ p x = y then (1 : K) else 0
    (1 - A a * A b).det = 0 ↔ ∃ S : Finset V, S.Nonempty ∧ r ∉ S ∧
      (∀ x ∈ S, a x ∈ S) ∧ (∀ x ∈ S, b x ∈ S) := by
  intro A
  have action (p : V → V) (v : V → K) (x : V) :
      (A p *ᵥ v) x = if x = r then 0 else v (p x) := by
    by_cases h : x = r
    · simp [mulVec, dotProduct, A, h]
    · simp [mulVec, dotProduct, A, h]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨v, nv, fix⟩
    let T := univ.filter fun x => v x ≠ 0
    have mem (x : V) : x ∈ T ↔ v x ≠ 0 := by simp [T]
    have step (x : V) (hx : x ∈ T) :
        x ≠ r ∧ a x ≠ r ∧ b (a x) ∈ T := by
      have h := congrFun fix x
      rw [action, action] at h
      have ne := (mem x).mp hx
      split at h
      · contradiction
      split at h
      · contradiction
      exact ⟨by assumption, by assumption, (mem _).mpr (h ▸ ne)⟩
    have back : Set.SurjOn (b ∘ a) (↑T : Set V) ↑T :=
      surjOn_of_injOn_of_card_le _ (fun x hx => (step x hx).2.2)
        (ib.injective.comp ia.injective).injOn le_rfl
    have nonempty : T.Nonempty := by
      by_contra hn
      exact nv (funext fun x => by
        change v x = 0
        exact by_contra fun ne => hn ⟨x,(mem x).mpr ne⟩)
    refine ⟨T ∪ T.image a, nonempty.mono subset_union_left, ?_, ?_, ?_⟩
    · intro hr
      rcases mem_union.mp hr with h | h
      · exact (step _ h).1 rfl
      obtain ⟨x,hx,eq⟩ := mem_image.mp h
      exact (step _ hx).2.1 eq
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_union_right _ (mem_image_of_mem _ h)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [ia y]
      exact mem_union_left _ hy
    · intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨y,hy,rfl⟩ := back h
        change b (b (a y)) ∈ _
        rw [ib]
        exact mem_union_right _ (mem_image_of_mem _ hy)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (step _ hy).2.2
  · rintro ⟨S,⟨x,hx⟩,nr,ca,cb⟩
    let v := fun y => if y ∈ S then (1 : K) else 0
    have stable (p : V → V) (inv : Function.Involutive p) (cl : ∀ y ∈ S, p y ∈ S) :
        A p *ᵥ v = v := by
      funext y
      rw [action]
      by_cases eq : y = r
      · simp [v,eq,nr]
      have iff : p y ∈ S ↔ y ∈ S := ⟨fun h => inv y ▸ cl _ h, cl _⟩
      simp [v,eq,iff]
    refine ⟨v, fun h => ?_, by rw [stable b ib cb, stable a ia ca]⟩
    have := congrFun h x
    simp [v,hx] at this

lemma matrix_test {V : Type} [Fintype V] [DecidableEq V] (r : V)
    (M N : (completeGraph V).Subgraph) (p : M.IsPerfectMatching) (q : N.IsPerfectMatching) :
    let A := fun (G : (completeGraph V).Subgraph) => Matrix.of fun x y =>
      if x = r then (0 : ZMod 2) else if G.Adj x y then 1 else 0
    let closed := fun (G : (completeGraph V).Subgraph) (S : Finset V) =>
      ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S
    (1 - A M * A N).det = 0 ↔
      ∃ S : Finset V, S.Nonempty ∧ r ∉ S ∧ closed M S ∧ closed N S := by
  intro A closed
  have rep (G : (completeGraph V).Subgraph) (h : G.IsPerfectMatching) :
      ∃ a : V → V, Function.Involutive a ∧
        A G = Matrix.of (fun x y => if x ≠ r ∧ a x = y then (1 : ZMod 2) else 0) ∧
        ∀ S, closed G S ↔ ∀ x ∈ S, a x ∈ S := by
    have one := Subgraph.isPerfectMatching_iff.mp h
    choose a ha using fun x => (one x).exists
    have adj (x y) : G.Adj x y ↔ a x = y :=
      ⟨fun hy => (one x).unique (ha x) hy, fun he => he ▸ ha x⟩
    refine ⟨a, fun x => (adj _ _).mp (G.adj_symm (ha x)), ?_, ?_⟩
    · ext x y
      by_cases t : x = r <;> simp [A,t,adj]
    · intro S
      exact ⟨fun hc x hx => hc x hx _ (ha x),
        fun hc x hx y e => (adj x y).mp e ▸ hc x hx⟩
  obtain ⟨a,ia,ma,ca⟩ := rep M p
  obtain ⟨b,ib,mb,cb⟩ := rep N q
  rw [ma, mb]
  simp only [ca, cb]
  exact cut_matrix r a b ia ib

lemma row_test {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ZMod 2) (x : V) :
    (∑ y ∈ univ.erase x, f x y * f y x * ∏ z ∈ univ.erase y, (1 - f x z)) ≠ 0 ↔
      ∃ y, y ≠ x ∧ f x y = 1 ∧ f y x = 1 ∧ ∀ z, z ≠ y → f x z = 0 := by
  constructor
  · intro h
    obtain ⟨y,hy,ne⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [mul_ne_zero_iff, mul_ne_zero_iff, prod_ne_zero_iff] at ne
    refine ⟨y,(mem_erase.mp hy).1,(bit _).resolve_left ne.1.1,
      (bit _).resolve_left ne.1.2, fun z hz => ?_⟩
    apply (bit _).resolve_right
    intro bad
    exact ne.2 z (mem_erase.mpr ⟨hz,mem_univ _⟩) (by rw [bad,sub_self])
  · rintro ⟨y,ny,u,v,w⟩
    rw [sum_eq_single_of_mem y (mem_erase.mpr ⟨ny,mem_univ _⟩),u,v]
    · have h : (∏ z ∈ univ.erase y, (1 - f x z)) = 1 :=
        prod_eq_one fun z hz => by rw [w z (mem_erase.mp hz).1, sub_zero]
      simp [h]
    · intro z _ hz
      rw [w z hz,zero_mul,zero_mul]

lemma encode_rows {V : Type} [Fintype V] [DecidableEq V] (r u : V)
    (t : V → V → ZMod 2) :
    t r u * (∏ x, ∑ y ∈ univ.erase x, t x y * t y x *
      ∏ z ∈ univ.erase y, (1 - t x z)) ≠ 0 ↔
      ∃ M : (completeGraph V).Subgraph, M.IsPerfectMatching ∧ M.Adj r u ∧
        ∀ x y, t x y = if M.Adj x y then 1 else 0 := by
  rw [mul_ne_zero_iff, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, row_test]
  constructor
  · rintro ⟨tr,h⟩
    choose p ne e rev other using h
    have unique (x y : V) (a : t x y ≠ 0) : p x = y := by
      by_contra n
      exact a (other x y (Ne.symm n))
    have inv (x : V) : p (p x) = x := unique _ _ (by rw [rev]; decide)
    let G : (completeGraph V).Subgraph :=
      { verts := Set.univ
        Adj := fun x y => p x = y
        adj_sub := by intro x y h; subst y; exact (ne x).symm
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun x _ h => by rw [← h, inv x]⟩ }
    refine ⟨G, Subgraph.isPerfectMatching_iff.mpr (fun x =>
      ⟨p x, rfl, fun y hy => Eq.symm hy⟩), unique r u tr, ?_⟩
    intro x y
    split
    · rename_i hy
      change p x = y at hy
      exact hy ▸ e x
    · rename_i hy
      exact other x y (Ne.symm hy)
  · rintro ⟨M,pm,ru,h⟩
    have one := Subgraph.isPerfectMatching_iff.mp pm
    refine ⟨by rw [h, if_pos ru]; decide, ?_⟩
    intro x
    obtain ⟨y,xy,un⟩ := one x
    refine ⟨y,(show x ≠ y from M.adj_sub xy).symm, by rw [h,if_pos xy],
      by rw [h,if_pos (M.adj_symm xy)], ?_⟩
    intro z nz
    rw [h, if_neg (fun xz => nz (un z xz))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-perfect-1-factorization-conjecture.R1.H2.R2.lean
-- Credit: @GTXFerrari for the local adaptation of the following lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23e47b0f4b4235d357a582a776af502cbcd2053f/proofs/wp-perfect-1-factorization-conjecture.R1.H1.lean
-- Credit: @LiJiaHua1024. The helper definitions and lemmas are local here.
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 4000 in
lemma count_matchings : OMA.R_wp_perfect_1_factorization_conjecture_R1.H1 := by
  classical
  let IsFPFInvOn {V : Type} (U : Finset V) (f : V → V) : Prop :=
    (∀ x ∈ U, f x ∈ U ∧ f x ≠ x ∧ f (f x) = x) ∧ (∀ x, x ∉ U → f x = x)

  let fpfFinset {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
      Finset (V → V) :=
    open Classical in Finset.univ.filter (IsFPFInvOn U)

  have mem_fpfFinset {V : Type} [Fintype V] [DecidableEq V] {U : Finset V} {f : V → V} :
      f ∈ fpfFinset U ↔ IsFPFInvOn U f := by
    classical
    simp [fpfFinset]

  let swapExtend {V : Type} [DecidableEq V] (a b : V) (g : V → V) (x : V) : V :=
    if x = a then b else if x = b then a else g x

  have swapExtend_mem_fpfFinset {V : Type} [Fintype V] [DecidableEq V]
      {U : Finset V} {a b : V} (ha : a ∈ U) (hb : b ∈ U.erase a)
      {g : V → V} (hg : g ∈ fpfFinset ((U.erase a).erase b)) :
      swapExtend a b g ∈ fpfFinset U := by
    rw [mem_fpfFinset] at hg ⊢
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbU : b ∈ U := (Finset.mem_erase.mp hb).2
    constructor
    · intro x hx
      by_cases hxa : x = a
      · subst hxa
        simp [swapExtend, hbU, hba]
      · by_cases hxb : x = b
        · subst hxb
          simp [swapExtend, ha, hba, hba.symm]
        · have hxrem : x ∈ (U.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          obtain ⟨hmem, hne, hinv⟩ := hg.1 x hxrem
          have hgy_ne_b : g x ≠ b := (Finset.mem_erase.mp hmem).1
          have hgy_ne_a : g x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          have hgy_U : g x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
          simp [swapExtend, hxa, hxb, hgy_ne_a, hgy_ne_b, hgy_U, hne, hinv]
    · intro x hxU
      have hxa : x ≠ a := fun h => hxU (h ▸ ha)
      have hxb : x ≠ b := fun h => hxU (h ▸ hbU)
      have hxrem : x ∉ (U.erase a).erase b := fun h =>
        hxU (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      simp [swapExtend, hxa, hxb, hg.2 x hxrem]

  have swapExtend_injOn {V : Type} [Fintype V] [DecidableEq V]
      (U : Finset V) (a b : V) :
      Set.InjOn (swapExtend a b) (fpfFinset ((U.erase a).erase b) : Set (V → V)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_coe, mem_fpfFinset] at hg₁ hg₂
    funext x
    by_cases hxa : x = a
    · subst hxa
      have hn : x ∉ (U.erase x).erase b := by simp
      rw [hg₁.2 x hn, hg₂.2 x hn]
    · by_cases hxb : x = b
      · subst hxb
        have hn : x ∉ (U.erase a).erase x := by simp
        rw [hg₁.2 x hn, hg₂.2 x hn]
      · have h := congrFun heq x
        simpa [swapExtend, hxa, hxb] using h

  have card_fpfFinset {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
      (fpfFinset U).card = if Even U.card then (U.card - 1).doubleFactorial else 0 := by
    generalize hk : U.card = k
    induction k using Nat.strong_induction_on generalizing U with
    | _ k ih =>
      rcases k with _ | _ | n
      · have hU : U = ∅ := Finset.card_eq_zero.mp hk
        subst hU
        have heq : fpfFinset (∅ : Finset V) = {id} := by
          ext f
          simp [mem_fpfFinset, IsFPFInvOn, funext_iff]
        rw [heq]
        simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
        have heq : fpfFinset ({a} : Finset V) = ∅ := by
          ext f
          simp only [mem_fpfFinset, Finset.notMem_empty, iff_false]
          intro hf
          obtain ⟨hmem, hne, -⟩ := hf.1 a (Finset.mem_singleton_self a)
          exact hne (Finset.mem_singleton.mp hmem)
        rw [heq]
        simp
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        let U' := U.erase a
        have hU'card : U'.card = n + 1 := by
          dsimp [U']
          rw [Finset.card_erase_of_mem ha, hk]
          rfl
        have hpart : fpfFinset U =
            U'.biUnion (fun b => (fpfFinset (U'.erase b)).image (swapExtend a b)) := by
          ext f
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · intro hf
            rw [mem_fpfFinset] at hf
            obtain ⟨hfa_U, hfa_ne, hffa⟩ := hf.1 a ha
            have hb : f a ∈ U' := Finset.mem_erase.mpr ⟨hfa_ne, hfa_U⟩
            let g : V → V := fun x => if x = a ∨ x = f a then x else f x
            refine ⟨f a, hb, g, ?_, ?_⟩
            · rw [mem_fpfFinset]
              constructor
              · intro x hx
                have hx_ne_fa : x ≠ f a := (Finset.mem_erase.mp hx).1
                have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                have hxU : x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
                obtain ⟨hfxU, hfx_ne, hffx⟩ := hf.1 x hxU
                have hfx_ne_a : f x ≠ a := by
                  intro h
                  have := congrArg f h
                  rw [hffx] at this
                  exact hx_ne_fa this
                have hfx_ne_fa : f x ≠ f a := by
                  intro h
                  have := congrArg f h
                  rw [hffx, hffa] at this
                  exact hx_ne_a this
                have hgx : g x = f x := by simp [g, hx_ne_a, hx_ne_fa]
                have hgfx : g (f x) = f (f x) := by simp [g, hfx_ne_a, hfx_ne_fa]
                refine ⟨?_, ?_, ?_⟩
                · rw [hgx]
                  exact Finset.mem_erase.mpr ⟨hfx_ne_fa, Finset.mem_erase.mpr ⟨hfx_ne_a, hfxU⟩⟩
                · rw [hgx]; exact hfx_ne
                · rw [hgx, hgfx, hffx]
              · intro x hx
                by_cases hcond : x = a ∨ x = f a
                · simp [g, hcond]
                · push Not at hcond
                  have hxnotU : x ∉ U := fun hxU =>
                    hx (Finset.mem_erase.mpr ⟨hcond.2, Finset.mem_erase.mpr ⟨hcond.1, hxU⟩⟩)
                  simp [g, hcond.1, hcond.2, hf.2 x hxnotU]
            · funext x
              by_cases hxa : x = a
              · subst hxa; simp [swapExtend]
              · by_cases hxb : x = f a
                · subst hxb; simp [swapExtend, hfa_ne, hffa]
                · simp [swapExtend, g, hxa, hxb]
          · rintro ⟨b, hb, g, hg, rfl⟩
            exact swapExtend_mem_fpfFinset ha hb hg
        have hdisj : (U' : Set V).PairwiseDisjoint
            (fun b => (fpfFinset (U'.erase b)).image (swapExtend a b)) := by
          intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.mp hf₁
          obtain ⟨g₂, -, heq⟩ := Finset.mem_image.mp hf₂
          have := congrFun heq a
          simp only [swapExtend, ↓reduceIte] at this
          exact hne this.symm
        rw [hpart, Finset.card_biUnion hdisj]
        have hterm : ∀ b ∈ U',
            ((fpfFinset (U'.erase b)).image (swapExtend a b)).card =
              if Even n then (n - 1).doubleFactorial else 0 := by
          intro b hb
          rw [Finset.card_image_of_injOn (swapExtend_injOn U a b)]
          have hc : (U'.erase b).card = n := by
            rw [Finset.card_erase_of_mem hb, hU'card]
            rfl
          exact ih n (by omega) (U'.erase b) hc
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hU'card, smul_eq_mul]
        have heven_iff : Even (n + 2) ↔ Even n := by
          rw [Nat.even_add]
          simp
        by_cases hn : Even n
        · rw [if_pos hn, if_pos (heven_iff.mpr hn)]
          change (n + 1) * (n - 1).doubleFactorial = (n + 1).doubleFactorial
          exact (Nat.doubleFactorial_add_one n).symm
        · rw [if_neg hn, if_neg (mt heven_iff.mp hn), mul_zero]

  have card_sig_fpfFinset {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α]
      (rem : Finset V) (sig : V → α) :
      ((fpfFinset rem).filter (fun g => ∀ x ∈ rem, sig (g x) = sig x)).card =
        ∏ s ∈ rem.image sig, (fpfFinset (rem.filter (fun v => sig v = s))).card := by
    rw [← Finset.card_pi]
    refine Finset.card_bij
      (fun g _ s _ => fun x => if sig x = s then g x else x)
      ?_ ?_ ?_
    · intro g hg
      obtain ⟨hg_fpf, hgsig⟩ := Finset.mem_filter.mp hg
      rw [mem_fpfFinset] at hg_fpf
      rw [Finset.mem_pi]
      intro s _
      rw [mem_fpfFinset]
      constructor
      · intro x hx
        obtain ⟨hx_rem, hxs⟩ := Finset.mem_filter.mp hx
        obtain ⟨hgx_rem, hgx_ne, hggx⟩ := hg_fpf.1 x hx_rem
        have hgxs : sig (g x) = s := (hgsig x hx_rem).trans hxs
        refine ⟨?_, ?_, ?_⟩
        · simp [hxs, hgx_rem, hgxs]
        · simp [hxs, hgx_ne]
        · simp [hxs, hgxs, hggx]
      · intro x hx
        by_cases hxs : sig x = s
        · have hx_not_rem : x ∉ rem := fun h => hx (Finset.mem_filter.mpr ⟨h, hxs⟩)
          simp [hxs, hg_fpf.2 x hx_not_rem]
        · simp [hxs]
    · intro g₁ hg₁ g₂ hg₂ heq
      obtain ⟨hg₁_fpf, -⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨hg₂_fpf, -⟩ := Finset.mem_filter.mp hg₂
      rw [mem_fpfFinset] at hg₁_fpf hg₂_fpf
      funext x
      by_cases hx : x ∈ rem
      · have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
        have h := congrFun (congrFun (congrFun heq (sig x)) hs) x
        simpa using h
      · rw [hg₁_fpf.2 x hx, hg₂_fpf.2 x hx]
    · intro h hh
      rw [Finset.mem_pi] at hh
      let g : V → V := fun x =>
        if hx : x ∈ rem then h (sig x) (Finset.mem_image_of_mem sig hx) x else x
      refine ⟨g, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_fpfFinset]
          constructor
          · intro x hx
            have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
            have h_fpf := mem_fpfFinset.mp (hh (sig x) hs)
            have hxf : x ∈ rem.filter (fun v => sig v = sig x) :=
              Finset.mem_filter.mpr ⟨hx, rfl⟩
            obtain ⟨hy_mem, hy_ne, hy_inv⟩ := h_fpf.1 x hxf
            obtain ⟨hy_rem, hy_sig⟩ := Finset.mem_filter.mp hy_mem
            have hgx : g x = h (sig x) hs x := dif_pos hx
            refine ⟨?_, ?_, ?_⟩
            · rw [hgx]; exact hy_rem
            · rw [hgx]; exact hy_ne
            · have hgy : g (h (sig x) hs x) =
                  h (sig (h (sig x) hs x)) (Finset.mem_image_of_mem sig hy_rem) (h (sig x) hs x) :=
                dif_pos hy_rem
              rw [hgx, hgy]
              have hcongr : ∀ (s' : α) (hs' : s' ∈ rem.image sig), s' = sig x →
                  h s' hs' (h (sig x) hs x) = h (sig x) hs (h (sig x) hs x) := by
                rintro _ _ rfl
                rfl
              rw [hcongr _ (Finset.mem_image_of_mem sig hy_rem) hy_sig, hy_inv]
          · intro x hx
            exact dif_neg hx
        · intro x hx
          have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
          have h_fpf := mem_fpfFinset.mp (hh (sig x) hs)
          have hxf : x ∈ rem.filter (fun v => sig v = sig x) :=
            Finset.mem_filter.mpr ⟨hx, rfl⟩
          have hy_mem := (h_fpf.1 x hxf).1
          simpa [g, hx] using (Finset.mem_filter.mp hy_mem).2
      · funext s hs x
        by_cases hxs : sig x = s
        · simp only [hxs, ↓reduceIte]
          by_cases hx : x ∈ rem
          · simp only [g, hx, ↓reduceDIte]
            subst hxs
            rfl
          · have h_fpf := mem_fpfFinset.mp (hh s hs)
            have hx_not : x ∉ rem.filter (fun v => sig v = s) := fun hm =>
              hx (Finset.mem_filter.mp hm).1
            simp [g, hx, h_fpf.2 x hx_not]
        · have h_fpf := mem_fpfFinset.mp (hh s hs)
          have hx_not : x ∉ rem.filter (fun v => sig v = s) := fun hm =>
            hxs (Finset.mem_filter.mp hm).2
          simp [hxs, h_fpf.2 x hx_not]

  let subgraphOfInv {V : Type} (f : V → V) (hf_ne : ∀ v, f v ≠ v)
      (hf_inv : ∀ v, f (f v) = v) : (completeGraph V).Subgraph := {
    verts := Set.univ
    Adj u v := f u = v
    adj_sub := by
      intro u v h
      subst h
      exact (hf_ne u).symm
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun u _ h => by rw [← h, hf_inv u]⟩
  }
  intro m c D
  let V := Fin (m + 1)
  let r : V := Fin.last m
  let c' : V := c.castSucc
  have hrc : r ≠ c' := by
    intro h
    have hv := congrArg Fin.val h
    simp only [r, c', Fin.val_last, Fin.val_castSucc] at hv
    exact (Nat.ne_of_gt c.isLt) hv
  let rem : Finset V := (Finset.univ.erase r).erase c'
  let sig : V → Finset (Finset V) := fun v => D.filter (v ∈ ·)
  let P := {M : (completeGraph V).Subgraph // M.IsPerfectMatching ∧ M.Adj r c'}
  let validP : Finset P :=
    Finset.univ.filter (fun M : P => ∀ S ∈ D, ∀ x ∈ S, ∀ y, M.val.Adj x y → y ∈ S)
  change validP.card =
    if sig r ≠ sig c' then 0 else
      ∏ s ∈ rem.image sig,
        let k := (rem.filter (sig · = s)).card
        if Even k then Nat.doubleFactorial (k - 1) else 0
  by_cases hsig_rc : sig r ≠ sig c'
  · rw [if_pos hsig_rc]
    suffices hEmpty : validP = ∅ by rw [hEmpty, Finset.card_empty]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro M hM
    have hclosed := (Finset.mem_filter.mp hM).2
    apply hsig_rc
    ext S
    simp only [sig, Finset.mem_filter]
    constructor
    · intro ⟨hSD, hrS⟩
      exact ⟨hSD, hclosed S hSD r hrS c' M.2.2⟩
    · intro ⟨hSD, hcS⟩
      exact ⟨hSD, hclosed S hSD c' hcS r (M.1.adj_symm M.2.2)⟩
  · rw [if_neg hsig_rc]
    push Not at hsig_rc
    let S_inv := (fpfFinset rem).filter
      (fun g => ∀ x ∈ rem, sig (g x) = sig x)
    have hbij : validP.card = S_inv.card := by
      refine Finset.card_bij
        (fun M _ => fun x =>
          if x ∈ rem then Classical.choose (Subgraph.isPerfectMatching_iff.mp M.2.1 x).exists else x)
        ?_ ?_ ?_
      · intro M hM
        have hclosed := (Finset.mem_filter.mp hM).2
        have oneM := Subgraph.isPerfectMatching_iff.mp M.2.1
        let mate (v : V) : V := Classical.choose (oneM v).exists
        have hmate_adj (v : V) : M.1.Adj v (mate v) := Classical.choose_spec (oneM v).exists
        have hmate_eq {u v : V} (h : M.1.Adj u v) : mate u = v :=
          (oneM u).unique (hmate_adj u) h
        have hmate_inv (v : V) : mate (mate v) = v :=
          hmate_eq (M.1.adj_symm (hmate_adj v))
        have hmate_ne (v : V) : mate v ≠ v :=
          (M.1.adj_sub (hmate_adj v)).symm
        have hmate_r : mate r = c' := hmate_eq M.2.2
        have hmate_c : mate c' = r := hmate_eq (M.1.adj_symm M.2.2)
        have hmate_rem {x : V} (hx : x ∈ rem) : mate x ∈ rem := by
          have hxc : x ≠ c' := (Finset.mem_erase.mp hx).1
          have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hyc : mate x ≠ c' := by
            intro h
            have := congrArg mate h
            rw [hmate_inv, hmate_c] at this
            exact hxr this
          have hyr : mate x ≠ r := by
            intro h
            have := congrArg mate h
            rw [hmate_inv, hmate_r] at this
            exact hxc this
          exact Finset.mem_erase.mpr ⟨hyc, Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_fpfFinset]
          constructor
          · intro x hx
            have hy : mate x ∈ rem := hmate_rem hx
            change (if x ∈ rem then mate x else x) ∈ rem ∧
              (if x ∈ rem then mate x else x) ≠ x ∧
              (if (if x ∈ rem then mate x else x) ∈ rem then
                mate (if x ∈ rem then mate x else x)
              else (if x ∈ rem then mate x else x)) = x
            simp only [hx, hy, ↓reduceIte]
            exact ⟨trivial, hmate_ne x, hmate_inv x⟩
          · intro x hx
            simp [hx]
        · intro x hx
          simp only [hx, ↓reduceIte]
          ext S
          simp only [sig, Finset.mem_filter]
          constructor
          · intro ⟨hSD, hmS⟩
            exact ⟨hSD, hclosed S hSD (mate x) hmS x (M.1.adj_symm (hmate_adj x))⟩
          · intro ⟨hSD, hxS⟩
            exact ⟨hSD, hclosed S hSD x hxS (mate x) (hmate_adj x)⟩
      · intro M₁ _ M₂ _ heq
        apply Subtype.ext
        have one₁ := Subgraph.isPerfectMatching_iff.mp M₁.2.1
        have one₂ := Subgraph.isPerfectMatching_iff.mp M₂.2.1
        have hverts : ∀ (M : (completeGraph V).Subgraph), M.IsPerfectMatching → M.verts = Set.univ := by
          intro M hpm
          ext v
          simp only [Set.mem_univ, iff_true]
          obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hpm v
          exact M.edge_vert hw
        apply Subgraph.ext ((hverts M₁.1 M₁.2.1).trans (hverts M₂.1 M₂.2.1).symm)
        funext u v
        apply propext
        have hadj_iff : ∀ (M : P) (x y : V),
            M.1.Adj x y ↔
              Classical.choose (Subgraph.isPerfectMatching_iff.mp M.2.1 x).exists = y := by
          intro M x y
          have one := Subgraph.isPerfectMatching_iff.mp M.2.1 x
          constructor
          · intro hxy
            exact one.unique (Classical.choose_spec one.exists) hxy
          · rintro rfl
            exact Classical.choose_spec one.exists
        rw [hadj_iff M₁ u v, hadj_iff M₂ u v]
        suffices hmate_eq :
            Classical.choose (one₁ u).exists = Classical.choose (one₂ u).exists by
          rw [hmate_eq]
        by_cases hurem : u ∈ rem
        · have h := congrFun heq u
          simpa [hurem] using h
        · have hu_cases : u = r ∨ u = c' := by
            by_contra hnot
            push Not at hnot
            exact hurem (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ u⟩⟩)
          rcases hu_cases with rfl | rfl
          · have hr1 : Classical.choose (one₁ r).exists = c' :=
              (one₁ r).unique (Classical.choose_spec (one₁ r).exists) M₁.2.2
            have hr2 : Classical.choose (one₂ r).exists = c' :=
              (one₂ r).unique (Classical.choose_spec (one₂ r).exists) M₂.2.2
            rw [hr1, hr2]
          · have hc1 : Classical.choose (one₁ c').exists = r :=
              (one₁ c').unique (Classical.choose_spec (one₁ c').exists) (M₁.1.adj_symm M₁.2.2)
            have hc2 : Classical.choose (one₂ c').exists = r :=
              (one₂ c').unique (Classical.choose_spec (one₂ c').exists) (M₂.1.adj_symm M₂.2.2)
            rw [hc1, hc2]
      · intro g hg
        obtain ⟨hg_fpf, hgsig⟩ := Finset.mem_filter.mp hg
        rw [mem_fpfFinset] at hg_fpf
        let f : V → V := swapExtend r c' g
        have hf_ne : ∀ v : V, f v ≠ v := by
          intro v
          by_cases hvr : v = r
          · subst hvr; simp [f, swapExtend, hrc.symm]
          · by_cases hvc : v = c'
            · subst hvc; simp [f, swapExtend, hrc, hrc.symm]
            · have hvrem : v ∈ rem :=
                Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩⟩
              simp [f, swapExtend, hvr, hvc, (hg_fpf.1 v hvrem).2.1]
        have hf_inv : ∀ v : V, f (f v) = v := by
          intro v
          by_cases hvr : v = r
          · subst hvr; simp [f, swapExtend, hrc.symm]
          · by_cases hvc : v = c'
            · subst hvc; simp [f, swapExtend, hrc.symm]
            · have hvrem : v ∈ rem :=
                Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩⟩
              obtain ⟨hgv_rem, -, hggv⟩ := hg_fpf.1 v hvrem
              have hgvc : g v ≠ c' := (Finset.mem_erase.mp hgv_rem).1
              have hgvr : g v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hgv_rem).2).1
              simp [f, swapExtend, hvr, hvc, hgvr, hgvc, hggv]
        let Msub := subgraphOfInv f hf_ne hf_inv
        have hM_pm : Msub.IsPerfectMatching := by
          rw [Subgraph.isPerfectMatching_iff]
          intro v
          exact ⟨f v, rfl, fun w (hw : f v = w) => hw.symm⟩
        have hM_rc : Msub.Adj r c' := by
          change f r = c'
          simp [f, swapExtend]
        let M : P := ⟨Msub, hM_pm, hM_rc⟩
        refine ⟨M, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, ?_⟩
          intro S hSD x hxS y hxy
          change f x = y at hxy
          subst hxy
          have hsig_eq : sig (f x) = sig x := by
            by_cases hxr : x = r
            · subst hxr
              simp [f, swapExtend, hsig_rc]
            · by_cases hxc : x = c'
              · subst hxc
                simp [f, swapExtend, hrc.symm, hsig_rc]
              · have hxrem : x ∈ rem :=
                  Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩⟩
                simpa [f, swapExtend, hxr, hxc] using hgsig x hxrem
          have hmem : S ∈ sig x := Finset.mem_filter.mpr ⟨hSD, hxS⟩
          rw [← hsig_eq] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · funext x
          by_cases hxrem : x ∈ rem
          · have hxc : x ≠ c' := (Finset.mem_erase.mp hxrem).1
            have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hxrem).2).1
            have one := Subgraph.isPerfectMatching_iff.mp hM_pm x
            have hchoose : Classical.choose one.exists = f x :=
              one.unique (Classical.choose_spec one.exists) (show Msub.Adj x (f x) from rfl)
            simp [hxrem, f, swapExtend, hxr, hxc]
          · simp [hxrem, hg_fpf.2 x hxrem]
    rw [hbij]
    trans (∏ s ∈ rem.image sig,
      (fpfFinset (rem.filter (fun v => sig v = s))).card)
    · convert card_sig_fpfFinset rem sig
    · refine Finset.prod_congr rfl fun s _ => ?_
      exact card_fpfFinset (rem.filter (fun v => sig v = s))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23e47b0f4b4235d357a582a776af502cbcd2053f/reductions/wp-perfect-1-factorization-conjecture.R1.lean
-- Credit: @Pixelstorm44. Apply the parent inclusion-exclusion argument
-- Adapted from the inclusion-exclusion segment of @GTXFerrari's prime_value.
open OMA.R_wp_perfect_1_factorization_conjecture_R1 in
set_option maxHeartbeats 1300000 in
theorem determinant_expansion (n : ℕ) :
    let m := 2*n+1
    let V := Fin (m+1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ s ∈ rem.image sig, let k := (rem.filter (sig · = s)).card
                             if Even k then Nat.doubleFactorial (k - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
      M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
    let F := (c : Fin m) → P c
    let A := fun (G : (completeGraph V).Subgraph) => Matrix.of fun x y =>
      if x = Fin.last m then (0 : ZMod 2) else if G.Adj x y then 1 else 0
    let D := fun f : F => ∏ i, ∏ j ∈ univ.filter (i < ·), (1 - A (f i).val * A (f j).val).det
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * ∏ c, (weight c (cuts T c) : ℤ)) =
      ∑ f : F, ((D f).val : ℤ) := by
  intro m V weight E cuts P F A D
  let closed := fun (M : (completeGraph V).Subgraph) (S : Finset V) =>
    ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S
  let bad := fun (e : Fin m × Fin m × Finset V) =>
    Finset.univ.filter fun f : F => closed (f e.1).val e.2.2 ∧ closed (f e.2.1).val e.2.2
  let options := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
    Finset.univ.filter fun p : P c => ∀ S ∈ cuts T c, closed p.val S
  have factor (T : Finset (Fin m × Fin m × Finset V)) :
      T.inf bad = Fintype.piFinset (options T) := by
    ext f
    rw [Fintype.mem_piFinset (t := options T) (f := f)]
    simp only [mem_fold, bad, options, Finset.mem_filter, Finset.mem_univ, true_and,
      cuts, Finset.mem_image]
    constructor
    · intro h c S ⟨e, ⟨he, hc⟩, hS⟩
      subst S
      rcases hc with hc | hc
      · subst c
        exact (h e he).1
      · subst c
        exact (h e he).2
    · intro h e he
      exact ⟨h e.1 _ ⟨e, ⟨he, Or.inl rfl⟩, rfl⟩, h e.2.1 _ ⟨e, ⟨he, Or.inr rfl⟩, rfl⟩⟩
  have optCard (T) (c) : (options T c).card = weight c (cuts T c) := count_matchings m c (cuts T c)
  have total := Finset.inclusion_exclusion_card_inf_compl E bad
  have term (T) : ((T.inf bad).card : ℤ) = ∏ c, (weight c (cuts T c) : ℤ) := by
    rw [factor T, Fintype.card_piFinset (options T), Nat.cast_prod]
    simp only [optCard]
  simp only [term] at total
  rw [← total]
  have same : E.inf (fun e => (bad e)ᶜ) = univ.filter (fun f : F => D f ≠ 0) := by
    ext f
    rw [mem_fold, mem_filter]
    simp only [mem_univ, true_and, true_implies, D, prod_ne_zero_iff, mem_filter]
    constructor
    · intro good i j ij hzero
      obtain ⟨S,ne,nr,hi,hj⟩ := (matrix_test (Fin.last m) (f i).val (f j).val
        (f i).property.1 (f j).property.1).mp hzero
      have he : (i,j,S) ∈ E := mem_filter.mpr ⟨mem_univ _,ij,ne,nr⟩
      exact mem_compl.mp (good _ he) (mem_filter.mpr ⟨mem_univ _,hi,hj⟩)
    · intro good
      rintro ⟨i,j,S⟩ he
      obtain ⟨-,ij,ne,nr⟩ := mem_filter.mp he
      apply mem_compl.mpr
      intro h
      exact good i j ij ((matrix_test (Fin.last m) (f i).val (f j).val
        (f i).property.1 (f j).property.1).mpr ⟨S,ne,nr,(mem_filter.mp h).2⟩)
  rw [same, ← Finset.sum_boole]
  apply sum_congr rfl
  intro f _
  rcases bit (D f) with h | h <;> simp [h]
  decide

set_option maxHeartbeats 1300000 in
theorem encoding (sep : H1) (n : ℕ) :
  let m := 2*n+1
  let V := Fin (m+1)
  let I := Fin m × V × V
  let R := MvPolynomial I (ZMod 2)
  let t := fun (c : Fin m) (x y : V) => (X (c,x,y) : R)
  let A := fun c => Matrix.of fun x y => if x = Fin.last m then 0 else t c x y
  let L := ∏ c, t c (Fin.last m) c.castSucc *
    ∏ x, ∑ y ∈ univ.erase x, t c x y * t c y x *
      ∏ z ∈ univ.erase y, (1 - t c x z)
  let D := ∏ i, ∏ j ∈ univ.filter (i < ·), (1 - A i * A j).det
  let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
    M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
  let F := (c : Fin m) → P c
  let W := fun (G : (completeGraph V).Subgraph) => Matrix.of fun x y =>
    if x = Fin.last m then (0 : ZMod 2) else if G.Adj x y then 1 else 0
  let d := fun f : F => ∏ i, ∏ j ∈ univ.filter (i < ·), (1 - W (f i).val * W (f j).val).det
  L * D ∉ Ideal.span (Set.range fun i : I => (X i : R)^2 - X i) ↔
    0 < ∑ f : F, ((d f).val : ℤ) := by
  intro m V I R t A L D P F W d
  rw [sep I]
  have local_ok (g : I → ZMod 2) :
      eval g L ≠ 0 ↔ ∀ c : Fin m, ∃ G : (completeGraph V).Subgraph,
        G.IsPerfectMatching ∧ G.Adj (Fin.last m) c.castSucc ∧
          ∀ x y, g (c,x,y) = if G.Adj x y then 1 else 0 := by
    simp only [L,t,map_prod,map_mul,map_sum,map_sub,map_one,eval_X]
    rw [prod_ne_zero_iff]
    simp only [mem_univ,true_implies]
    exact forall_congr' fun c => encode_rows (Fin.last m) c.castSucc (fun x y => g (c,x,y))
  have dets (g : I → ZMod 2) (f : F)
      (h : ∀ c x y, g (c,x,y) = if (f c).val.Adj x y then 1 else 0) :
      eval g D = d f := by
    have eq (c : Fin m) : (eval g).mapMatrix (A c) = W (f c).val := by
      ext x y
      by_cases hx : x = Fin.last m <;> simp [A,W,t,hx,h]
    simp only [D,d,map_prod,RingHom.map_det,map_sub,map_mul,map_one,eq]
  constructor
  · rintro ⟨g,hg⟩
    rw [map_mul,mul_ne_zero_iff] at hg
    choose G pm root adj using (local_ok g).mp hg.1
    let f : F := fun c => ⟨G c,pm c,root c⟩
    have ne : d f ≠ 0 := (dets g f adj) ▸ hg.2
    apply sum_pos' (fun _ _ => Int.natCast_nonneg _)
    exact ⟨f,mem_univ _,by exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp ne)⟩
  · intro pos
    obtain ⟨f,_,nz⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    let g : I → ZMod 2 := fun i => if (f i.1).val.Adj i.2.1 i.2.2 then 1 else 0
    have ne : d f ≠ 0 := by
      intro no
      exact nz (by rw [no]; rfl)
    refine ⟨g, ?_⟩
    rw [map_mul,mul_ne_zero_iff,local_ok,dets g f (fun _ _ _ => rfl)]
    exact ⟨fun c => ⟨(f c).val,(f c).property.1,(f c).property.2,fun _ _ => rfl⟩,ne⟩

theorem main : H1 → H2 → OMA.R_wp_perfect_1_factorization_conjecture_R1.H2 := by
  intro sep h n m V weight E cuts
  have eq := determinant_expansion n
  dsimp only at eq
  exact eq.symm ▸ (encoding sep n).mp (h n)

theorem equivalence : OMA.R_wp_perfect_1_factorization_conjecture_R1.H2 ↔ H2 := by
  refine ⟨?_,main boolean_cube⟩
  intro h n
  apply (encoding boolean_cube n).mpr
  have pos := h n
  have eq := determinant_expansion n
  dsimp only at pos eq
  exact eq ▸ pos


end OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R3
