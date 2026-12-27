import FormalConjectures.ErdosProblems.«103»

/-
# Independent sites and anchored orbit multiplicity

The geometric question H1 involves no comparison of configurations
up to isometry. It asks for n finite lists of possible points, one
per site. All choices at different sites must be compatible at a
common optimal scale. Three fixed sites resolve points by distances.
A single site with arbitrarily many choices would suffice, as would
enough independent binary choices. Existence remains open.

H2 is a finite orbit bound. Isometries from anchored sets to A are
determined by the three ordered images in A, since the distances to
the anchors determine every point. This does not require A itself
to have a distinguished ordering. The cubic loss permits a greedy
extraction without a choice of canonical orientation.

Credit: @TheBeems
-/

namespace OMA.R_Erdos103_erdos_103_R4
open Filter Erdos103 EuclideanGeometry
open scoped Classical Topology

private theorem greedy {α : Type*} [DecidableEq α]
    (R : α → α → Prop)
    (b m : ℕ) (hb : 0 < b) (S : Finset α)
    (hdeg : ∀ x ∈ S, (S.filter (fun y => y = x ∨ R y x ∨ R x y)).card ≤ b)
    (hsize : m*b ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ m ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ R x y := by
  induction m generalizing S with
  | zero => exact ⟨∅,by simp,Nat.zero_le _,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let N := S.filter (fun y => y = x ∨ R y x ∨ R x y)
    let U := S \ N
    have hN : N.card ≤ b := hdeg x hx
    have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hx,Or.inl rfl⟩
    have sub : U ⊆ S := fun _ hy => (Finset.mem_sdiff.mp hy).1
    have deg : ∀ y ∈ U, (U.filter (fun z => z = y ∨ R z y ∨ R y z)).card ≤ b := by
      intro y hy
      refine (Finset.card_le_card ?_).trans (hdeg y (sub hy))
      intro z hz
      obtain ⟨hz',hr⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨sub hz',hr⟩
    have cover : S ⊆ U ∪ N := by
      intro y hy
      by_cases h : y ∈ N
      · exact Finset.mem_union.mpr (Or.inr h)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hy,h⟩))
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le U N)
    obtain ⟨T,hT,sz,free⟩ := ih U deg (by omega)
    have out (y : α) (hy : y ∈ T) : y ∉ N := (Finset.mem_sdiff.mp (hT hy)).2
    have hxT : x ∉ T := fun h => out x h hxN
    refine ⟨insert x T,?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact sub (hT hy)
    · rw [Finset.card_insert_of_notMem hxT]
      exact Nat.succ_le_succ sz
    · intro u hu v hv huv hR
      rcases Finset.mem_insert.mp hu with rfl | huT
      · rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact huv rfl
        · exact out v hvT (Finset.mem_filter.mpr ⟨sub (hT hvT),Or.inr (Or.inr hR)⟩)
      · rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact out u huT (Finset.mem_filter.mpr ⟨sub (hT huT),Or.inr (Or.inl hR)⟩)
        · exact free u huT v hvT huv hR

/-- Large products of independent choices at an optimal diameter. -/
def H1 : Prop := ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
  ∃ (D : ℝ) (V : Fin n → Finset ℝ²) (a b c : ℝ²),
    0 ≤ D ∧ (∀ B ∈ separatedSets n, D ≤ Metric.diam (B : Set ℝ²)) ∧
    (∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, 1 ≤ edist x y ∧ dist x y ≤ D) ∧
    (∀ x y : ℝ², dist a x = dist a y → dist b x = dist b y → dist c x = dist c y → x = y) ∧
    (∃ i, V i = {a}) ∧ (∃ i, V i = {b}) ∧ (∃ i, V i = {c}) ∧
    m*n^3 ≤ Fintype.card ((i : Fin n) → ↥(V i))

/-- At most a cubic number of anchored copies in one orbit. -/
def H2 : Prop := ∀ a b c : ℝ²,
  (∀ x y : ℝ², dist a x = dist a y → dist b x = dist b y → dist c x = dist c y → x = y) →
  ∀ (A : Finset ℝ²) (S : Finset (Finset ℝ²)),
    (∀ B ∈ S, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧
      (B = A ∨ Congruent B A ∨ Congruent A B)) → S.card ≤ A.card^3

theorem main : H1 → H2 → type_of% @Erdos103.erdos_103 := by
  intro sites bound
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro m
  filter_upwards [sites (m+1), eventually_ge_atTop 1] with n hn hn1
  obtain ⟨D,V,a,b,c,hD,lower,cross,res,ha,hb,hc,size⟩ := hn
  let C := (i : Fin n) → ↥(V i)
  let P (u : C) (i : Fin n) : ℝ² := (u i).val
  let A (u : C) := Finset.univ.image (P u)
  have same (u v : C) (i j : Fin n) (h : P u i = P v j) : i = j := by
    by_contra ne
    have e : 1 ≤ edist (P u i) (P v j) := (cross i j ne _ (u i).property _ (v j).property).1
    simp [h] at e
  have inj : Function.Injective A := by
    intro u v h
    funext i
    have hi : P u i ∈ A v := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    have eq := same v u j i hj
    subst j
    exact Subtype.ext hj.symm
  have optimal (u : C) : IsMinimiser n (A u) := by
    have hi : Function.Injective (P u) := fun i j => same u u i j
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold A
      rw [Finset.card_image_of_injective _ hi]
      simp
    · intro x hx y hy hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact (cross i j (fun he => hne (congrArg (P u) he)) _ (u i).property _ (u j).property).1
    · intro B hB
      change Metric.diam (A u : Set ℝ²) ≤ Metric.diam (B : Set ℝ²)
      refine le_trans (Metric.diam_le_of_forall_dist_le hD ?_) (lower B hB)
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      by_cases e : i = j
      · subst j; rw [dist_self]; exact hD
      · exact (cross i j e _ (u i).property _ (u j).property).2
  let S := Finset.univ.image A
  have opt (B : Finset ℝ²) (hB : B ∈ S) : IsMinimiser n B := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hB
    exact optimal u
  have fixed (x : ℝ²) (hx : ∃ i, V i = {x}) (B : Finset ℝ²) (hB : B ∈ S) : x ∈ B := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hB
    have mem : P u i ∈ V i := (u i).property
    rw [hi,Finset.mem_singleton] at mem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,mem⟩
  have large : (m+1)*n^3 ≤ S.card := by
    unfold S
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    exact size
  have deg : ∀ B ∈ S,
      (S.filter (fun E => E = B ∨ Congruent E B ∨ Congruent B E)).card ≤ n^3 := by
    intro B hB
    have cb : B.card = n := (opt B hB).1.1
    refine le_trans (bound a b c res B _ ?_) (by rw [cb])
    intro E hE
    obtain ⟨he,rel⟩ := Finset.mem_filter.mp hE
    exact ⟨fixed a ha E he,fixed b hb E he,fixed c hc E he,rel⟩
  have np : 0 < n := hn1
  obtain ⟨T,sub,sz,free⟩ := greedy Congruent (n^3) (m+1) (by positivity) S deg large
  have good : (∀ B ∈ T, IsMinimiser n B) ∧
      ∀ B ∈ T, ∀ E ∈ T, B ≠ E → ¬ Congruent B E :=
    ⟨fun B hB => opt B (sub hB),free⟩
  have hi : (T.card : ℕ∞) ≤ h n := by
    unfold h
    exact le_iSup_of_le T (le_iSup_of_le good le_rfl)
  exact lt_of_lt_of_le (by exact_mod_cast (show m < T.card by omega)) hi

end OMA.R_Erdos103_erdos_103_R4
