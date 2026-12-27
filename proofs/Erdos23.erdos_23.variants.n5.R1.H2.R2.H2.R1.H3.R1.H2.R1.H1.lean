import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

-- Credit: @AvPrince26

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

namespace Outer26

lemma local_best (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y) :
    ∃ S : Finset (Fin 25), X ⊆ S ∧ Y ⊆ Sᶜ ∧ ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2 := by
  let cut := fun U : Finset (Fin 25) => ∑ x ∈ U, (G.neighborFinset x ∩ Uᶜ).card
  have inv (U : Finset (Fin 25)) : cut Uᶜ = cut U := by
    dsimp only [cut]
    rw [compl_compl, sum_flip G Uᶜ U]
  have stable (U : Finset (Fin 25)) (z : Fin 25) (hz : z ∈ U)
      (opt : cut (U.erase z) ≤ cut U) :
      (G.neighborFinset z ∩ U).card ≤ G.degree z / 2 := by
    have co : (U.erase z)ᶜ = insert z Uᶜ := by
      ext w
      by_cases hw : w = z <;> simp [hw]
    have out : z ∉ Uᶜ := fun h => mem_compl.mp h hz
    have same : G.neighborFinset z ∩ U.erase z = G.neighborFinset z ∩ U := by
      ext w
      by_cases hw : w = z
      · subst w
        simp [G.notMem_neighborFinset_self z]
      · simp [hw]
    dsimp only [cut] at opt
    rw [sum_flip G (U.erase z) (U.erase z)ᶜ, co, sum_insert out, same,
      sum_flip G Uᶜ (U.erase z)] at opt
    have old := sum_erase_add U (fun x => (G.neighborFinset x ∩ Uᶜ).card) hz
    have split := card_sdiff_add_card_inter (G.neighborFinset z) U
    have eq : G.neighborFinset z \ U = G.neighborFinset z ∩ Uᶜ := by
      ext w
      simp
    rw [eq, card_neighborFinset_eq_degree] at split
    omega
  let A := univ.filter fun U : Finset (Fin 25) => X ⊆ U ∧ Y ⊆ Uᶜ
  have hx : X ∈ A := mem_filter.mpr ⟨mem_univ _, fun _ h => h,
    fun _ hy => mem_compl.mpr fun h => disjoint_left.mp dis h hy⟩
  obtain ⟨S, hS, best⟩ := exists_max_image A cut ⟨X, hx⟩
  obtain ⟨xs, ys⟩ := (mem_filter.mp hS).2
  refine ⟨S, xs, ys, ?_⟩
  intro z hz
  have nx : z ∉ X := fun h => mem_compl.mp hz (mem_union_left _ h)
  have ny : z ∉ Y := fun h => mem_compl.mp hz (mem_union_right _ h)
  by_cases h : z ∈ S
  · rw [if_pos h]
    apply stable S z h
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_erase.mpr ⟨fun e => nx (e ▸ hw), xs hw⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (ys hw) (mem_erase.mp hw').2
  · rw [if_neg h]
    apply stable Sᶜ z (mem_compl.mpr h)
    rw [← inv (Sᶜ.erase z), inv S]
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (mem_erase.mp hw').2 (xs hw)
    · rw [compl_compl]
      exact fun w hw => mem_erase.mpr ⟨fun e => ny (e ▸ hw), ys hw⟩

lemma local_count (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y S : Finset (Fin 25))
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (xs : X ⊆ S) (ys : Y ⊆ Sᶜ)
    (localbound : ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2) :
    G.edgeFinset.card ≤ (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) +
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
  have side (T U : Finset (Fin 25)) (sub : U ⊆ T)
      (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
      (pay : ∀ z ∈ T \ U, (G.neighborFinset z ∩ T).card ≤ G.degree z / 2) :
      (∑ z ∈ T, G.degree z) ≤ (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) +
        2 * ∑ z ∈ T \ U, G.degree z / 2 := by
    have split : (∑ z ∈ T, G.degree z) =
        (∑ z ∈ T, (G.neighborFinset z ∩ T).card) +
        (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Finset.sdiff_eq_inter_compl (G.neighborFinset z) T, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have outside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := sum_le_sum pay
    have inside : (∑ x ∈ U, (G.neighborFinset x ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := by
      have eq : (∑ x ∈ U, (G.neighborFinset x ∩ T).card) =
          ∑ x ∈ U, (G.neighborFinset x ∩ (T \ U)).card := by
        refine sum_congr rfl fun x hx => congrArg Finset.card ?_
        ext y
        simp only [mem_inter, mem_sdiff, mem_neighborFinset]
        exact ⟨fun h => ⟨h.1, h.2, fun hy => ind x hx y hy h.1⟩,
          fun h => ⟨h.1, h.2.1⟩⟩
      rw [eq, sum_flip G U (T \ U)]
      refine le_trans ?_ outside
      refine sum_le_sum fun z _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, sub (mem_inter.mp h).2⟩
    rw [← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ T).card)] at split
    omega
  have cover : (S \ X) ∪ (Sᶜ \ Y) ⊆ (X ∪ Y)ᶜ := by
    intro z hz
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp hz with h₁ | h₂
    · obtain ⟨hzS, hzX⟩ := mem_sdiff.mp h₁
      exact (mem_union.mp h).elim hzX (fun hy => mem_compl.mp (ys hy) hzS)
    · obtain ⟨hzS, hzY⟩ := mem_sdiff.mp h₂
      exact (mem_union.mp h).elim (fun hx => mem_compl.mp hzS (xs hx)) hzY
  have left := side S X xs xi (by
    intro z hz
    have h := localbound z (cover (mem_union.mpr (Or.inl hz)))
    rwa [if_pos (mem_sdiff.mp hz).1] at h)
  have right := side Sᶜ Y ys yi (by
    intro z hz
    have h := localbound z (cover (mem_union.mpr (Or.inr hz)))
    rwa [if_neg (mem_compl.mp (mem_sdiff.mp hz).1)] at h)
  rw [compl_compl, sum_flip G Sᶜ S] at right
  have dis : Disjoint (S \ X) (Sᶜ \ Y) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp h).1
  have bound : (∑ z ∈ S \ X, G.degree z / 2) + (∑ z ∈ Sᶜ \ Y, G.degree z / 2) ≤
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset cover
  have whole := sum_add_sum_compl S (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges] at whole
  omega

lemma parity (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (tot : (∑ x ∈ R, (G.neighborFinset x ∩ R).card) = 52) :
    (∑ x ∈ R, (G.neighborFinset x ∩ R).card * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) +
      26 * 26 ≤ 26 * (∑ x, G.degree x / 2) := by
  let F := fun x : Fin 25 => ∑ y ∈ G.neighborFinset x, G.degree y / 2
  let D := ∑ x, G.degree x / 2
  have edge (x y : Fin 25) (hy : y ∈ G.neighborFinset x) : 26 + F x + F y ≤ D := by
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
      disjoint_left.mpr fun z hxz hyz =>
        independent_neighbors G tf x y hy z hxz ((G.mem_neighborFinset y z).mp hyz)
    obtain ⟨S, xs, ys, opt⟩ := local_best G (G.neighborFinset x) (G.neighborFinset y) dis
    have h := (bad S).trans (local_count G (G.neighborFinset x) (G.neighborFinset y) S
      (independent_neighbors G tf x) (independent_neighbors G tf y) xs ys opt)
    have parts := sum_add_sum_compl (G.neighborFinset x ∪ G.neighborFinset y)
      (fun z => G.degree z / 2)
    rw [sum_union dis] at parts
    dsimp only [F, D]
    omega
  have agg : (∑ x ∈ R, ((G.neighborFinset x ∩ R).card * 26 +
      (G.neighborFinset x ∩ R).card * F x + ∑ y ∈ G.neighborFinset x ∩ R, F y)) ≤
      ∑ x ∈ R, (G.neighborFinset x ∩ R).card * D := by
    refine sum_le_sum fun x _ => ?_
    have row : (∑ y ∈ G.neighborFinset x ∩ R, (26 + F x + F y)) ≤
        ∑ _y ∈ G.neighborFinset x ∩ R, D :=
      sum_le_sum fun y hy => edge x y (mem_inter.mp hy).1
    rw [sum_add_distrib, sum_add_distrib] at row
    simpa only [sum_const, smul_eq_mul] using row
  rw [sum_add_distrib, sum_add_distrib, weighted_flip G R R F] at agg
  simp only [← sum_mul, tot] at agg
  change (∑ x ∈ R, (G.neighborFinset x ∩ R).card * F x) + 26 * 26 ≤ 26 * D
  omega

lemma remove_isolated (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25))
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    ∃ R K : Finset (Fin 25), Disjoint R K ∧ R ∪ K = Bᶜ ∧
      (∀ x ∈ R, 0 < (G.neighborFinset x ∩ R).card) ∧
      (∀ x ∈ K, G.neighborFinset x = B) ∧
      (∀ b ∈ B, (G.neighborFinset b ∩ R).card + K.card = G.degree b) ∧
      (∀ x ∈ R, G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R) := by
  let K := (Bᶜ).filter fun x => G.neighborFinset x ⊆ B
  let R := Bᶜ \ K
  have ks : K ⊆ Bᶜ := filter_subset _ _
  have full (x) (hx : x ∈ K) : G.neighborFinset x = B := by
    obtain ⟨hxB, sub⟩ := mem_filter.mp hx
    refine Subset.antisymm sub ?_
    intro b hb
    rw [mem_neighborFinset]
    by_contra hn
    have hne : x ≠ b := fun h => mem_compl.mp hxB (h.symm ▸ hb)
    obtain ⟨z, hxz, hbz⟩ := sat x b hne hn
    exact bi b hb z (sub ((G.mem_neighborFinset x z).mpr hxz)) hbz
  have same (x) (hx : x ∈ R) :
      G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨hxy, hyB⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨hxy, mem_sdiff.mpr ⟨hyB, fun hyK => ?_⟩⟩
      have h : x ∈ G.neighborFinset y :=
        (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm
      rw [full y hyK] at h
      exact mem_compl.mp (mem_sdiff.mp hx).1 h
    · intro y hy
      obtain ⟨hxy, hyR⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨hxy, (mem_sdiff.mp hyR).1⟩
  have dis : Disjoint R K :=
    disjoint_left.mpr fun _ hr hk => (mem_sdiff.mp hr).2 hk
  refine ⟨R, K, dis, sdiff_union_of_subset ks, ?_, full, ?_, same⟩
  · intro x hx
    rw [← same x hx]
    by_contra hn
    apply (mem_sdiff.mp hx).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp hx).1, ?_⟩
    intro y hy
    by_contra hyB
    exact hn (card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, mem_compl.mpr hyB⟩⟩)
  · intro b hb
    have kn : K ⊆ G.neighborFinset b := by
      intro x hx
      have h : b ∈ G.neighborFinset x := by rwa [full x hx]
      exact (G.mem_neighborFinset b x).mpr ((G.mem_neighborFinset x b).mp h).symm
    have eq : G.neighborFinset b ∩ R = G.neighborFinset b \ K := by
      ext y
      simp only [R, mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
        ⟨h.1, all_outside G B bi b hb h.1, h.2⟩⟩
    rw [eq, card_sdiff_add_card_eq_card kn, card_neighborFinset_eq_degree]

lemma swap_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (F : Fin 25 → Fin 25 → ℕ) :
    (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ B, F x y) =
      ∑ y ∈ B, ∑ x ∈ G.neighborFinset y ∩ R, F x y := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [adj_comm]

lemma outer_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (U : Fin 25 → ℕ) (L : Fin 25 → Fin 25 → ℕ) (A : ℕ)
    (bound : ∀ x ∈ R, ∀ y ∈ G.neighborFinset x ∩ R,
      U x + U y ≤ L x y + L y x + 2 * A) :
    (∑ x ∈ R, (G.neighborFinset x ∩ R).card * U x) ≤
      (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, (G.neighborFinset x ∩ R).card) * A := by
  have agg : (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, (U x + U y)) ≤
      ∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, (L x y + L y x + 2 * A) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => bound x hx y hy
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at agg
  rw [weighted_flip G R R U, ← swap_edges G R R L, ← sum_mul, two_mul A, mul_add] at agg
  omega

lemma cross_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (V C E g : Fin 25 → ℕ)
    (L : Fin 25 → Fin 25 → ℕ) (D : ℕ)
    (bound : ∀ x ∈ R, ∀ b ∈ G.neighborFinset x ∩ B,
      V x + C b ≤ L x b + E b * g x + D)
    (flip : ∀ b ∈ B, (∑ x ∈ G.neighborFinset b ∩ R, g x) ≤ G.degree b) :
    (∑ x ∈ R, (G.neighborFinset x ∩ B).card * V x) +
      (∑ b ∈ B, (G.neighborFinset b ∩ R).card * C b) ≤
    (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, L x b) +
      (∑ b ∈ B, E b * G.degree b) + (∑ x ∈ R, (G.neighborFinset x ∩ B).card) * D := by
  have total : (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, (V x + C b)) ≤
      ∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, (L x b + E b * g x + D) :=
    sum_le_sum fun x hx => sum_le_sum (bound x hx)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at total
  rw [weighted_flip G R B C, swap_edges G R B (fun x b => E b * g x)] at total
  have charge : (∑ b ∈ B, ∑ x ∈ G.neighborFinset b ∩ R, E b * g x) ≤
      ∑ b ∈ B, E b * G.degree b := by
    refine sum_le_sum fun b hb => ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left (E b) (flip b hb)
  rw [sum_mul]
  exact total.trans (Nat.add_le_add (Nat.add_le_add (le_refl _) charge) (le_refl _))

-- Delete b before making profitable moves inside its neighborhood.
lemma one_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (eq : (∑ b ∈ B, G.degree b) + 26 = G.edgeFinset.card)
    (b : Fin 25) (hb : b ∈ B) :
    (∑ x ∈ G.neighborFinset b, (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) ≤
      G.degree b := by
  let A := B.erase b
  let I := G.neighborFinset b
  have ab : A ⊆ B := erase_subset b B
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy => bi x (ab hx) y (ab hy)
  have ii : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := independent_neighbors G tf b
  have ib : I ⊆ Bᶜ := all_outside G B bi b hb
  have sub : I ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h => mem_compl.mp (ib hx) (ab h)
  have bound := moves G A ai bad I sub ii
  have refund : (∑ x ∈ G.neighborFinset b,
      (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) =
      ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Aᶜ).card - G.degree x) := by
    refine sum_congr rfl fun x hx => ?_
    have hxb : b ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp hx).symm
    have ins : G.neighborFinset x ∩ Aᶜ = insert b (G.neighborFinset x ∩ Bᶜ) := by
      ext y
      by_cases h : y = b
      · subst y
        exact iff_of_true (mem_inter.mpr ⟨hxb, mem_compl.mpr (notMem_erase b B)⟩)
          (mem_insert_self _ _)
      · simp [A, h]
    have out : b ∉ G.neighborFinset x ∩ Bᶜ :=
      fun h => mem_compl.mp (mem_inter.mp h).2 hb
    rw [ins, card_insert_of_notMem out]
    omega
  have paid : (∑ x ∈ A, G.degree x) + G.degree b = ∑ x ∈ B, G.degree x :=
    sum_erase_add B (fun x => G.degree x) hb
  rw [refund]
  omega

/- The rows are indexed by (s,t), the numbers of neighbors in B and R.
   U is charged to an end of an edge in R, V and C to the ends of a
   crossing edge. W prices the independent neighborhood bound, E the
   single-vertex move. The offsets 1000, 100, 300 keep all entries natural. -/
structure Prices where
  U : ℕ → ℕ → ℕ
  V : ℕ → ℕ → ℕ
  C : ℕ → ℕ
  W : ℕ → ℕ
  E : ℕ → ℕ
  d : ℕ
  e : ℕ

def charge (P : Prices) (s t j : ℕ) : ℕ :=
  P.W (s+t) * j + 3 * (t * (j / 2))

abbrev PairTest (P : Prices) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    ∀ J : Fin 7, ∀ I : Fin 12,
      let j := J.val
      let i := I.val
      0 < j → j ≤ i → i+j ≤ 12 → s+i ≤ 12 →
      P.U s t + P.U i j ≤ charge P s t (i+j) + charge P i j (s+t) + 2 * 1000

abbrev CrossTest (P : Prices) (k : ℕ) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    ∀ J : Fin 9, let j := J.val
    k < j →
    P.V s t + P.C j ≤ charge P s t j + P.E j * (2*t+2-(s+t)) + 400

abbrev InsideTest (P : Prices) (k : ℕ) :=
  ∀ J : Fin 9, let j := J.val
    k ≤ j → P.d * j + P.E j * j + 78 * (j / 2) ≤ (j-k) * P.C j + P.e

abbrev RowTest (P : Prices) (p a c : ℕ) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    a * t + 100 * s + P.W (s+t) * p + 78 * ((s+t) / 2) ≤ t * P.U s t + s * P.V s t + c

abbrev GapTest (P : Prices) (p k a c : ℕ) :=
  52 * 1000 + (p-12*k) * 400 + (13-k) * c + 12 * P.e + 78 * (k*6) <
    a * 52 + 100 * (p-12*k) + P.d * p + 3 * (26 * 26)

/- Sum the row and column inequalities. The edge inequalities charge
   their variable terms to three available bounds. These are precisely
   the neighborhood weights, the moves after deleting one vertex of B,
   and the parity bound on constrained cuts. -/
set_option maxHeartbeats 1600000 in
lemma price_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (p k : ℕ) (s t : Fin 25 → ℕ)
    (se : ∀ x, (G.neighborFinset x ∩ B).card = s x)
    (te : ∀ x, (G.neighborFinset x ∩ R).card = t x)
    (sz : R.card = 13 - k) (nb : B.card = 12)
    (bp : (∑ b ∈ B, G.degree b) = p)
    (tt : (∑ x ∈ R, t x) = 52) (ss : (∑ x ∈ R, s x) = p - 12*k)
    (shape : ∀ x ∈ R, 0 < t x ∧ t x ≤ s x ∧ s x + t x ≤ 12 ∧ G.degree x = s x + t x)
    (supports : ∀ x ∈ R, ∀ y ∈ G.neighborFinset x ∩ R, s x + s y ≤ 12)
    (cols : ∀ b ∈ B, (G.neighborFinset b ∩ R).card + k = G.degree b ∧ G.degree b ≤ 8)
    (nbhd : ∀ x ∈ R, G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R)
    (wt : ∀ x ∈ R, (∑ y ∈ G.neighborFinset x, G.degree y) ≤ p)
    (flip : ∀ b ∈ B, (∑ x ∈ G.neighborFinset b ∩ R, (2*t x+2-G.degree x)) ≤ G.degree b)
    (par : (∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) + 26 * 26 ≤
      26 * ((∑ x ∈ R, G.degree x / 2) + (∑ b ∈ B, G.degree b / 2) + k*6))
    (P : Prices) (a c : ℕ)
    (rr : PairTest P) (rb : CrossTest P k) (bb : InsideTest P k)
    (test : RowTest P p a c ∧ GapTest P p k a c) : False := by
  let L := fun x y => charge P (s x) (t x) (G.degree y)
  let U := fun x => P.U (s x) (t x)
  let V := fun x => P.V (s x) (t x)
  let C := fun b => P.C (G.degree b)
  let E := fun b => P.E (G.degree b)
  have payR : (∑ x ∈ R, (G.neighborFinset x ∩ R).card * U x) ≤
      (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, (G.neighborFinset x ∩ R).card) * 1000 := by
    refine outer_edges G R U L 1000 ?_
    intro x hx y hy
    obtain ⟨o,h,l,d⟩ := shape x hx
    obtain ⟨o',h',l',d'⟩ := shape y (mem_inter.mp hy).2
    dsimp only [U,L]
    rw [d,d']
    exact rr ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l
      ⟨t y, by omega⟩ ⟨s y, by omega⟩ o' h' l' (supports x hx y hy)
  have payB := cross_edges G R B V C E (fun x => 2*t x+2-G.degree x) L 400 (by
    intro x hx b hb
    obtain ⟨o,h,l,d⟩ := shape x hx
    obtain ⟨e,ub⟩ := cols b (mem_inter.mp hb).2
    have pos : 0 < (G.neighborFinset b ∩ R).card :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset b x).mpr
        ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1).symm, hx⟩⟩
    dsimp only [V,C,E,L]
    rw [d]
    exact rb ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l ⟨G.degree b, by omega⟩ (by
      change k < G.degree b
      omega)) flip
  have prices : (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, L x b) ≤
      (∑ x ∈ R, P.W (s x + t x) * p) +
      3 * ∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have dis : Disjoint (G.neighborFinset x ∩ Bᶜ) (G.neighborFinset x ∩ B) :=
      disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_inter.mp h).2 (mem_inter.mp h').2
    have split : (G.neighborFinset x ∩ Bᶜ) ∪ (G.neighborFinset x ∩ B) = G.neighborFinset x := by
      ext y
      by_cases hy : y ∈ B <;> simp [hy]
    rw [← nbhd x hx, ← sum_union dis, split]
    dsimp only [L, charge]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (wt x hx)) _
  have rows : (∑ x ∈ R, (a*t x + 100*s x + P.W (s x + t x)*p + 78*(G.degree x/2))) ≤
      ∑ x ∈ R, (t x * U x + s x * V x + c) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨o,h,l,d⟩ := shape x hx
    rw [d]
    exact test.1 ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l
  have columns : (∑ b ∈ B, (P.d * G.degree b + E b * G.degree b + 78 * (G.degree b / 2))) ≤
      ∑ b ∈ B, ((G.neighborFinset b ∩ R).card * C b + P.e) := by
    refine sum_le_sum fun b hb => ?_
    obtain ⟨eq,ub⟩ := cols b hb
    rw [show (G.neighborFinset b ∩ R).card = G.degree b - k by omega]
    exact bb ⟨G.degree b, by omega⟩ (by change k ≤ G.degree b; omega)
  simp only [se,te,tt,ss] at payR payB columns
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, tt, ss, sz, nb, bp]
    at rows columns
  have gap := test.2
  unfold GapTest at gap
  omega

-- At fixed t, the s indices in each row run from t to 12-t.
def entry (m : List (List ℕ)) (s t : ℕ) : ℕ :=
  (m.getD (t-1) []).getD (s-t) 0

def clear : Prices where
  U := entry
    [[281, 343, 489, 551, 691, 753, 893, 976, 1089, 1103, 1195],
     [797, 824, 892, 917, 981, 1029, 1091, 1092, 1132],
     [961, 976, 1019, 1054, 1107, 1105, 1128],
     [1037, 1073, 1119, 1115, 1131],
     [1131, 1128, 1143],
     [1146]]
  V := entry
    [[44, 41, 38, 38, 38, 38, 38, 62, 86, 86, 86],
     [56, 53, 50, 50, 50, 74, 98, 98, 98],
     [68, 65, 62, 86, 107, 107, 107],
     [80, 98, 116, 116, 116],
     [124, 123, 120],
     [130]]
  C := fun j => [300, 286, 307, 313, 326, 338, 356, 362, 374].getD j 0
  W := fun j => if j < 9 then 0 else if j = 9 then 3 else 6
  E := fun j => [0, 5, 4, 4, 0, 1, 0, 3, 3].getD j 0
  d := 377
  e := 360

set_option maxHeartbeats 6000000 in
lemma clear_pair : PairTest clear := by
  unfold PairTest
  decide

set_option maxHeartbeats 6000000 in
lemma clear_cross : CrossTest clear 0 := by
  unfold CrossTest
  decide

set_option maxHeartbeats 6000000 in
lemma clear_inside : InsideTest clear 0 := by
  unfold InsideTest
  decide

lemma clear_71 : RowTest clear 71 1203 1056 ∧ GapTest clear 71 0 1203 1056 := by
  unfold RowTest GapTest
  decide

lemma clear_72 : RowTest clear 72 1203 1062 ∧ GapTest clear 72 0 1203 1062 := by
  unfold RowTest GapTest
  decide

lemma clear_73 : RowTest clear 73 1203 1068 ∧ GapTest clear 73 0 1203 1068 := by
  unfold RowTest GapTest
  decide

def single : Prices where
  U := entry
    [[59, 99, 253, 293, 411, 451, 569, 645, 737, 697, 735],
     [717, 740, 820, 834, 887, 935, 1007, 982, 996],
     [929, 946, 1001, 1040, 1106, 1087, 1093],
     [1028, 1078, 1160, 1143, 1146],
     [1172, 1168, 1184],
     [1189]]
  V := entry
    [[96, 78, 60, 60, 60, 60, 60, 92, 140, 140, 140],
     [108, 90, 72, 72, 72, 104, 150, 150, 150],
     [120, 102, 84, 116, 159, 159, 159],
     [132, 144, 168, 168, 168],
     [201, 188, 175],
     [207]]
  C := fun j => [300, 300, 68, 202, 281, 305, 328, 336, 352].getD j 0
  W := fun j => if j < 9 then 0 else if j = 9 then 4 else 10
  E := fun j => [0, 0, 0, 0, 6, 13, 12, 16, 18].getD j 0
  d := 336
  e := 682

set_option maxHeartbeats 6000000 in
lemma single_pair : PairTest single := by
  unfold PairTest
  decide

set_option maxHeartbeats 6000000 in
lemma single_cross : CrossTest single 1 := by
  unfold CrossTest
  decide

set_option maxHeartbeats 6000000 in
lemma single_inside : InsideTest single 1 := by
  unfold InsideTest
  decide

lemma single_71 : RowTest single 71 1335 1412 ∧ GapTest single 71 1 1335 1412 := by
  unfold RowTest GapTest
  decide

lemma single_72 : RowTest single 72 1326 1376 ∧ GapTest single 72 1 1326 1376 := by
  unfold RowTest GapTest
  decide

lemma single_73 : RowTest single 73 1317 1340 ∧ GapTest single 73 1 1317 1340 := by
  unfold RowTest GapTest
  decide

end Outer26

open Outer26

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro G _ B tf sat lo hi _sparse nb bi independent eq small _large move
  by_contra fail
  have bad (S : Finset (Fin 25)) :
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card :=
    Nat.le_of_not_gt fun h => fail ⟨S, by omega⟩
  obtain ⟨R,K,dis,part,pos,full,cols,same⟩ := remove_isolated G B sat bi
  let p := ∑ b ∈ B, G.degree b
  let s (x : Fin 25) := (G.neighborFinset x ∩ B).card
  let t (x : Fin 25) := (G.neighborFinset x ∩ R).card
  change p + 26 = G.edgeFinset.card at eq
  have sz : R.card = 13 - K.card := by
    have h := congrArg Finset.card part
    rw [card_union_of_disjoint dis, card_compl, Fintype.card_fin, nb] at h
    omega
  have shape (x) (hx : x ∈ R) :
      0 < t x ∧ t x ≤ s x ∧ s x + t x ≤ 12 ∧ G.degree x = s x + t x := by
    have deg : G.degree x = s x + t x := by
      unfold s t
      rw [← same x hx, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have up := (independent _ (independent_neighbors G tf x)).1
    rw [card_neighborFinset_eq_degree] at up
    have hx' : x ∈ Bᶜ := by rw [← part]; exact mem_union.mpr (Or.inl hx)
    have one := move {x} (singleton_subset_iff.mpr hx') (by simp)
    rw [sum_singleton, same x hx] at one
    change 2 * t x - G.degree x ≤ 0 at one
    exact ⟨pos x hx, by omega, by omega, deg⟩
  have wt (x) (_hx : x ∈ R) : (∑ y ∈ G.neighborFinset x, G.degree y) ≤ p := by
    have h := (independent _ (independent_neighbors G tf x)).2
    omega
  have supports (x) (_hx : x ∈ R) (y) (hy : y ∈ G.neighborFinset x ∩ R) :
      s x + s y ≤ 12 := by
    have sep : Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset y ∩ B) :=
      disjoint_left.mpr fun z hxz hyz =>
        independent_neighbors G tf x y (mem_inter.mp hy).1 z (mem_inter.mp hxz).1
          ((G.mem_neighborFinset y z).mp (mem_inter.mp hyz).1)
    have h := card_le_card (show (G.neighborFinset x ∩ B) ∪ (G.neighborFinset y ∩ B) ⊆ B from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint sep, nb] at h
    exact h
  have cross : (∑ x ∈ R, s x) + 12 * K.card = p := by
    unfold s p
    rw [sum_flip, ← nb, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun b hb => cols b hb
  have iso (x) (hx : x ∈ K) : G.degree x = 12 := by
    rw [← card_neighborFinset_eq_degree, full x hx, nb]
  have tt : (∑ x ∈ R, t x) = 52 := by
    have whole := sum_add_sum_compl B (fun v => G.degree v)
    have isolated : (∑ x ∈ K, G.degree x) = K.card * 12 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl iso
    have rows : (∑ x ∈ R, G.degree x) = (∑ x ∈ R, s x) + (∑ x ∈ R, t x) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => (shape x hx).2.2.2
    rw [sum_degrees_eq_twice_card_edges, ← part, sum_union dis, isolated, rows] at whole
    change p + _ = _ at whole
    omega
  have par : (∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) + 26 * 26 ≤
      26 * ((∑ x ∈ R, G.degree x / 2) + (∑ b ∈ B, G.degree b / 2) + K.card*6) := by
    have isolated : (∑ x ∈ K, G.degree x / 2) = K.card * 6 := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [iso x hx]
    have h := parity G R tf bad tt
    rw [← sum_add_sum_compl B, ← part, sum_union dis, isolated] at h
    unfold t
    omega
  have flip (b) (hb : b ∈ B) :
      (∑ x ∈ G.neighborFinset b ∩ R, (2*t x+2-G.degree x)) ≤ G.degree b := by
    refine le_trans ?_ (one_flip G B tf bi bad eq b hb)
    have sub : G.neighborFinset b ∩ R ⊆ G.neighborFinset b := inter_subset_left
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    apply le_of_eq
    refine sum_congr rfl fun x hx => ?_
    rw [same x (mem_inter.mp hx).2]
  have st : (∑ x ∈ R, t x) ≤ ∑ x ∈ R, s x :=
    sum_le_sum fun x hx => (shape x hx).2.1
  have finish := price_bound G R B p K.card s t (fun _ => rfl) (fun _ => rfl)
    sz nb rfl tt (by omega) shape supports (fun b hb => ⟨cols b hb, small b hb⟩)
    same wt flip par
  have cases : p = 71 ∨ p = 72 ∨ p = 73 := by omega
  rcases (show K.card = 0 ∨ K.card = 1 by omega) with hk | hk
  · rw [hk] at finish
    rcases cases with hp | hp | hp
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_71
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_72
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_73
  · rw [hk] at finish
    rcases cases with hp | hp | hp
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_71
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_72
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_73
