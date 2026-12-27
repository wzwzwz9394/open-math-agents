import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1

/-!
Colour the unordered pairs {z,-z} independently. Write D(t) for the
distinct such pairs arising from differences of distinct members of t.
For k-element sets put m = (floor(log₂ |G|) + 1) k + 2. A product count
gives a single colouring with at least m occurrences of each colour
on every D(t) of size at least 8m. Indeed, on 8m coordinates the
weight of a failure is at least 2^(7m), while the total weight is
3^(8m). The resulting fraction is at most 2^(-m), leaving room to
take the union over both colours and all k-element sets.

The remaining task is a constrained recolouring problem. Split every
smaller D(t) while changing fewer than m coordinates on each larger
one. The two cases separate the regimes of large and small 2-torsion,
where negation has different numbers of fixed points. The constant
can be taken above 32 in the proposed hypotheses so the large-set
threshold falls below the pair count for large orders.
-/

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R4

open Finset OMA.S_opg_ramsey_properties_of_cayley_graphs
open scoped Classical

/-- Weight a bit by two if it differs from the requested colour on the test.
The sum of the weights over all assignments factors by coordinate. -/
private lemma moment {X : Type} [Fintype X] (D : Finset X) (b : Bool) :
    (∑ f : X → Bool, (2 : ℕ) ^ (D.filter fun x => f x ≠ b).card) =
      3 ^ D.card * 2 ^ (Fintype.card X - D.card) := by
  let w (x : X) (a : Bool) : ℕ := if x ∈ D ∧ a ≠ b then 2 else 1
  have row (x : X) : (∑ a, w x a) = if x ∈ D then 3 else 2 := by
    rw [Fintype.sum_bool]
    cases b <;> by_cases h : x ∈ D <;> simp [w, h]
  have col (f : X → Bool) :
      (∏ x, w x (f x)) = 2 ^ (D.filter fun x => f x ≠ b).card := by
    have e : (univ.filter fun x => x ∈ D ∧ f x ≠ b) = D.filter fun x => f x ≠ b := by
      ext
      simp
    unfold w
    rw [prod_ite, e]
    simp
  simp_rw [← col]
  rw [← Fintype.prod_sum w]
  simp_rw [row]
  rw [prod_ite]
  have e : (univ.filter fun x => x ∉ D) = Dᶜ := by ext; simp
  simp [e, card_compl]

/-- On a test of size at least eight times the margin, at most a
2^(-m) fraction of all assignments give fewer than m hits. -/
private lemma tail_bound {X : Type} [Fintype X] (D : Finset X) (b : Bool)
    (m : ℕ) (hd : 8 * m ≤ D.card) :
    (univ.filter fun f : X → Bool => (D.filter fun x => f x = b).card < m).card *
      2 ^ m ≤ 2 ^ Fintype.card X := by
  obtain ⟨E, he, hsize⟩ := Finset.exists_subset_card_eq hd
  let A := univ.filter fun f : X → Bool => (D.filter fun x => f x = b).card < m
  have lower : A.card * 2 ^ (7*m) ≤ 3 ^ E.card * 2 ^ (Fintype.card X - E.card) := by
    rw [← moment E b]
    calc
      _ = ∑ _f ∈ A, (2:ℕ) ^ (7*m) := by simp
      _ ≤ ∑ f ∈ A, 2 ^ (E.filter fun x => f x ≠ b).card := by
        apply sum_le_sum
        intro f hf
        have hlt := (mem_filter.mp hf).2
        have hle := card_le_card (filter_subset_filter (fun x => f x = b) he)
        have hsum := card_filter_add_card_filter_not (s := E) (fun x => f x = b)
        have hcnt : (E.filter fun x => f x = b).card +
            (E.filter fun x => f x ≠ b).card = 8*m := hsum.trans hsize
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  have hN := card_le_univ E
  rw [hsize] at lower hN
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (6*m) by positivity)
  calc
    _ = A.card * 2 ^ (7*m) := by rw [mul_assoc, ← pow_add, show m+6*m = 7*m by omega]
    _ ≤ _ := lower
    _ ≤ (2 ^ 14) ^ m * 2 ^ (Fintype.card X - 8*m) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

/-- Union bound over all k-subsets and both colours, with integer arithmetic. -/
private lemma seed {G X : Type} [Fintype G] [Fintype X]
    (D : Finset G → Finset X) (k m : ℕ)
    (hm : m = (Nat.log 2 (Fintype.card G) + 1) * k + 2) :
    ∃ f : X → Bool, ∀ t : Finset G, t.card = k → 8*m ≤ (D t).card →
      ∀ b, m ≤ ((D t).filter fun x => f x = b).card := by
  let T := ((univ : Finset G).powersetCard k).filter fun t => 8*m ≤ (D t).card
  let I := T ×ˢ (univ : Finset Bool)
  let A (i : Finset G × Bool) :=
    univ.filter fun f : X → Bool => ((D i.1).filter fun x => f x = i.2).card < m
  have small : I.card < 2 ^ m := by
    let l := Nat.log 2 (Fintype.card G) + 1
    have ht : T.card ≤ (2 ^ l) ^ k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard, card_univ]
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _)
    unfold I
    rw [card_product, card_univ, Fintype.card_bool, hm, pow_add, pow_mul]
    have hp : 0 < (2 ^ l) ^ k := by positivity
    change T.card * 2 < (2 ^ l) ^ k * 4
    omega
  have budget : (I.biUnion A).card * 2 ^ m ≤ I.card * 2 ^ Fintype.card X := by
    calc
      _ ≤ (∑ i ∈ I, (A i).card) * 2 ^ m := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i ∈ I, (A i).card * 2 ^ m := sum_mul ..
      _ ≤ ∑ _i ∈ I, 2 ^ Fintype.card X := by
        apply sum_le_sum
        intro i hi
        exact tail_bound _ _ _ (mem_filter.mp (mem_product.mp hi).1).2
      _ = _ := by simp
  by_contra! h
  have allbad : (univ : Finset (X → Bool)) ⊆ I.biUnion A := by
    intro f _
    obtain ⟨t, ht, hd, b, hb⟩ := h f
    exact mem_biUnion.mpr ⟨(t,b), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ht⟩, hd⟩, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hcard := card_le_card allbad
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hcard
  have contra := (Nat.mul_le_mul_right (2 ^ m) hcard).trans budget
  rw [mul_comm] at contra
  exact (Nat.not_le_of_gt small) (Nat.le_of_mul_le_mul_right contra (by positivity))

private lemma assemble {G : Type} [AddCommGroup G] [Fintype G] (C : ℕ)
    (repair :
    let k := C * Nat.log 2 (Fintype.card G) + 1
    let m := (Nat.log 2 (Fintype.card G) + 1) * k + 2
    let D (t : Finset G) := t.offDiag.image (fun p => ({p.1 - p.2, p.2 - p.1} : Finset G))
    ∀ f : Finset G → Bool,
      (∀ t : Finset G, t.card = k → 8*m ≤ (D t).card →
        ∀ b, m ≤ ((D t).filter fun x => f x = b).card) →
      ∃ g : Finset G → Bool, ∀ t : Finset G, t.card = k →
        ((D t).card < 8*m → ∀ b, ∃ x ∈ D t, g x = b) ∧
        (8*m ≤ (D t).card → ((D t).filter fun x => f x ≠ g x).card < m)) :
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G)) := by
  let k := C * Nat.log 2 (Fintype.card G) + 1
  let m := (Nat.log 2 (Fintype.card G) + 1) * k + 2
  let D (t : Finset G) := t.offDiag.image (fun p => ({p.1 - p.2, p.2 - p.1} : Finset G))
  obtain ⟨f, hf⟩ := seed D k m rfl
  obtain ⟨g, hg⟩ := repair f hf
  have hit (t : Finset G) (ht : t.card = k) (b : Bool) : ∃ x ∈ D t, g x = b := by
    rcases lt_or_ge (D t).card (8*m) with h | h
    · exact (hg t ht).1 h b
    by_contra! miss
    have sub : ((D t).filter fun x => f x = b) ⊆ ((D t).filter fun x => f x ≠ g x) := by
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, fun e => miss x hx (e.symm.trans he)⟩
    exact (not_lt_of_ge ((hf t ht h b).trans (card_le_card sub))) ((hg t ht).2 h)
  let S : Set G := {z | g {z, -z} = true}
  have symm (z : G) (hz : z ∈ S) : -z ∈ S := by
    change g {-z, - -z} = true
    rw [neg_neg, pair_comm]
    exact hz
  have edge (x y : G) (hne : x ≠ y) :
      (cayley S).Adj x y ↔ g {x-y, y-x} = true := by
    have eq : x-y ∈ S ↔ g {x-y, y-x} = true := by simp [S]
    rw [← eq, cayley, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · simpa only [neg_sub] using symm _ h
    · exact fun h => ⟨hne, Or.inl h⟩
  refine ⟨S, symm, ?_, ?_⟩
  · intro t ht
    by_contra! h
    obtain ⟨u, hu, hk⟩ := exists_subset_card_eq (show k ≤ t.card from h)
    obtain ⟨x, hx, hb⟩ := hit u hk false
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hbu, ne⟩ := mem_offDiag.mp hab
    have e := (edge a b ne).mp (ht (hu ha) (hu hbu) ne)
    exact Bool.false_ne_true (hb.symm.trans e)
  · intro t ht
    by_contra! h
    obtain ⟨u, hu, hk⟩ := exists_subset_card_eq (show k ≤ t.card from h)
    obtain ⟨x, hx, hb⟩ := hit u hk true
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hbu, ne⟩ := mem_offDiag.mp hab
    exact ht (hu ha) (hu hbu) ne ((edge a b ne).mpr hb)

/-- Repair for groups in which the subgroup killed by two has at least
as many elements as it has cosets. -/
def H1 : Prop :=
  ∃ C : ℕ, 32 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    Fintype.card G ≤ (univ.filter fun x : G => x = -x).card ^ 2 →
    let k := C * Nat.log 2 (Fintype.card G) + 1
    let m := (Nat.log 2 (Fintype.card G) + 1) * k + 2
    let D (t : Finset G) := t.offDiag.image (fun p => ({p.1 - p.2, p.2 - p.1} : Finset G))
    ∀ f : Finset G → Bool,
      (∀ t : Finset G, t.card = k → 8*m ≤ (D t).card →
        ∀ b, m ≤ ((D t).filter fun x => f x = b).card) →
      ∃ g : Finset G → Bool, ∀ t : Finset G, t.card = k →
        ((D t).card < 8*m → ∀ b, ∃ x ∈ D t, g x = b) ∧
        (8*m ≤ (D t).card → ((D t).filter fun x => f x ≠ g x).card < m)

/-- Repair for groups in which the subgroup killed by two has fewer
elements than cosets. -/
def H2 : Prop :=
  ∃ C : ℕ, 32 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    (univ.filter fun x : G => x = -x).card ^ 2 < Fintype.card G →
    let k := C * Nat.log 2 (Fintype.card G) + 1
    let m := (Nat.log 2 (Fintype.card G) + 1) * k + 2
    let D (t : Finset G) := t.offDiag.image (fun p => ({p.1 - p.2, p.2 - p.1} : Finset G))
    ∀ f : Finset G → Bool,
      (∀ t : Finset G, t.card = k → 8*m ≤ (D t).card →
        ∀ b, m ≤ ((D t).filter fun x => f x = b).card) →
      ∃ g : Finset G → Bool, ∀ t : Finset G, t.card = k →
        ((D t).card < 8*m → ∀ b, ∃ x ∈ D t, g x = b) ∧
        (8*m ≤ (D t).card → ((D t).filter fun x => f x ≠ g x).card < m)

theorem main : H1 → H2 → OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H2 := by
  rintro ⟨A, _, hA⟩ ⟨B, _, hB⟩
  refine ⟨max A B, ?_⟩
  intro G _ _ hn
  rcases le_or_gt (Fintype.card G) ((univ.filter fun x : G => x = -x).card ^ 2) with h | h
  · obtain ⟨S, hs, hc, hi⟩ := assemble A (G := G) (hA G hn h)
    have le := Nat.mul_le_mul_right (Nat.log 2 (Fintype.card G)) (le_max_left A B)
    exact ⟨S, hs, fun t ht => (hc t ht).trans le, fun t ht => (hi t ht).trans le⟩
  · obtain ⟨S, hs, hc, hi⟩ := assemble B (G := G) (hB G hn h)
    have le := Nat.mul_le_mul_right (Nat.log 2 (Fintype.card G)) (le_max_right A B)
    exact ⟨S, hs, fun t ht => (hc t ht).trans le, fun t ht => (hi t ht).trans le⟩

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R4
