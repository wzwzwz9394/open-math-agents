import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1

-- Credit: @Amaya12138
/-!
# Four nonminimal members cannot distinguish all rows in height three

For either residual case, suppose containment in at most four
nonminimal members distinguishes all members of D. Discard the top.
Every remaining test is a coatom by height three. Mark a row at
each test that fails to contain it. Taking unions takes the union
of marks, so injectivity on D also detects order there. Adjoining
an arbitrary row to a D-member now detects containment in that
member. Consequently marks distinguish rows within X, Y and N.

At most one row has no marks. With at most three tests, each cell
has at most three singletons, and the two-mark baseline already
contradicts the column bounds. With four tests m is at least eight.
Each test has three marks. Two distinct one-mark rows in D would
join to a nonminimal row with at most two marks, which is impossible.
Thus X and Y can share at most one singleton profile, giving at most
ten one-mark rows across all four cells. The largest rows of X, Y
and N have all four marks, since each cell has more than eight rows.
Counting these three rows, the top and the four tests gives at least
2|F| + 8 + 4 - 10 - 2 = 8m+6+4t marks. The four column bounds allow
at most 8m+4+4t.

With exactly three minima, suppose they all lie below a proper J.
For rows below a minimum W, record the minima that fail to contain
the row. There are four profiles. Height three makes a profile
determine all D-supersets, since adjoining a row below J to any
minimum either fixes that minimum or gives J. The profiles separate
rows within X, Y and N. The only possible shared X,Y profile is that
of W, by taking the union. Thus W contains at most 4+5+1 = 10 rows.

No point outside W can occur in all its strict D-extensions, since
that would require at least 2m+2+t rows below W. In particular each
W has a private intermediate extension outside J. Together with the
three minima, J and the top this accounts for eight distinct members.
A ninth would give some W three intermediate extensions. Each contains
at least 2m+2+t rows, with pairwise overlaps confined below W. This
exceeds the available 4m+3+2t rows. The unique private extension of W
must avoid every point of J outside W, by the same frequency bound.

In this configuration every minimum is the intersection of J and
its private extension. Those four intermediate members would therefore
distinguish all rows in D, contradicting the general bound above.

If W and V are the only minima and J = W ∪ V is proper, height three
makes J a coatom. Below J each of the two union projections has just
two values. In each exclusive cell and the double cell their joint
image omits (W,V), and the projections are jointly injective. The
neither cell can also use (W,V), giving at most 3+3+3+4 = 13 rows.
Outside J every row contains any fixed point of the top outside J.
Width at least three forces at least six double rows, so at least
fourteen rows must lie below J. This rules out the proper join.

Now suppose J is the top. Write P, Q for the upper intervals of W, V.
They meet only at the top. For an intermediate K above W, each row
below K projects into {W,K} × Q. In X and Y the projections are
injective and omit (W,V). A shared image has second coordinate T:
the union of its two representatives lies below K and contains W.
So X and Y together have at most 2|Q|+1 rows below K. Counting the
two double rows and using the frequency bound outside K forces many
N-rows below K. Distinct such K share only the N-rows below W.

Three intermediate members on the larger side now exceed the N budget.
With both intervals of size at most four, zero or one intermediate
member gives a separator and too few rows below the minimum. Thus
both intervals have size four and m = 7. Each minimum contains at
least three N-rows: otherwise the two intermediate members cover N,
and one of them must contain its top. Taking unions across the two
minima injects the product of these subfamilies into N, giving at
least nine rows where only eight are available.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1
open Classical Finset OMA.R_wp_frankl_conjecture_R3 OMA.R_wp_frankl_conjecture_R3_H1_R1

/-- Count incidences by columns and by rows. The baseline is two marks
per row. Singleton and empty rows incur deficits, while heavy rows
contribute a surplus. -/
lemma budget {α β : Type} (F : Finset α) (C : Finset β) (p : α → Finset β)
    (M : ℕ) (sub : ∀ A ∈ F, p A ⊆ C)
    (col : ∀ K ∈ C, (F.filter fun A => K ∈ p A).card ≤ M) :
    2*F.card + (F.filter fun A => 3 ≤ (p A).card).card +
      (F.filter fun A => 4 ≤ (p A).card).card ≤ C.card*M +
      2*(F.filter fun A => (p A).card = 0).card + (F.filter fun A => (p A).card = 1).card := by
  let edges := fun (S : Finset α) (U : Finset β) =>
    (S ×ˢ U).filter fun e => e.2 ∈ p e.1
  have hi : ∀ U ⊆ C, (edges F U).card ≤ U.card * M := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [edges]
    | @insert k U n ih =>
      intro h
      have a := col k (h (mem_insert_self _ _))
      have b := ih (fun _ e => h (mem_insert_of_mem e))
      have le : edges F (insert k U) ⊆ edges F U ∪ ((F.filter fun A => k ∈ p A) ×ˢ {k}) := by
        rintro ⟨A,L⟩ e
        obtain ⟨m,t⟩ := mem_filter.mp e
        obtain ⟨fa,l⟩ := mem_product.mp m
        change L ∈ insert k U at l
        rcases mem_insert.mp l with rfl|u
        · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨fa,t⟩,mem_singleton_self _⟩))
        exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨fa,u⟩,t⟩))
      refine le_trans (card_le_card le) (le_trans (card_union_le _ _) ?_)
      rw [card_product,card_singleton,card_insert_of_notMem n,Nat.add_mul]
      omega
  have lo : ∀ S ⊆ F, 2*S.card + (S.filter fun A => 3 ≤ (p A).card).card +
      (S.filter fun A => 4 ≤ (p A).card).card ≤ (edges S C).card +
      2*(S.filter fun A => (p A).card = 0).card + (S.filter fun A => (p A).card = 1).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert A S n ih =>
      intro h
      have a := sub A (h (mem_insert_self _ _))
      have b := ih (fun _ e => h (mem_insert_of_mem e))
      have le : edges S C ∪ ({A} ×ˢ p A) ⊆ edges (insert A S) C := by
        rintro ⟨B,k⟩ e
        rcases mem_union.mp e with u|v
        · obtain ⟨m,t⟩ := mem_filter.mp u
          obtain ⟨s,c⟩ := mem_product.mp m
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem s,c⟩,t⟩
        obtain ⟨m,t⟩ := mem_product.mp v
        change B ∈ ({A} : Finset α) at m
        obtain rfl := mem_singleton.mp m
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _,a t⟩,t⟩
      have d : Disjoint (edges S C) ({A} ×ˢ p A) := by
        apply disjoint_left.mpr
        intro e u v
        have m := (mem_product.mp (mem_filter.mp u).1).1
        exact n ((mem_singleton.mp (mem_product.mp v).1) ▸ m)
      have r := card_le_card le
      rw [card_union_of_disjoint d,card_product,card_singleton] at r
      have inc : ∀ (q : α → Prop) [DecidablePred q],
          ((insert A S).filter q).card = (S.filter q).card + if q A then 1 else 0 := by
        intro q i
        rw [filter_insert]
        split
        · exact card_insert_of_notMem (fun e => n (mem_filter.mp e).1)
        · simp
      rw [card_insert_of_notMem n,inc,inc,inc,inc]
      split_ifs <;> omega
  have := hi C (Subset.refl _)
  have := lo F (Subset.refl _)
  omega

lemma singles {α β : Type} (S : Finset α) (C : Finset β) (p : α → Finset β)
    (sub : ∀ A, p A ⊆ C)
    (i : ∀ A ∈ S, ∀ B ∈ S, (p A).card = 1 → p A = p B → A = B) :
    (S.filter fun A => (p A).card = 1).card ≤ C.card := by
  let G := C.image fun k => ({k} : Finset β)
  refine le_trans (b := G.card) ?_ card_image_le
  apply card_le_card_of_injOn p
  · intro A ha
    obtain ⟨k,e⟩ := card_eq_one.mp (mem_filter.mp ha).2
    exact mem_image.mpr ⟨k,sub A (by rw [e]; exact mem_singleton_self _),e.symm⟩
  exact fun A a B b => i A (mem_filter.mp a).1 B (mem_filter.mp b).1 (mem_filter.mp a).2

lemma fullMask {α : Type} (C S : Finset (Set α)) (cc : C.card = 4)
    (big : 8 < S.card) (closed : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S)
    (p : Set α → Finset (Set α)) (ep : ∀ A, p A = C.filter fun K => ¬ A ⊆ K)
    (inj : Set.InjOn p (↑S : Set (Set α))) : ∃ A ∈ S, (p A).card = 4 := by
  obtain ⟨A,sa,top⟩ := top_row S (card_pos.mp (by omega)) closed
  refine ⟨A,sa,?_⟩
  have e : p A = C := by
    rw [ep]
    apply filter_eq_self.mpr
    intro K ck ak
    have le : S.card ≤ (C.erase K).powerset.card := by
      apply card_le_card_of_injOn p _ inj
      intro B sb
      apply mem_powerset.mpr
      intro R hr
      rw [ep] at hr
      obtain ⟨cr,br⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨fun r => br (fun _ b => r.symm ▸ ak (top B sb b)),cr⟩
    rw [card_powerset,card_erase_of_mem ck,cc] at le
    exact Nat.not_le_of_gt big le
  rw [e,cc]

lemma six {α : Type} (D : Finset (Set α)) (W V J T : Set α)
    (dw : W ∈ D) (dv : V ∈ D) (dj : J ∈ D) (dt : T ∈ D)
    (wv : ¬ W ⊆ V) (vw : ¬ V ⊆ W) (wj : W ⊆ J) (vj : V ⊆ J)
    (jt : J ⊂ T) (top : ∀ R ∈ D, R ⊆ T) (cov : ∀ R ∈ D, W ⊆ R ∨ V ⊆ R)
    (width : ∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) : 6 ≤ D.card := by
  obtain ⟨A,da,B,db,C,dc,ab,ba,ac,ca,bc,cb⟩ := width
  let S : Finset (Set α) := {A,B,C}
  have sd : S ⊆ D := insert_subset da (insert_subset db (singleton_subset_iff.mpr dc))
  have sz : S.card = 3 := by
    have e : A ≠ B := fun e => ab (by rw [e])
    have f : A ≠ C := fun e => ac (by rw [e])
    have g : B ≠ C := fun e => bc (by rw [e])
    simp [S,e,f,g]
  have anti : ∀ L ∈ S, ∀ R ∈ S, L ⊆ R → L = R := by
    simp only [S,mem_insert,mem_singleton]
    rintro L (rfl|rfl|rfl) R (rfl|rfl|rfl) h <;> first | rfl | contradiction
  have nt : T ∉ S := by
    intro h
    exact ab ((anti A (by simp [S]) T h (top A da)) ▸
      (show T ⊆ B from (anti B (by simp [S]) T h (top B db)).symm.subset))
  have notboth : W ∈ S → V ∈ S → False := by
    intro sw sv
    have le : S ⊆ ({W,V} : Finset (Set α)) := by
      intro R hr
      rcases cov R (sd hr) with wr|vr
      · exact mem_insert.mpr (Or.inl (anti W sw R hr wr).symm)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (anti V sv R hr vr).symm))
    have := card_le_card le
    have := card_insert_le W ({V} : Finset (Set α))
    have : ({V} : Finset (Set α)).card = 1 := card_singleton _
    omega
  have add : ∀ L ∈ D, ∀ R ∈ D, L ∉ S → R ∉ S → L ≠ R → L ⊆ J → R ⊆ J → 6 ≤ D.card := by
    intro L dl R dr ls rs lr lj rj
    have tl : T ≠ L := fun e => jt.2 (e.symm ▸ lj)
    have tr : T ≠ R := fun e => jt.2 (e.symm ▸ rj)
    have sub : insert T (insert L (insert R S)) ⊆ D := insert_subset dt (insert_subset dl (insert_subset dr sd))
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp [tl,tr,nt]),card_insert_of_notMem (by simp [lr,ls]),
      card_insert_of_notMem rs,sz] at h
    exact h
  have wne : W ≠ J := fun e => vw (e.symm ▸ vj)
  have vne : V ≠ J := fun e => wv (e.symm ▸ wj)
  by_cases js : J ∈ S
  · exact add W dw V dv (fun h => wne (anti W h J js wj)) (fun h => vne (anti V h J js vj))
      (fun e => wv (by rw [e])) wj vj
  by_cases sw : W ∈ S
  · exact add V dv J dj (notboth sw) js vne vj Set.Subset.rfl
  exact add W dw J dj sw js wne wj Set.Subset.rfl

def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    let up := fun A : Set α => D.filter fun W => A ⊆ W
    (∀ L ∈ X, ∀ M ∈ X, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (up P).card * (up Q).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    E.card = 3 →
    (∀ J ∈ D, (∀ W ∈ E, W ⊆ J) → ∀ R ∈ D, R ⊆ J) →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    let up := fun A : Set α => D.filter fun W => A ⊆ W
    (∀ L ∈ X, ∀ M ∈ X, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (up P).card * (up Q).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    4 ≤ E.card →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1.H1 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count sx sy bound chain height branch _ pairs forks width
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
  obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp (by omega))
    (fun W hw A ha => act W hw A (mem_filter.mp ha).1)
  let hits := fun (S : Finset (Set α)) (K : Set α) => S.filter fun A => A ⊆ K
  have offCore : ∀ A ∈ N, ∀ z ∈ A, ¬ ∀ R ∈ D, z ∈ R := by
    intro A na z za both
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp na
    have dis : Disjoint X Y := disjoint_left.mpr fun _ a b =>
      (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
    have sub : X ∪ Y ⊆ F.filter fun B => z ∈ B := by
      intro B hb
      have freq := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
      have forced : ∀ C ∈ F, x ∈ C → y ∈ C → z ∈ C := by
        intro C fc xc yc
        exact both C (mem_filter.mpr ⟨fc,xc,yc⟩)
      rcases mem_union.mp hb with xb|yb
      · obtain ⟨fb,xB,yB⟩ := mem_filter.mp xb
        refine mem_filter.mpr ⟨fb,?_⟩
        by_contra n
        have le : Y ∪ D ⊆ F.filter fun C => z ∈ C := by
          intro C hC
          rcases mem_union.mp hC with a|a
          · obtain ⟨fc,_,yc⟩ := mem_filter.mp a
            exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inl xB) (Or.inr yc)).resolve_left n⟩
          obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
        have strict : Y ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
          (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
            (fun h => ya (mem_filter.mp h).2.2) (fun h => xa (mem_filter.mp h).2.1)⟩
        have high := card_lt_card strict
        rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
          (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)] at high
        omega
      obtain ⟨fb,xB,yB⟩ := mem_filter.mp yb
      refine mem_filter.mpr ⟨fb,?_⟩
      by_contra n
      have le : X ∪ D ⊆ F.filter fun C => z ∈ C := by
        intro C hC
        rcases mem_union.mp hC with a|a
        · obtain ⟨fc,xc,_⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inr xc) (Or.inl yB)).resolve_left n⟩
        obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
      have strict : X ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
        (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
          (fun h => xa (mem_filter.mp h).2.1) (fun h => xa (mem_filter.mp h).2.1)⟩
      have high := card_lt_card strict
      rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
        (mem_filter.mp a).2.2 (mem_filter.mp b).2.2)] at high
      omega
    have high := card_le_card sub
    rw [card_union_of_disjoint dis] at high
    have := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
    omega
  have split : ∀ S : Finset (Set α), S.card = (S.filter fun A => x ∈ A ∧ y ∈ A).card +
      (S.filter fun A => x ∈ A ∧ y ∉ A).card + ((S.filter fun A => x ∉ A ∧ y ∈ A).card +
      (S.filter fun A => x ∉ A ∧ y ∉ A).card) := by
    intro S
    have h := card_filter_add_card_filter_not (s := S) (fun A => x ∈ A)
    have a := card_filter_add_card_filter_not (s := S.filter fun A => x ∈ A) (fun A => y ∈ A)
    have b := card_filter_add_card_filter_not (s := S.filter fun A => x ∉ A) (fun A => y ∈ A)
    simp only [filter_filter] at a b
    rw [a,b,h]
  have tot : F.card = D.card + X.card + (Y.card + N.card) := split F
  by_cases many : 3 ≤ E.card
  · apply bad
    have obstruction : (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) := by
      intro G gd size
      by_contra none
      let C := G.erase T
      have small : C.card ≤ 4 := le_trans (card_le_card (erase_subset _ _)) size
      have co : ∀ K ∈ C, K ∈ D ∧ K ⊂ T ∧ ∃ W ∈ D, W ⊂ K := by
        intro K ck
        obtain ⟨nt,gk⟩ := mem_erase.mp ck
        obtain ⟨dk,ne⟩ := mem_sdiff.mp (gd gk)
        refine ⟨dk,⟨top K dk,fun h => nt (Set.Subset.antisymm (top K dk) h)⟩,?_⟩
        by_contra no
        apply ne
        refine mem_filter.mpr ⟨dk,?_⟩
        intro W dw wk
        exact Set.Subset.antisymm wk (by_contra fun n => no ⟨W,dw,wk,n⟩)
      have room : C.card + 4 ≤ m := by
        have dis : Disjoint C E := disjoint_left.mpr fun _ ck =>
          (mem_sdiff.mp (gd (mem_erase.mp ck).2)).2
        have nt : T ∉ C ∪ E := by
          intro h
          rcases mem_union.mp h with c|e
          · exact (mem_erase.mp c).1 rfl
          exact nl T ht (fun R dr => ((mem_filter.mp e).2 R dr (top R dr)).symm.subset)
        have sub : insert T (C ∪ E) ⊆ D :=
          insert_subset ht (union_subset (fun K ck => (co K ck).1) (filter_subset _ _))
        have h := card_le_card sub
        rw [card_insert_of_notMem nt,card_union_of_disjoint dis] at h
        omega
      have maxC : ∀ K ∈ C, ∀ R ∈ D, K ⊂ R → T ⊆ R := by
        intro K ck R dr kr
        obtain ⟨dk,_,W,dw,wk⟩ := co K ck
        exact by_contra fun n => height ⟨W,dw,K,dk,R,dr,T,ht,wk,kr,top R dr,n⟩
      let p := fun A : Set α => C.filter fun K => ¬ A ⊆ K
      have pc : ∀ A, p A ⊆ C := fun _ => filter_subset _ _
      have col : ∀ K ∈ C, (F.filter fun A => K ∈ p A).card ≤ 2*m+1+t := by
        intro K ck
        obtain ⟨dk,kt,_⟩ := co K ck
        obtain ⟨z,zt,zk⟩ := Set.not_subset.mp kt.2
        refine le_trans (card_le_card ?_) (rare z (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.1))
          (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.2)))
        intro A ha
        obtain ⟨fa,h⟩ := mem_filter.mp ha
        have ak := (mem_filter.mp h).2
        have u := maxC K ck _ (act K dk A fa) ⟨Set.subset_union_left,fun e => ak (fun _ a => e (Or.inr a))⟩
        exact mem_filter.mpr ⟨fa,(u zt).resolve_left zk⟩
      have join : ∀ A B, p (A ∪ B) = p A ∪ p B := by
        intro A B
        ext L
        simp only [p,mem_filter,mem_union,Set.union_subset_iff]
        constructor
        · rintro ⟨c,n⟩
          by_cases a : A ⊆ L
          · exact Or.inr ⟨c,fun b => n ⟨a,b⟩⟩
          exact Or.inl ⟨c,a⟩
        rintro (⟨c,n⟩|⟨c,n⟩)
        · exact ⟨c,fun h => n h.1⟩
        exact ⟨c,fun h => n h.2⟩
      have idD : Set.InjOn p (↑D : Set (Set α)) := by
        intro A da B db e
        by_contra n
        apply none
        refine ⟨A,da,B,db,n,?_⟩
        intro K gk
        by_cases kt : K = T
        · rw [kt]; exact iff_of_true (top A da) (top B db)
        have ck : K ∈ C := mem_erase.mpr ⟨kt,gk⟩
        have z : K ∈ p A ↔ K ∈ p B := by rw [e]
        simpa only [p,mem_filter,ck,true_and,not_iff_not] using z
      have lift : ∀ A ∈ F, ∀ B : Set α, p A ⊆ p B →
          (D.filter fun R => B ⊆ R) ⊆ (D.filter fun R => A ⊆ R) := by
        intro A fa B le R hr
        obtain ⟨dr,br⟩ := mem_filter.mp hr
        have ar : p A ⊆ p R := by
          intro K k
          obtain ⟨ck,n⟩ := mem_filter.mp (le k)
          exact mem_filter.mpr ⟨ck,fun rk => n (fun _ b => rk (br b))⟩
        have e : R ∪ A = R := idD (act R dr A fa) dr (by rw [join,union_eq_left.mpr ar])
        exact mem_filter.mpr ⟨dr,fun _ a => e.subset (Or.inr a)⟩
      have inj : ∀ H : Finset (Set α), H ⊆ F →
          (∀ L ∈ H, ∀ M ∈ H, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
          Set.InjOn p (↑H : Set (Set α)) := by
        intro H hf r A a B b e
        exact Set.Subset.antisymm (r A a B b (lift A (hf a) B e.subset))
          (r B b A a (lift B (hf b) A e.symm.subset))
      have ix := inj X (filter_subset _ _) sx
      have iy := inj Y (filter_subset _ _) sy
      have ni : Set.InjOn p (↑N : Set (Set α)) := by
        have le : ∀ A ∈ N, ∀ B ∈ N, p A = p B → A ⊆ B := by
          intro A na B nb e z za
          by_contra n
          apply offCore A na z za
          intro R dr
          have h := lift A (mem_filter.mp na).1 B e.subset
            (mem_filter.mpr ⟨act R dr B (mem_filter.mp nb).1,Set.subset_union_right⟩)
          exact ((mem_filter.mp h).2 za).resolve_right n
        exact fun A a B b e => Set.Subset.antisymm (le A a B b e) (le B b A a e.symm)
      have cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
        intro A a B b
        obtain ⟨fa,xa,_⟩ := mem_filter.mp a
        obtain ⟨fb,_,yb⟩ := mem_filter.mp b
        exact mem_filter.mpr ⟨hc A fa B fb,Or.inl xa,Or.inr yb⟩
      have pos : ∀ A ∈ X ∪ Y, (p A).card ≠ 0 := by
        intro A a z
        have e := card_eq_zero.mp z
        rcases mem_union.mp a with xa|ya
        · apply left A xa
          intro B b G h u
          apply iy b h
          change A ∪ B = A ∪ G at u
          have eq := congrArg p u
          simpa only [join,e,empty_union] using eq
        apply right A ya
        intro B b G h u
        apply ix b h
        change B ∪ A = G ∪ A at u
        have eq := congrArg p u
        simpa only [join,e,union_empty] using eq
      have dpos : ∀ R ∈ D, (p R).card ≠ 0 := by
        intro R dr z
        apply nl R dr
        intro A da
        have h : p R ⊆ p A := by rw [card_eq_zero.mp z]; exact empty_subset _
        exact (mem_filter.mp (lift R (mem_filter.mp dr).1 A h
          (mem_filter.mpr ⟨da,Set.Subset.rfl⟩))).2
      have zero : (F.filter fun A => (p A).card = 0).card ≤ 1 := by
        have aux : ∀ A ∈ F.filter (fun A => (p A).card = 0), A ∈ N ∧ p A = ∅ := by
          intro A a
          obtain ⟨fa,h⟩ := mem_filter.mp a
          refine ⟨?_,card_eq_zero.mp h⟩
          by_cases xA : x ∈ A
          · by_cases yA : y ∈ A
            · exact False.elim (dpos A (mem_filter.mpr ⟨fa,xA,yA⟩) h)
            exact False.elim (pos A (mem_union.mpr (Or.inl (mem_filter.mpr ⟨fa,xA,yA⟩))) h)
          by_cases yA : y ∈ A
          · exact False.elim (pos A (mem_union.mpr (Or.inr (mem_filter.mpr ⟨fa,xA,yA⟩))) h)
          exact mem_filter.mpr ⟨fa,xA,yA⟩
        exact card_le_one.mpr fun A a B b => ni (aux A a).1 (aux B b).1
          ((aux A a).2.trans (aux B b).2.symm)
      let s := fun H : Finset (Set α) => H.filter fun A => (p A).card = 1
      have decomp : (s F).card = (s D).card + (s X).card + ((s Y).card + (s N).card) := by
        simpa only [s,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (s F)
      have sn : (s N).card ≤ C.card := singles N C p pc (fun _ a _ b _ e => ni a b e)
      have bd := budget F C p (2*m+1+t) (fun A _ => pc A) col
      change _ ≤ _ + (s F).card at bd
      have cc : C.card = 4 := by
        by_contra n
        have sd : (s D).card ≤ C.card := singles D C p pc (fun _ a _ b _ e => idD a b e)
        have sx' : (s X).card ≤ C.card := singles X C p pc (fun _ a _ b _ e => ix a b e)
        have sy' : (s Y).card ≤ C.card := singles Y C p pc (fun _ a _ b _ e => iy a b e)
        have := Nat.mul_le_mul_right (2*m+1+t) (show C.card ≤ 3 by omega)
        omega
      have tp : (p T).card = 4 := by
        have e : p T = C := filter_eq_self.mpr (fun K ck => (co K ck).2.1.2)
        rw [e,cc]
      have mid : ∀ K ∈ C, (p K).card = 3 := by
        intro K ck
        have e : p K = C.erase K := by
          ext L
          simp only [p,mem_filter,mem_erase]
          constructor
          · exact fun h => ⟨fun e => h.2 e.symm.subset,h.1⟩
          rintro ⟨n,cl⟩
          exact ⟨cl,fun kl => (co L cl).2.1.2 (maxC K ck L (co L cl).1
            ⟨kl,fun lk => n (Set.Subset.antisymm lk kl)⟩)⟩
        rw [e,card_erase_of_mem ck,cc]
      -- Two distinct singleton masks would join to a nonminimal row
      -- of weight at most two. Every such row is a coatom or the top.
      have sd : (s D).card ≤ 1 := by
        apply card_le_one.mpr
        intro A a B b
        obtain ⟨da,pa⟩ := mem_filter.mp a
        obtain ⟨db,pb⟩ := mem_filter.mp b
        have low : ∀ R ∈ D, ∀ L ∈ D, L ⊂ R → 3 ≤ (p R).card := by
          intro R dr L dl lr
          by_contra n
          obtain ⟨K,ck,nk⟩ : ∃ K ∈ C, K ∉ p R := by
            by_contra h
            have := card_le_card (show C ⊆ p R from fun K ck => by_contra fun nk => h ⟨K,ck,nk⟩)
            omega
          have rk : R ⊆ K := by_contra fun h => nk (mem_filter.mpr ⟨ck,h⟩)
          obtain ⟨dk,kt,_⟩ := co K ck
          have kr : K ⊆ R := by_contra fun h =>
            height ⟨L,dl,R,dr,K,dk,T,ht,lr,⟨rk,h⟩,kt⟩
          rw [Set.Subset.antisymm rk kr,mid K ck] at n
          omega
        have d := act A da B (mem_filter.mp db).1
        have w : (p (A ∪ B)).card ≤ 2 := by
          rw [join]
          exact le_trans (card_union_le _ _) (by omega)
        have u : A ∪ B ⊆ A := by_contra fun n =>
          Nat.not_le_of_gt (low _ d A da ⟨Set.subset_union_left,n⟩) w
        have v : A ∪ B ⊆ B := by_contra fun n =>
          Nat.not_le_of_gt (low _ d B db ⟨Set.subset_union_right,n⟩) w
        exact Set.Subset.antisymm (fun _ e => v (Or.inl e)) (fun _ e => u (Or.inr e))
      let P := (s X).image p
      let Q := (s Y).image p
      have px : P.card = (s X).card := card_image_iff.mpr
        (fun _ a _ b => ix (mem_filter.mp a).1 (mem_filter.mp b).1)
      have qy : Q.card = (s Y).card := card_image_iff.mpr
        (fun _ a _ b => iy (mem_filter.mp a).1 (mem_filter.mp b).1)
      have overlap : P ∩ Q ⊆ (s D).image p := by
        intro u hu
        obtain ⟨a,b⟩ := mem_inter.mp hu
        obtain ⟨A,ha,rfl⟩ := mem_image.mp a
        obtain ⟨B,hb,e⟩ := mem_image.mp b
        have eq : p (A ∪ B) = p A := by rw [join,e,union_idempotent]
        obtain ⟨xa,ca⟩ := mem_filter.mp ha
        exact mem_image.mpr ⟨_,mem_filter.mpr ⟨cross A xa B (mem_filter.mp hb).1,by rw [eq,ca]⟩,eq⟩
      have cover : P ∪ Q ⊆ C.image (fun K => ({K} : Finset (Set α))) := by
        intro u hu
        have aux : ∀ H : Finset (Set α), u ∈ (s H).image p → u ∈ C.image (fun K => ({K} : Finset (Set α))) := by
          intro H h
          obtain ⟨A,a,rfl⟩ := mem_image.mp h
          obtain ⟨K,e⟩ := card_eq_one.mp (mem_filter.mp a).2
          exact mem_image.mpr ⟨K,pc A (by rw [e]; exact mem_singleton_self _),e.symm⟩
        exact (mem_union.mp hu).elim (aux X) (aux Y)
      have few : (s F).card ≤ 10 := by
        have a := le_trans (card_le_card overlap) card_image_le
        have b := le_trans (card_le_card cover) card_image_le
        have := card_union_add_card_inter P Q
        omega
      obtain ⟨A,xa,pa⟩ := fullMask C X cc (by omega) (by
        intro L l M m'
        obtain ⟨fl,xl,yl⟩ := mem_filter.mp l
        obtain ⟨fm,_,ym⟩ := mem_filter.mp m'
        exact mem_filter.mpr ⟨hc L fl M fm,Or.inl xl,fun h => h.elim yl ym⟩) p (fun _ => rfl) ix
      obtain ⟨B,yb,pb⟩ := fullMask C Y cc (by omega) (by
        intro L l M m'
        obtain ⟨fl,xl,yl⟩ := mem_filter.mp l
        obtain ⟨fm,xm,_⟩ := mem_filter.mp m'
        exact mem_filter.mpr ⟨hc L fl M fm,fun h => h.elim xl xm,Or.inl yl⟩) p (fun _ => rfl) iy
      obtain ⟨L,nl',pl⟩ := fullMask C N cc (by omega) (by
        intro R r S s'
        obtain ⟨fr,xr,yr⟩ := mem_filter.mp r
        obtain ⟨fs,xs,ys⟩ := mem_filter.mp s'
        exact mem_filter.mpr ⟨hc R fr S fs,fun h => h.elim xr xs,fun h => h.elim yr ys⟩) p (fun _ => rfl) ni
      let U : Finset (Set α) := {A,B,L,T}
      have cu : U.card = 4 := by
        have al : A ≠ L := fun e => (mem_filter.mp nl').2.1 (e ▸ (mem_filter.mp xa).2.1)
        have bl : B ≠ L := fun e => (mem_filter.mp nl').2.2 (e ▸ (mem_filter.mp yb).2.2)
        have lt' : L ≠ T := fun e => (mem_filter.mp nl').2.1 (e.symm ▸ (mem_filter.mp ht).2.1)
        have ab : A ≠ B := fun e => (mem_filter.mp yb).2.1 (e ▸ (mem_filter.mp xa).2.1)
        have at' : A ≠ T := fun e => (mem_filter.mp xa).2.2 (e.symm ▸ (mem_filter.mp ht).2.2)
        have bt : B ≠ T := fun e => (mem_filter.mp yb).2.1 (e.symm ▸ (mem_filter.mp ht).2.1)
        simp [U,ab,at',bt,al,bl,lt']
      have uf : ∀ R ∈ U, R ∈ F ∧ (p R).card = 4 := by
        intro R r
        simp only [U,mem_insert,mem_singleton] at r
        rcases r with rfl|rfl|rfl|rfl
        · exact ⟨(mem_filter.mp xa).1,pa⟩
        · exact ⟨(mem_filter.mp yb).1,pb⟩
        · exact ⟨(mem_filter.mp nl').1,pl⟩
        exact ⟨(mem_filter.mp ht).1,tp⟩
      have high : U ⊆ F.filter fun R => 4 ≤ (p R).card :=
        fun R r => mem_filter.mpr ⟨(uf R r).1,(uf R r).2.ge⟩
      have high' : U ∪ C ⊆ F.filter fun R => 3 ≤ (p R).card := by
        intro R r
        rcases mem_union.mp r with u|c
        · exact mem_filter.mpr ⟨(uf R u).1,by rw [(uf R u).2]; decide⟩
        exact mem_filter.mpr ⟨(mem_filter.mp (co R c).1).1,(mid R c).ge⟩
      have dis : Disjoint U C := disjoint_left.mpr fun R u c =>
        (by have := (uf R u).2; have := mid R c; omega)
      have hi := card_le_card high'
      rw [card_union_of_disjoint dis,cu,cc] at hi
      have h := card_le_card high
      rw [cu] at h
      rw [cc] at bd
      omega
    by_cases more : 4 ≤ E.card
    · exact h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height branch pairs forks more obstruction
    have ce : E.card = 3 := by omega
    refine h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height branch pairs forks ce ?_ obstruction
    intro J dj below B db
    by_contra bj
    have jt : J ⊂ T := ⟨top J dj,fun h => bj (fun _ a => h (top B db a))⟩
    have strict : ∀ W ∈ E, W ⊂ J := by
      intro W ew
      refine ⟨below W ew,?_⟩
      intro jw
      have le : E ⊆ ({W} : Finset (Set α)) := by
        intro R er
        exact mem_singleton.mpr ((mem_filter.mp ew).2 R (mem_filter.mp er).1
          (fun _ e => jw (below R er e)))
      have h := card_le_card le
      rw [card_singleton] at h
      omega
    have step : ∀ W ∈ E, ∀ R ∈ D, W ⊂ R → R ⊆ J → R = J := by
      intro W ew R dr wr rj
      exact Set.Subset.antisymm rj (by_contra fun n => height
        ⟨W,(mem_filter.mp ew).1,R,dr,J,dj,T,ht,wr,⟨rj,n⟩,jt⟩)
    let f := fun A : Set α => E.filter fun W => ¬ A ⊆ W
    have reflect : ∀ A ∈ F, A ⊆ J → ∀ B ∈ F, B ⊆ J → f A = f B →
        (D.filter fun R => B ⊆ R) ⊆ (D.filter fun R => A ⊆ R) := by
      intro A fa aj B fb bj e R hr
      obtain ⟨dr,br⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨dr,?_⟩
      obtain ⟨L,dl,lr,ml⟩ := descend D R dr
      have el : L ∈ E := mem_filter.mpr ⟨dl,ml⟩
      by_cases bl : B ⊆ L
      · have al : A ⊆ L := by
          by_contra n
          have h : L ∈ f A := mem_filter.mpr ⟨el,n⟩
          rw [e] at h
          exact (mem_filter.mp h).2 bl
        exact fun _ a => lr (al a)
      by_cases al : A ⊆ L
      · exact fun _ a => lr (al a)
      have u := step L el _ (act L dl B fb)
        ⟨Set.subset_union_left,fun h => bl (fun _ a => h (Or.inr a))⟩
        (Set.union_subset_iff.mpr ⟨below L el,bj⟩)
      have jr : J ⊆ R := by rw [← u]; exact Set.union_subset_iff.mpr ⟨lr,br⟩
      exact fun _ a => jr (aj a)
    have cap : ∀ W ∈ E, (hits F W).card ≤ 10 := by
      intro W ew
      let G := (E.erase W).powerset
      have cg : G.card = 4 := by
        unfold G
        rw [card_powerset,card_erase_of_mem ew,ce]
        decide
      have maps : ∀ A : Set α, A ⊆ W → f A ∈ G := by
        intro A aw
        apply mem_powerset.mpr
        intro R hr
        obtain ⟨er,n⟩ := mem_filter.mp hr
        exact mem_erase.mpr ⟨fun e => n (e.symm ▸ aw),er⟩
      have lift : ∀ S : Finset (Set α), S ⊆ F →
          (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
          ((hits S W).image f).card = (hits S W).card := by
        intro S sf r
        apply card_image_iff.mpr
        intro A ha B hb e
        obtain ⟨sa,aw⟩ := mem_filter.mp ha
        obtain ⟨sb,bw⟩ := mem_filter.mp hb
        have aj : A ⊆ J := fun _ a => below W ew (aw a)
        have bj : B ⊆ J := fun _ b => below W ew (bw b)
        exact Set.Subset.antisymm (r A sa B sb (reflect A (sf sa) aj B (sf sb) bj e))
          (r B sb A sa (reflect B (sf sb) bj A (sf sa) aj e.symm))
      let U := (hits X W).image f
      let Z := (hits Y W).image f
      have cu : U.card = (hits X W).card := lift X (filter_subset _ _) sx
      have cz : Z.card = (hits Y W).card := lift Y (filter_subset _ _) sy
      have sub : U ∪ Z ⊆ G := by
        intro p hp
        rcases mem_union.mp hp with h|h
        · obtain ⟨A,a,rfl⟩ := mem_image.mp h
          exact maps A (mem_filter.mp a).2
        obtain ⟨A,a,rfl⟩ := mem_image.mp h
        exact maps A (mem_filter.mp a).2
      have ov : U ∩ Z ⊆ ({f W} : Finset (Finset (Set α))) := by
        intro p hp
        obtain ⟨u,z⟩ := mem_inter.mp hp
        obtain ⟨A,a,rfl⟩ := mem_image.mp u
        obtain ⟨B,b,e⟩ := mem_image.mp z
        obtain ⟨xa,aw⟩ := mem_filter.mp a
        obtain ⟨yb,bw⟩ := mem_filter.mp b
        obtain ⟨fa,xA,_⟩ := mem_filter.mp xa
        obtain ⟨fb,_,yB⟩ := mem_filter.mp yb
        have d : A ∪ B ∈ D := mem_filter.mpr ⟨hc A fa B fb,Or.inl xA,Or.inr yB⟩
        have join := (mem_filter.mp ew).2 _ d (Set.union_subset_iff.mpr ⟨aw,bw⟩)
        apply mem_singleton.mpr
        ext L
        simp only [f,mem_filter]
        refine ⟨fun h => ⟨h.1,fun wl => h.2 (fun _ a => wl (aw a))⟩,?_⟩
        rintro ⟨el,wl⟩
        refine ⟨el,?_⟩
        intro al
        have bl : B ⊆ L := by
          by_contra n
          have h : L ∈ f B := mem_filter.mpr ⟨el,n⟩
          rw [e] at h
          exact (mem_filter.mp h).2 al
        exact wl (by rw [← join]; exact Set.union_subset_iff.mpr ⟨al,bl⟩)
      have bn : (hits N W).card ≤ 4 := by
        rw [← cg]
        apply card_le_card_of_injOn f
        · exact fun A ha => maps A (mem_filter.mp ha).2
        have le : ∀ A ∈ hits N W, ∀ B ∈ hits N W, f A = f B → A ⊆ B := by
          intro A ha B hb e z za
          obtain ⟨na,aw⟩ := mem_filter.mp ha
          obtain ⟨nb,bw⟩ := mem_filter.mp hb
          by_contra n
          apply offCore A na z za
          intro R dr
          have h := reflect A (mem_filter.mp na).1 (fun _ a => below W ew (aw a))
            B (mem_filter.mp nb).1 (fun _ b => below W ew (bw b)) e
          have q := h (mem_filter.mpr ⟨act R dr B (mem_filter.mp nb).1,Set.subset_union_right⟩)
          exact ((mem_filter.mp q).2 za).resolve_right n
        exact fun A ha B hb e => Set.Subset.antisymm (le A ha B hb e) (le B hb A ha e.symm)
      have bd : (hits D W).card ≤ 1 := card_le_one.mpr fun A a B b =>
        ((mem_filter.mp ew).2 A (mem_filter.mp a).1 (mem_filter.mp a).2).trans
          ((mem_filter.mp ew).2 B (mem_filter.mp b).1 (mem_filter.mp b).2).symm
      have inside : (hits F W).card = (hits D W).card + (hits X W).card +
          ((hits Y W).card + (hits N W).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F W)
      have := card_union_add_card_inter U Z
      have := card_le_card sub
      have a := card_le_card ov
      rw [card_singleton] at a
      omega
    have freq : ∀ K ∈ D, ∀ z : α, z ∉ K → (∀ R ∈ D, K ⊂ R → z ∈ R) →
        2*m+2+t ≤ (hits F K).card := by
      intro K dk z zk sep
      have low := rare z (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.1))
        (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.2))
      have out : F.filter (fun A => ¬ A ⊆ K) ⊆ F.filter fun A => z ∈ A := by
        intro A ha
        obtain ⟨fa,ak⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨fa,(sep _ (act K dk A fa)
          ⟨Set.subset_union_left,fun h => ak (fun _ a => h (Or.inr a))⟩).resolve_left zk⟩
      have := card_le_card out
      have all := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ K)
      change (hits F K).card + _ = F.card at all
      omega
    have avoid : ∀ W ∈ E, ∀ z ∈ J, z ∉ W → ∃ K ∈ D, W ⊂ K ∧ K ⊂ T ∧ ¬ K ⊆ J ∧ z ∉ K := by
      intro W ew z zj zw
      by_contra n
      have h := freq W (mem_filter.mp ew).1 z zw (by
        intro K dk wk
        by_contra zk
        exact n ⟨K,dk,wk,⟨top K dk,fun tk => zk (tk (jt.1 zj))⟩,
          fun kj => zk ((step W ew K dk wk kj).symm.subset zj),zk⟩)
      have := cap W ew
      omega
    have ex : ∀ W ∈ E, ∃ K ∈ D, W ⊂ K ∧ K ⊂ T ∧ ¬ K ⊆ J := by
      intro W ew
      obtain ⟨z,zj,zw⟩ := Set.not_subset.mp (strict W ew).2
      obtain ⟨K,dk,wk,kt,kj,_⟩ := avoid W ew z zj zw
      exact ⟨K,dk,wk,kt,kj⟩
    choose! g hg using ex
    have uniqueMin : ∀ W ∈ E, ∀ K ∈ D, W ⊂ K → K ⊂ T → (¬ K ⊆ J) → ∀ V ∈ E, V ⊆ K → V = W := by
      intro W ew K dk wk kt kj V ev vk
      by_contra ne
      have wv : W ⊂ W ∪ V := ⟨Set.subset_union_left,fun h => ne
        ((mem_filter.mp ew).2 V (mem_filter.mp ev).1 (fun _ e => h (Or.inr e)))⟩
      have e := step W ew _ (act W (mem_filter.mp ew).1 V (mem_filter.mp (mem_filter.mp ev).1).1)
        wv (Set.union_subset_iff.mpr ⟨below W ew,below V ev⟩)
      have jk : J ⊆ K := by rw [← e]; exact Set.union_subset_iff.mpr ⟨wk.1,vk⟩
      exact height ⟨W,(mem_filter.mp ew).1,J,dj,K,dk,T,ht,strict W ew,⟨jk,kj⟩,kt⟩
    let S := insert T (insert J (E ∪ E.image g))
    have sd : S ⊆ D := by
      apply insert_subset ht
      apply insert_subset dj
      apply union_subset (filter_subset _ _)
      intro K hk
      obtain ⟨W,ew,rfl⟩ := mem_image.mp hk
      exact (hg W ew).1
    have sz : S.card = 8 := by
      have inj : Set.InjOn g (↑E : Set (Set α)) := by
        intro W ew V ev e
        obtain ⟨dk,wk,kt,kj⟩ := hg V ev
        exact uniqueMin V ev _ dk wk kt kj W ew (by rw [← e]; exact (hg W ew).2.1.1)
      have dis : Disjoint E (E.image g) := by
        apply disjoint_left.mpr
        intro K ek h
        obtain ⟨W,ew,rfl⟩ := mem_image.mp h
        exact (hg W ew).2.2.2 (below _ ek)
      have jn : J ∉ E ∪ E.image g := by
        intro h
        rcases mem_union.mp h with ej|g'
        · exact (strict J ej).2 Set.Subset.rfl
        obtain ⟨W,ew,e⟩ := mem_image.mp g'
        exact (hg W ew).2.2.2 e.subset
      have tn : T ∉ insert J (E ∪ E.image g) := by
        intro h
        rcases mem_insert.mp h with e|u
        · exact jt.2 e.subset
        rcases mem_union.mp u with et|g'
        · exact jt.2 (below _ et)
        obtain ⟨W,ew,e⟩ := mem_image.mp g'
        exact (hg W ew).2.2.1.2 e.symm.subset
      unfold S
      rw [card_insert_of_notMem tn,card_insert_of_notMem jn,card_union_of_disjoint dis,card_image_iff.mpr inj,ce]
    have full : D = S := by
      by_contra n
      obtain ⟨L,dl,ls⟩ : ∃ L ∈ D, L ∉ S := by
        by_contra no
        exact n (Subset.antisymm (fun L hl => by_contra fun h => no ⟨L,hl,h⟩) sd)
      have high := card_lt_card (show S ⊂ D from ⟨sd,fun h => ls (h dl)⟩)
      obtain ⟨W,dw,wl,mw⟩ := descend D L dl
      have ew : W ∈ E := mem_filter.mpr ⟨dw,mw⟩
      have lt : L ⊂ T := ⟨top L dl,fun h => ls (mem_insert.mpr (Or.inl (Set.Subset.antisymm (top L dl) h)))⟩
      have wls : W ⊂ L := ⟨wl,fun h => ls (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
        (mem_union.mpr (Or.inl ((Set.Subset.antisymm wl h) ▸ ew)))))))⟩
      have lj : L ≠ J := fun e => ls (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl e))))
      have lg : L ≠ g W := fun e => ls (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
        (mem_union.mpr (Or.inr (mem_image.mpr ⟨W,ew,e.symm⟩)))))))
      obtain ⟨dk,wk,kt,kj⟩ := hg W ew
      have rich : ∀ K ∈ D, W ⊂ K → K ⊂ T → 2*m+2+t ≤ (hits F K).card := by
        intro K h a b
        obtain ⟨z,zt,zk⟩ := Set.not_subset.mp b.2
        exact freq K h z zk (fun R dr kr => (by_contra fun rz =>
          height ⟨W,dw,K,h,R,dr,T,ht,a,kr,top R dr,fun tr => rz (tr zt)⟩))
      have meet : ∀ K ∈ D, W ⊂ K → K ⊂ T → ∀ R ∈ D, W ⊂ R → R ⊂ T → K ≠ R →
          hits F K ∩ hits F R ⊆ hits F W := by
        intro K h a b R d c e ne A ha
        obtain ⟨p,q⟩ := mem_inter.mp ha
        obtain ⟨fa,ak⟩ := mem_filter.mp p
        refine mem_filter.mpr ⟨fa,?_⟩
        by_contra aw
        have wa : W ⊂ W ∪ A := ⟨Set.subset_union_left,fun k => aw (fun _ i => k (Or.inr i))⟩
        have mid : ∀ H ∈ D, W ⊂ H → H ⊂ T → A ⊆ H → W ∪ A = H := by
          intro H dh wh ht' ah
          have sub := Set.union_subset_iff.mpr ⟨wh.1,ah⟩
          exact Set.Subset.antisymm sub (by_contra fun k => height
            ⟨W,dw,_,act W dw A fa,H,dh,T,ht,wa,⟨sub,k⟩,ht'⟩)
        exact ne ((mid K h a b ak).symm.trans (mid R d c e (mem_filter.mp q).2))
      have a := rich L dl wls lt
      have b := rich _ dk wk kt
      have c := rich J dj (strict W ew) jt
      have s : (hits F L ∪ hits F (g W)) ∩ hits F J ⊆ hits F W := by
        intro A ha
        obtain ⟨u,v⟩ := mem_inter.mp ha
        rcases mem_union.mp u with x|x
        · exact meet L dl wls lt J dj (strict W ew) jt lj (mem_inter.mpr ⟨x,v⟩)
        exact meet _ dk wk kt J dj (strict W ew) jt (fun e => kj e.subset) (mem_inter.mpr ⟨x,v⟩)
      have all : hits F L ∪ hits F (g W) ∪ hits F J ⊆ F :=
        union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have := cap W ew
      have := card_le_card all
      have := card_le_card s
      have := card_le_card (meet L dl wls lt _ dk wk kt lg)
      have := card_union_add_card_inter (hits F L) (hits F (g W))
      have := card_union_add_card_inter (hits F L ∪ hits F (g W)) (hits F J)
      omega
    have cut : ∀ W ∈ E, g W ∩ J = W := by
      intro W ew
      obtain ⟨dk,wk,kt,kj⟩ := hg W ew
      have only : ∀ R ∈ D, W ⊂ R → ¬ R ⊆ J → R = T ∨ R = g W := by
        intro R dr wr rj
        have h : R ∈ S := full ▸ dr
        rcases mem_insert.mp h with e|h
        · exact Or.inl e
        rcases mem_insert.mp h with e|h
        · exact False.elim (rj e.subset)
        rcases mem_union.mp h with er|h
        · exact False.elim (rj (below R er))
        obtain ⟨V,ev,rfl⟩ := mem_image.mp h
        have e := uniqueMin V ev _ (hg V ev).1 (hg V ev).2.1 (hg V ev).2.2.1 (hg V ev).2.2.2 W ew wr.1
        exact Or.inr (congrArg g e.symm)
      refine Set.Subset.antisymm ?_ (fun _ h => ⟨wk.1 h,below W ew h⟩)
      rintro z ⟨zk,zj⟩
      by_contra zw
      obtain ⟨R,dr,wr,rt,rj,zr⟩ := avoid W ew z zj zw
      have e := (only R dr wr rj).resolve_left (fun e => rt.2 e.symm.subset)
      exact zr (e.symm.subset zk)
    let C := insert J (E.image g)
    have cc : C.card = 4 := by
      have i : Set.InjOn g (↑E : Set (Set α)) := by
        intro W ew V ev e
        obtain ⟨dk,wk,kt,kj⟩ := hg V ev
        exact uniqueMin V ev _ dk wk kt kj W ew (by rw [← e]; exact (hg W ew).2.1.1)
      have n : J ∉ E.image g := by
        intro h
        obtain ⟨W,ew,e⟩ := mem_image.mp h
        exact (hg W ew).2.2.2 e.subset
      unfold C
      rw [card_insert_of_notMem n,card_image_iff.mpr i,ce]
    have co : ∀ K ∈ C, K ∈ D ∧ K ⊂ T ∧ ∃ W ∈ D, W ⊂ K := by
      intro K ck
      rcases mem_insert.mp ck with e|h
      · obtain ⟨W,ew⟩ := card_pos.mp (show 0 < E.card by omega)
        rw [e]
        exact ⟨dj,jt,W,(mem_filter.mp ew).1,strict W ew⟩
      obtain ⟨W,ew,rfl⟩ := mem_image.mp h
      obtain ⟨dk,wk,kt,_⟩ := hg W ew
      exact ⟨dk,kt,W,(mem_filter.mp ew).1,wk⟩
    have sub : C ⊆ D \ E := by
      intro K ck
      obtain ⟨dk,_,W,dw,wk⟩ := co K ck
      exact mem_sdiff.mpr ⟨dk,fun e => wk.2 ((mem_filter.mp e).2 W dw wk.1).symm.subset⟩
    obtain ⟨A,da,B,db,ne,e⟩ := obstruction C sub cc.le
    have le : ∀ L ∈ D, ∀ M ∈ D, (∀ K ∈ C, L ⊆ K → M ⊆ K) → M ⊆ L := by
      intro L dl M dm low
      have h : L ∈ S := full ▸ dl
      rcases mem_insert.mp h with a|h
      · rw [a]; exact top M dm
      rcases mem_insert.mp h with a|h
      · exact low L (mem_insert.mpr (Or.inl a)) Set.Subset.rfl
      rcases mem_union.mp h with el|g'
      · have a := low J (mem_insert_self _ _) (below L el)
        have b := low (g L) (mem_insert.mpr (Or.inr (mem_image_of_mem g el))) (hg L el).2.1.1
        exact fun _ x => (cut L el).subset ⟨b x,a x⟩
      exact low L (mem_insert.mpr (Or.inr g')) Set.Subset.rfl
    exact ne (Set.Subset.antisymm (le B db A da (fun K ck => (e K ck).mpr))
      (le A da B db (fun K ck => (e K ck).mp)))
  obtain ⟨W,dw,_,mw⟩ := descend D T ht
  obtain ⟨H,dh,wh⟩ : ∃ H ∈ D, ¬ W ⊆ H := by
    by_contra n
    exact nl W dw (fun R dr => by_contra fun h => n ⟨R,dr,h⟩)
  obtain ⟨V,dv,vh,mv⟩ := descend D H dh
  have wv : ¬ W ⊆ V := fun h => wh (fun _ e => vh (h e))
  have ne : W ≠ V := fun e => wv (by rw [e])
  have vw : ¬ V ⊆ W := fun h => ne (mw V dv h).symm
  have ew : W ∈ E := mem_filter.mpr ⟨dw,mw⟩
  have ev : V ∈ E := mem_filter.mpr ⟨dv,mv⟩
  have eq : E = {W,V} := (eq_of_subset_of_card_le
    (insert_subset ew (singleton_subset_iff.mpr ev)) (by rw [card_pair ne]; omega)).symm
  have cov : ∀ R ∈ D, W ⊆ R ∨ V ⊆ R := by
    intro R dr
    obtain ⟨L,dl,lr,ml⟩ := descend D R dr
    have el : L ∈ E := mem_filter.mpr ⟨dl,ml⟩
    rw [eq,mem_insert,mem_singleton] at el
    rcases el with rfl|rfl
    · exact Or.inl lr
    exact Or.inr lr
  let up := fun L : Set α => D.filter fun R => L ⊆ R
  obtain ⟨W,V,dw,dv,wv,vw,ew,ev,ne,eq,cov,order⟩ :
      ∃ W V, W ∈ D ∧ V ∈ D ∧ ¬ W ⊆ V ∧ ¬ V ⊆ W ∧ W ∈ E ∧ V ∈ E ∧
        W ≠ V ∧ E = {W,V} ∧ (∀ R ∈ D, W ⊆ R ∨ V ⊆ R) ∧ (up V).card ≤ (up W).card := by
    rcases le_total (up V).card (up W).card with h|h
    · exact ⟨W,V,dw,dv,wv,vw,ew,ev,ne,eq,cov,h⟩
    exact ⟨V,W,dv,dw,vw,wv,ev,ew,ne.symm,eq.trans (pair_comm W V),fun R dr => (cov R dr).symm,h⟩
  have closedN : ∀ A ∈ N, ∀ B ∈ N, A ∪ B ∈ N := by
    intro A ha B hb
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp ha
    obtain ⟨fb,xb,yb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc A fa B fb,fun h => h.elim xa xb,fun h => h.elim ya yb⟩
  have side : ∀ W ∈ E, ∀ V ∈ E, (¬ W ⊆ V) → (¬ V ⊆ W) →
      (∀ R ∈ D, W ⊆ R ∨ V ⊆ R) → ((up V).card ≤ (up W).card ∨ (up V).card ≤ 4) →
      (up W).card ≤ 4 ∧ (up W).card + (up V).card = m + 1 ∧
      Set.InjOn (fun A => (W ∪ A,V ∪ A)) (↑N : Set (Set α)) ∧
      ((up V).card ≤ 4 → (up W).card = 4 ∧ 3 ≤ (hits N W).card) := by
    intro W ew V ev wv vw cov order
    obtain ⟨dw,mw⟩ := mem_filter.mp ew
    have dv := (mem_filter.mp ev).1
    let J := W ∪ V
    have dj : J ∈ D := act W dw V (mem_filter.mp dv).1
    have wj : W ⊆ J := Set.subset_union_left
    have vj : V ⊆ J := Set.subset_union_right
    let f := fun A : Set α => (W ∪ A,V ∪ A)
    have refl : ∀ A B : Set α, f A = f B →
        (D.filter fun R => B ⊆ R) ⊆ (D.filter fun R => A ⊆ R) := by
      intro A B e R hr
      obtain ⟨dr,br⟩ := mem_filter.mp hr
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      refine mem_filter.mpr ⟨dr,?_⟩
      rcases cov R dr with wr|vr
      · have h : W ∪ A ⊆ R := by rw [e₁]; exact Set.union_subset_iff.mpr ⟨wr,br⟩
        exact fun _ a => h (Or.inr a)
      have h : V ∪ A ⊆ R := by rw [e₂]; exact Set.union_subset_iff.mpr ⟨vr,br⟩
      exact fun _ a => h (Or.inr a)
    have core : ∀ A : Set α, f A = (W,V) → ∀ R ∈ D, A ⊆ R := by
      intro A e R dr
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      rcases cov R dr with wr|vr
      · exact fun _ a => wr ((show W ∪ A ⊆ W from e₁.subset) (Or.inr a))
      exact fun _ a => vr ((show V ∪ A ⊆ V from e₂.subset) (Or.inr a))
    have inj : ∀ S : Finset (Set α),
        (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
        Set.InjOn f (↑S : Set (Set α)) := by
      intro S r A ha B hb e
      exact Set.Subset.antisymm (r A ha B hb (refl A B e)) (r B hb A ha (refl B A e.symm))
    have joinInj : ∀ S : Finset (Set α), Set.InjOn f (↑S : Set (Set α)) →
        ∀ A : Set α, f A = (W,V) → Set.InjOn (fun B => A ∪ B) (↑S : Set (Set α)) := by
      intro S i A e B hb C hc' u
      change A ∪ B = A ∪ C at u
      apply i hb hc'
      have aux : ∀ L ∈ D, L ∪ B = L ∪ C := by
        intro L dl
        have la := Set.Subset.antisymm (Set.union_subset_iff.mpr ⟨Set.Subset.rfl,core A e L dl⟩)
          Set.subset_union_left
        calc
          L ∪ B = (L ∪ A) ∪ B := by rw [la]
          _ = L ∪ C := by rw [Set.union_assoc,u,← Set.union_assoc,la]
      exact Prod.ext (aux W dw) (aux V dv)
    have off : ∀ A ∈ N, ∀ z ∈ A, ¬ (z ∈ W ∧ z ∈ V) := by
      intro A na z za both
      apply offCore A na z za
      intro C dc
      exact (cov C dc).elim (fun w => w both.1) (fun v => v both.2)
    have ni : Set.InjOn f (↑N : Set (Set α)) := by
      have sub : ∀ A ∈ N, ∀ B : Set α, f A = f B → A ⊆ B := by
        intro A na B e z za
        obtain ⟨a,b⟩ := Prod.mk.inj e
        by_contra n
        exact off A na z za ⟨(show z ∈ W ∪ B from a.subset (Or.inr za)).resolve_right n,
          (show z ∈ V ∪ B from b.subset (Or.inr za)).resolve_right n⟩
      intro A ha B hb e
      exact Set.Subset.antisymm (sub A ha B e) (sub B hb A e.symm)
    have tj : T ⊆ J := by
      by_contra n
      have jt : J ⊂ T := ⟨top J dj,n⟩
      have size := six D W V J T dw dv dj ht wv vw wj vj jt top cov width
      have edge : ∀ L ∈ D, L ⊆ J → ∀ A ∈ F, A ⊆ J → L ∪ A = L ∨ L ∪ A = J := by
        intro L dl lj A fa aj
        by_cases al : L ∪ A ⊆ L
        · exact Or.inl (Set.Subset.antisymm al Set.subset_union_left)
        have sub := Set.union_subset_iff.mpr ⟨lj,aj⟩
        exact Or.inr (Set.Subset.antisymm sub (by_contra fun n => height
          ⟨L,dl,_,act L dl A fa,J,dj,T,ht,⟨Set.subset_union_left,al⟩,⟨sub,n⟩,jt⟩))
      let P := ({W,J} : Finset (Set α)) ×ˢ ({V,J} : Finset (Set α))
      have cp : P.card = 4 := by
        unfold P
        rw [card_product,card_pair (show W ≠ J from fun e => vw (e.symm ▸ vj)),
          card_pair (show V ≠ J from fun e => wv (e.symm ▸ wj))]
      have maps : ∀ A ∈ F, A ⊆ J → f A ∈ P := by
        intro A fa aj
        simp only [P,f,mem_product,mem_insert,mem_singleton]
        exact ⟨edge W dw wj A fa aj,edge V dv vj A fa aj⟩
      have three : ∀ S : Finset (Set α), S ⊆ F → Set.InjOn f (↑S : Set (Set α)) →
          (∀ A ∈ S, f A ≠ (W,V)) → (S.filter fun A => A ⊆ J).card ≤ 3 := by
        intro S sf i no
        have mem : (W,V) ∈ P := by simp [P]
        have := card_erase_add_one mem
        refine le_trans (b := (P.erase (W,V)).card) ?_ (by omega)
        apply card_le_card_of_injOn f
        · intro A ha
          obtain ⟨sa,aj⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨no A sa,maps A (sf sa) aj⟩
        exact fun _ ha _ hb => i (mem_filter.mp ha).1 (mem_filter.mp hb).1
      have bx := three X (filter_subset _ _) (inj X sx) (fun A ha e => left A ha (joinInj Y (inj Y sy) A e))
      have by' := three Y (filter_subset _ _) (inj Y sy) (fun A ha e => right A ha (by
        intro B hb C hc' u
        change B ∪ A = C ∪ A at u
        rw [Set.union_comm B,Set.union_comm C] at u
        exact joinInj X (inj X sx) A e hb hc' u))
      have bd := three D (filter_subset _ _) (inj D (by
        intro L dl M dm h
        exact (mem_filter.mp (h (mem_filter.mpr ⟨dm,Set.Subset.rfl⟩))).2))
        (fun A da e => nl A da (core A e))
      have bn : (N.filter fun A => A ⊆ J).card ≤ 4 := by
        rw [← cp]
        apply card_le_card_of_injOn f
        · intro A ha
          exact maps A (mem_filter.mp (mem_filter.mp ha).1).1 (mem_filter.mp ha).2
        exact fun _ ha _ hb => ni (mem_filter.mp ha).1 (mem_filter.mp hb).1
      obtain ⟨z,zt,zj⟩ := Set.not_subset.mp jt.2
      have low := rare z (fun e => zj (e.symm ▸ wj (mem_filter.mp dw).2.1))
        (fun e => zj (e.symm ▸ wj (mem_filter.mp dw).2.2))
      have out : F.filter (fun A => ¬ A ⊆ J) ⊆ F.filter fun A => z ∈ A := by
        intro A ha
        obtain ⟨fa,aj⟩ := mem_filter.mp ha
        have d := act J dj A fa
        have tj : T ⊆ J ∪ A := by_contra fun n => height
          ⟨W,dw,J,dj,_,d,T,ht,⟨wj,fun h => vw (fun _ e => h (vj e))⟩,
            ⟨Set.subset_union_left,fun h => aj (fun _ e => h (Or.inr e))⟩,top _ d,n⟩
        exact mem_filter.mpr ⟨fa,(tj zt).resolve_left zj⟩
      have inside := split (F.filter fun A => A ⊆ J)
      simp only [filter_filter] at inside
      simp only [N,D,X,Y,filter_filter,and_comm,and_assoc] at inside bn bx by' bd
      have := card_le_card out
      have := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ J)
      omega
    let P := up W
    let Q := up V
    have cover : P ∪ Q = D := by
      ext R
      simp only [P,Q,up,mem_union,mem_filter]
      exact ⟨fun h => h.elim And.left And.left,fun h => (cov R h).elim
        (fun w => Or.inl ⟨h,w⟩) (fun v => Or.inr ⟨h,v⟩)⟩
    have common : P ∩ Q = {T} := by
      ext R
      rw [mem_inter,mem_singleton]
      constructor
      · rintro ⟨hp,hq⟩
        have jr : J ⊆ R := Set.union_subset_iff.mpr ⟨(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩
        exact Set.Subset.antisymm (top R (mem_filter.mp hp).1) (fun _ e => jr (tj e))
      rintro rfl
      exact ⟨mem_filter.mpr ⟨ht,top W dw⟩,mem_filter.mpr ⟨ht,top V dv⟩⟩
    have sum := card_union_add_card_inter P Q
    rw [cover,common,card_singleton,cd] at sum
    change Q.card ≤ P.card ∨ Q.card ≤ 4 at order
    let I := (P.erase W).erase T
    have pw : W ∈ P := mem_filter.mpr ⟨dw,Set.Subset.rfl⟩
    have pt : T ∈ P.erase W := mem_erase.mpr ⟨fun e => vw (e ▸ top V dv),mem_filter.mpr ⟨ht,top W dw⟩⟩
    have ci : I.card + 2 = P.card := by
      unfold I
      have := card_erase_add_one pw
      have := card_erase_add_one pt
      omega
    have mid : ∀ K ∈ I, K ∈ D ∧ W ⊂ K ∧ K ⊂ T ∧ ¬ V ⊆ K := by
      intro K hk
      obtain ⟨nt,h⟩ := mem_erase.mp hk
      obtain ⟨nw,p⟩ := mem_erase.mp h
      obtain ⟨dk,wk⟩ := mem_filter.mp p
      have kt : K ⊂ T := ⟨top K dk,fun tk => nt (Set.Subset.antisymm (top K dk) tk)⟩
      exact ⟨dk,⟨wk,fun kw => nw (Set.Subset.antisymm kw wk)⟩,kt,
        fun vk => kt.2 (fun _ e => (Set.union_subset_iff.mpr ⟨wk,vk⟩) (tj e))⟩
    have interval : ∀ K ∈ I, ∀ R ∈ D, R ⊆ K → R = W ∨ R = K := by
      intro K hk R dr rk
      obtain ⟨dk,wk,kt,vk⟩ := mid K hk
      have wr := (cov R dr).resolve_right (fun vr => vk (fun _ e => rk (vr e)))
      by_cases rw' : R ⊆ W
      · exact Or.inl (Set.Subset.antisymm rw' wr)
      exact Or.inr (Set.Subset.antisymm rk (by_contra fun kr =>
        height ⟨W,dw,R,dr,K,dk,T,ht,⟨wr,rw'⟩,⟨rk,kr⟩,kt⟩))
    have manyN : ∀ K ∈ I, 2*m + 2 + t ≤ 2*Q.card + 3 + (hits N K).card := by
      intro K hk
      obtain ⟨dk,wk,kt,vk⟩ := mid K hk
      have kn : W ≠ K := fun e => wk.2 (by rw [e])
      let L : Finset (Set α) := {W,K}
      have cl : L.card = 2 := card_pair kn
      have bd : (hits D K).card ≤ 2 := by
        rw [← cl]
        apply card_le_card
        intro R hr
        simpa only [L,mem_insert,mem_singleton] using interval K hk R (mem_filter.mp hr).1 (mem_filter.mp hr).2
      let U := (hits X K).image f
      let Z := (hits Y K).image f
      have cu : U.card = (hits X K).card := card_image_iff.mpr
        (fun _ a _ b => inj X sx (mem_filter.mp a).1 (mem_filter.mp b).1)
      have cz : Z.card = (hits Y K).card := card_image_iff.mpr
        (fun _ a _ b => inj Y sy (mem_filter.mp a).1 (mem_filter.mp b).1)
      have grid : ∀ A ∈ F, A ⊆ K → f A ∈ L ×ˢ Q := by
        intro A fa ak
        refine mem_product.mpr ⟨?_,mem_filter.mpr ⟨act V dv A fa,Set.subset_union_left⟩⟩
        exact mem_insert.mpr ((interval K hk _ (act W dw A fa)
          (Set.union_subset_iff.mpr ⟨wk.1,ak⟩)).imp_right mem_singleton.mpr)
      have uv : U ∪ Z ⊆ (L ×ˢ Q).erase (W,V) := by
        intro p hp
        rcases mem_union.mp hp with a|a
        · obtain ⟨A,ha,rfl⟩ := mem_image.mp a
          obtain ⟨xa,ak⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨fun e => left A xa (joinInj Y (inj Y sy) A e),grid A (mem_filter.mp xa).1 ak⟩
        obtain ⟨A,ha,rfl⟩ := mem_image.mp a
        obtain ⟨ya,ak⟩ := mem_filter.mp ha
        refine mem_erase.mpr ⟨?_,grid A (mem_filter.mp ya).1 ak⟩
        intro e
        apply right A ya
        intro B hb C hc' u
        change B ∪ A = C ∪ A at u
        rw [Set.union_comm B,Set.union_comm C] at u
        exact joinInj X (inj X sx) A e hb hc' u
      have ov : U ∩ Z ⊆ L ×ˢ ({T} : Finset (Set α)) := by
        intro p hp
        obtain ⟨u,z⟩ := mem_inter.mp hp
        obtain ⟨A,ha,rfl⟩ := mem_image.mp u
        obtain ⟨B,hb,e⟩ := mem_image.mp z
        obtain ⟨xa,ak⟩ := mem_filter.mp ha
        obtain ⟨yb,bk⟩ := mem_filter.mp hb
        obtain ⟨fa,xA,_⟩ := mem_filter.mp xa
        obtain ⟨fb,_,yB⟩ := mem_filter.mp yb
        have d : A ∪ B ∈ D := mem_filter.mpr ⟨hc A fa B fb,Or.inl xA,Or.inr yB⟩
        have w : W ⊆ A ∪ B := (cov _ d).resolve_right (fun h =>
          vk (fun _ he => (Set.union_subset_iff.mpr ⟨ak,bk⟩) (h he)))
        have ba : V ∪ B = V ∪ A := (Prod.mk.inj e).2
        refine mem_product.mpr ⟨(mem_product.mp (grid A fa ak)).1,mem_singleton.mpr ?_⟩
        apply Set.Subset.antisymm (top _ (act V dv A fa))
        intro a at'
        rcases tj at' with aw|av
        · rcases w aw with aa|ab
          · exact Or.inr aa
          exact ba.subset (Or.inr ab)
        exact Or.inl av
      have bxy : (hits X K).card + (hits Y K).card ≤ 2*Q.card + 1 := by
        have mem : (W,V) ∈ L ×ˢ Q := mem_product.mpr ⟨by simp [L],mem_filter.mpr ⟨dv,Set.Subset.rfl⟩⟩
        have a := card_erase_add_one mem
        have b := card_le_card ov
        rw [card_product,cl] at a
        rw [card_product,cl,card_singleton] at b
        have := card_le_card uv
        have := card_union_add_card_inter U Z
        omega
      obtain ⟨z,zt,zk⟩ := Set.not_subset.mp kt.2
      have low := rare z (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.1))
        (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.2))
      have out : F.filter (fun A => ¬ A ⊆ K) ⊆ F.filter fun A => z ∈ A := by
        intro A ha
        obtain ⟨fa,ak⟩ := mem_filter.mp ha
        have d := act K dk A fa
        have tk : T ⊆ K ∪ A := by_contra fun n => height
          ⟨W,dw,K,dk,_,d,T,ht,wk,⟨Set.subset_union_left,fun h => ak (fun _ e => h (Or.inr e))⟩,top _ d,n⟩
        exact mem_filter.mpr ⟨fa,(tk zt).resolve_left zk⟩
      have inside : (hits F K).card = (hits D K).card + (hits X K).card +
          ((hits Y K).card + (hits N K).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F K)
      have := card_le_card out
      have all := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ K)
      change (hits F K).card + _ = F.card at all
      omega
    have base : (hits N W).card ≤ Q.card := by
      apply card_le_card_of_injOn (fun A => V ∪ A)
      · intro A ha
        exact mem_filter.mpr ⟨act V dv A (mem_filter.mp (mem_filter.mp ha).1).1,Set.subset_union_left⟩
      intro A ha B hb e
      obtain ⟨na,aw⟩ := mem_filter.mp ha
      obtain ⟨nb,bw⟩ := mem_filter.mp hb
      apply ni na nb
      refine Prod.ext ?_ e
      change W ∪ A = W ∪ B
      exact Set.Subset.antisymm
        (Set.union_subset_iff.mpr ⟨Set.subset_union_left,fun _ a => Or.inl (aw a)⟩)
        (Set.union_subset_iff.mpr ⟨Set.subset_union_left,fun _ b => Or.inl (bw b)⟩)
    have meet : ∀ K ∈ I, ∀ L ∈ I, K ≠ L → hits N K ∩ hits N L ⊆ hits N W := by
      intro K hk L hl kl A ha
      obtain ⟨a,b⟩ := mem_inter.mp ha
      obtain ⟨na,ak⟩ := mem_filter.mp a
      have d := act W dw A (mem_filter.mp na).1
      have k := interval K hk _ d (Set.union_subset_iff.mpr ⟨(mid K hk).2.1.1,ak⟩)
      have l := interval L hl _ d (Set.union_subset_iff.mpr ⟨(mid L hl).2.1.1,(mem_filter.mp b).2⟩)
      have e : W ∪ A = W := by_contra fun h => kl ((k.resolve_left h).symm.trans (l.resolve_left h))
      exact mem_filter.mpr ⟨na,fun _ a => e.subset (Or.inr a)⟩
    have small : P.card ≤ 4 := by
      by_contra large
      obtain ⟨K,hk,L,hl,M,hm,kl,km,lm⟩ := two_lt_card.mp (show 2 < I.card by omega)
      have a := manyN K hk
      have b := manyN L hl
      have c := manyN M hm
      have sub : (hits N K ∪ hits N L) ∩ hits N M ⊆ hits N W := by
        intro A ha
        obtain ⟨u,v⟩ := mem_inter.mp ha
        rcases mem_union.mp u with x|x
        · exact meet K hk M hm km (mem_inter.mpr ⟨x,v⟩)
        exact meet L hl M hm lm (mem_inter.mpr ⟨x,v⟩)
      have all : hits N K ∪ hits N L ∪ hits N M ⊆ N :=
        union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have := card_le_card all
      have := card_le_card sub
      have := card_le_card (meet K hk L hl kl)
      have := card_union_add_card_inter (hits N K) (hits N L)
      have := card_union_add_card_inter (hits N K ∪ hits N L) (hits N M)
      omega
    refine ⟨small,sum.symm,ni,?_⟩
    intro q
    have two : 1 < I.card := by
      by_contra n
      have sep : ∃ z : α, z ∉ W ∧ ∀ R ∈ D, W ⊂ R → z ∈ R := by
        by_cases h : I.Nonempty
        · obtain ⟨K,hk⟩ := h
          obtain ⟨z,zk,zw⟩ := Set.not_subset.mp (mid K hk).2.1.2
          refine ⟨z,zw,?_⟩
          intro R dr wr
          by_cases rt : R = T
          · exact rt.symm ▸ (mid K hk).2.2.1.1 zk
          have ri : R ∈ I := mem_erase.mpr ⟨rt,mem_erase.mpr
            ⟨fun e => wr.2 e.subset,mem_filter.mpr ⟨dr,wr.1⟩⟩⟩
          exact (card_le_one.mp (by omega : I.card ≤ 1) K hk R ri).subset zk
        obtain ⟨z,zv,zw⟩ := Set.not_subset.mp vw
        refine ⟨z,zw,?_⟩
        intro R dr wr
        by_cases rt : R = T
        · exact rt.symm ▸ top V dv zv
        exact False.elim (h ⟨R,mem_erase.mpr ⟨rt,mem_erase.mpr
          ⟨fun e => wr.2 e.subset,mem_filter.mpr ⟨dr,wr.1⟩⟩⟩⟩)
      obtain ⟨z,zw,sep⟩ := sep
      have low := rare z (fun e => zw (e.symm ▸ (mem_filter.mp dw).2.1))
        (fun e => zw (e.symm ▸ (mem_filter.mp dw).2.2))
      have out : F.filter (fun A => ¬ A ⊆ W) ⊆ F.filter fun A => z ∈ A := by
        intro A ha
        obtain ⟨fa,aw⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨fa,(sep _ (act W dw A fa)
          ⟨Set.subset_union_left,fun h => aw (fun _ a => h (Or.inr a))⟩).resolve_left zw⟩
      have cap : ∀ S : Finset (Set α), S ⊆ F → Set.InjOn f (↑S : Set (Set α)) →
          (∀ A ∈ S, f A ≠ (W,V)) → (hits S W).card < Q.card := by
        intro S sf i no
        let G := ({W} : Finset (Set α)) ×ˢ Q
        have g : (W,V) ∈ G := mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨dv,Set.Subset.rfl⟩⟩
        have cg : G.card = Q.card := by simp [G]
        have := card_erase_add_one g
        refine lt_of_le_of_lt (b := (G.erase (W,V)).card) ?_ (by omega)
        apply card_le_card_of_injOn f
        · intro A ha
          obtain ⟨sa,aw⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨no A sa,mem_product.mpr ⟨mem_singleton.mpr
            (Set.Subset.antisymm (Set.union_subset_iff.mpr ⟨Set.Subset.rfl,aw⟩) Set.subset_union_left),
            mem_filter.mpr ⟨act V dv A (sf sa),Set.subset_union_left⟩⟩⟩
        exact fun _ ha _ hb => i (mem_filter.mp ha).1 (mem_filter.mp hb).1
      have bx := cap X (filter_subset _ _) (inj X sx) (fun A ha e => left A ha (joinInj Y (inj Y sy) A e))
      have by' := cap Y (filter_subset _ _) (inj Y sy) (fun A ha e => right A ha (by
        intro B hb C hc' u
        change B ∪ A = C ∪ A at u
        rw [Set.union_comm B,Set.union_comm C] at u
        exact joinInj X (inj X sx) A e hb hc' u))
      have bd : (hits D W).card ≤ 1 := card_le_one.mpr fun A a B b =>
        (mw A (mem_filter.mp a).1 (mem_filter.mp a).2).trans (mw B (mem_filter.mp b).1 (mem_filter.mp b).2).symm
      have inside : (hits F W).card = (hits D W).card + (hits X W).card +
          ((hits Y W).card + (hits N W).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F W)
      have := card_le_card out
      have all := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ W)
      change (hits F W).card + _ = F.card at all
      omega
    obtain ⟨K,hk,L,hl,kl⟩ := one_lt_card.mp two
    have a := manyN K hk
    have b := manyN L hl
    have p4 : P.card = 4 := by omega
    refine ⟨p4,?_⟩
    by_contra few
    have both := card_union_add_card_inter (hits N K) (hits N L)
    have := card_le_card (meet K hk L hl kl)
    have sub : hits N K ∪ hits N L ⊆ N := union_subset (filter_subset _ _) (filter_subset _ _)
    have eqn := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨B,hb,bt⟩ := top_row N (card_pos.mp (by omega)) closedN
    have upper : ∀ R ∈ I, B ⊆ R → ∀ S ∈ I, R ≠ S → (hits N S).card ≤ (hits N W).card := by
      intro R hr br S hs rs
      apply card_le_card
      intro A ha
      have na := (mem_filter.mp ha).1
      exact meet R hr S hs rs (mem_inter.mpr ⟨mem_filter.mpr ⟨na,fun _ e => br (bt A na e)⟩,ha⟩)
    rw [← eqn] at hb
    rcases mem_union.mp hb with h|h
    · have := upper K hk (mem_filter.mp h).2 L hl kl
      omega
    have := upper L hl (mem_filter.mp h).2 K hk kl.symm
    omega
  obtain ⟨pw,sum,ni,aw⟩ := side W ew V ev wv vw cov (Or.inl order)
  obtain ⟨pv,_,_,av⟩ := side V ev W ew vw wv (fun R dr => (cov R dr).symm) (Or.inr pw)
  obtain ⟨_,hw⟩ := aw pv
  obtain ⟨_,hv⟩ := av pw
  have prod : ((hits N W) ×ˢ (hits N V)).card ≤ N.card := by
    apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
    · intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      exact closedN _ (mem_filter.mp a).1 _ (mem_filter.mp b).1
    rintro ⟨A,B⟩ ab ⟨C,G⟩ cg e
    change A ∪ B = C ∪ G at e
    obtain ⟨a,b⟩ := mem_product.mp ab
    obtain ⟨c,g⟩ := mem_product.mp cg
    obtain ⟨na,as'⟩ := mem_filter.mp a
    obtain ⟨nb,bs⟩ := mem_filter.mp b
    obtain ⟨nc,cs⟩ := mem_filter.mp c
    obtain ⟨ng,gs⟩ := mem_filter.mp g
    have absorb : ∀ A L : Set α, A ⊆ L → L ∪ A = L := fun A L h =>
      Set.Subset.antisymm (Set.union_subset_iff.mpr ⟨Set.Subset.rfl,h⟩) Set.subset_union_left
    have w := congrArg (fun S => W ∪ S) e
    have v := congrArg (fun S => V ∪ S) e
    change W ∪ (A ∪ B) = W ∪ (C ∪ G) at w
    change V ∪ (A ∪ B) = V ∪ (C ∪ G) at v
    rw [← Set.union_assoc,← Set.union_assoc,absorb A W as',absorb C W cs] at w
    rw [Set.union_comm A B,Set.union_comm C G,← Set.union_assoc,← Set.union_assoc,
      absorb B V bs,absorb G V gs] at v
    exact Prod.ext (ni na nc (Prod.ext ((absorb A W as').trans (absorb C W cs).symm) v))
      (ni nb ng (Prod.ext w ((absorb B V bs).trans (absorb G V gs).symm)))
  rw [card_product] at prod
  have := Nat.mul_le_mul hw hv
  omega

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1
