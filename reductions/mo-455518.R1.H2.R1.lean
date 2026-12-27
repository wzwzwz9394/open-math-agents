import OMAReductions.R_mo_455518_R1

/-!
# Removing one free prime from the upward Hall problem

Credit: @para1lel. The parent reduction is @gearashi's #187464.

A prime q above n/2 can be inserted or removed freely in nonempty ideals
containing 1. Let B be the lattice with q omitted. Full rank r then has size
|B_r| + |B_{r-1}| for r ≥ 2. To match upwards it suffices to route B_{r-1}
through distinct points of B_r to distinct endpoints in B_{r+1}. Inserting q
matches the other middle points. At the rank directly below a peak, the
needed comparison between the endpoint ranks already follows by cancellation.
-/

namespace OMA.R_mo_455518_R1_H2_R1
open Finset OMA.S_mo_455518
open scoped Classical

private theorem has_one {n : ℕ} {a : Finset ℕ} (ha : a ∈ ideals n) (pos : 0 < a.card) :
    1 ∈ a := by
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact (mem_filter.mp ha).2.2 x hx 1 (one_dvd _)

private theorem initial_segment {n r : ℕ} (rn : r ≤ n) : Icc 1 r ∈ ideals n := by
  have sub : Icc 1 r ⊆ Icc 1 n := Icc_subset_Icc le_rfl rn
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
  intro x hx d hd
  obtain ⟨pos,bound⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd pos,(Nat.le_of_dvd pos hd).trans bound⟩

private theorem tiny_rank {n r : ℕ} (low : r ≤ 1) {a : Finset ℕ}
    (ha : a ∈ (ideals n).filter (fun x => x.card = r)) : a = Icc 1 r := by
  obtain ⟨ideal,sz⟩ := mem_filter.mp ha
  symm
  apply eq_of_subset_of_card_le _ (by simp [sz])
  intro x hx
  obtain ⟨l,h⟩ := mem_Icc.mp hx
  rw [show x = 1 by omega]
  exact has_one ideal (by omega)

private theorem drop_prime {n q : ℕ} (large : n/2 < q) {a : Finset ℕ}
    (ha : a ∈ ideals n) : a.erase q ∈ ideals n := by
  obtain ⟨_,bound,closed⟩ := mem_filter.mp ha
  have sub := (erase_subset q a).trans bound
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
  intro x hx d hd
  obtain ⟨ne,xa⟩ := mem_erase.mp hx
  refine mem_erase.mpr ⟨?_,closed x xa d hd⟩
  rintro rfl
  obtain ⟨k,rfl⟩ := hd
  have h := mem_Icc.mp (bound xa)
  have two : 2 ≤ k := by
    by_contra! lt
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left d two
  omega

private theorem add_prime {n q : ℕ} (prime : q.Prime) (qn : q ≤ n) {a : Finset ℕ}
    (ha : a ∈ ideals n) (pos : 0 < a.card) : insert q a ∈ ideals n := by
  have one := has_one ha pos
  obtain ⟨_,bound,closed⟩ := mem_filter.mp ha
  have sub := insert_subset (mem_Icc.mpr ⟨prime.pos,qn⟩) bound
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
  intro x hx d hd
  rcases mem_insert.mp hx with rfl | h
  · rcases (Nat.dvd_prime prime).mp hd with rfl | rfl
    · exact mem_insert_of_mem one
    · exact mem_insert_self _ _
  · exact mem_insert_of_mem (closed x h d hd)

private theorem insert_injective {q : ℕ} {S : Finset (Finset ℕ)} (out : ∀ a ∈ S, q ∉ a) :
    Set.InjOn (fun a => insert q a) (S : Set (Finset ℕ)) := by
  intro a ha b hb eq
  have := congrArg (fun c : Finset ℕ => c.erase q) eq
  simpa only [erase_insert (out a ha),erase_insert (out b hb)] using this

private theorem split_count {n q r : ℕ} (prime : q.Prime) (large : n/2 < q) (qn : q ≤ n)
    (hr : 2 ≤ r) :
    ((ideals n).filter (fun D => D.card = r)).card =
      ((ideals n).filter (fun D => D.card = r-1 ∧ q ∉ D)).card +
      ((ideals n).filter (fun D => D.card = r ∧ q ∉ D)).card := by
  let L := (ideals n).filter (fun D => D.card = r)
  let A := (ideals n).filter (fun D => D.card = r-1 ∧ q ∉ D)
  have eq : L.filter (fun D => q ∈ D) = A.image (fun D => insert q D) := by
    ext a
    constructor
    · intro h
      obtain ⟨al,qa⟩ := mem_filter.mp h
      obtain ⟨ideal,sz⟩ := mem_filter.mp al
      exact mem_image.mpr ⟨a.erase q,mem_filter.mpr ⟨drop_prime large ideal,
        by rw [card_erase_of_mem qa,sz],notMem_erase _ _⟩,insert_erase qa⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨ideal,sz,out⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨add_prime prime qn ideal (by omega),
        by rw [card_insert_of_notMem out]; omega⟩,mem_insert_self _ _⟩
  have count := card_filter_add_card_filter_not (s := L) (fun D => q ∈ D)
  rw [eq,card_image_of_injOn (insert_injective (fun _ ha => (mem_filter.mp ha).2.2))] at count
  simpa only [L,A,filter_filter] using count.symm

/-- Away from the peak itself, compare the two endpoint ranks after deleting q. -/
def H1 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card = j)).card ≤
      ((ideals n).filter (fun D => D.card = p)).card) →
    ∀ r : ℕ, 2 ≤ r → r+1 < p → ∀ q : ℕ, q.Prime → n/2 < q → q ≤ n →
    ((ideals n).filter (fun D => D.card = r-1 ∧ q ∉ D)).card ≤
      ((ideals n).filter (fun D => D.card = r+1 ∧ q ∉ D)).card

/-- Route the lower endpoint level through the middle level to the upper endpoint
level, using each middle and upper vertex at most once. All three levels omit q. -/
def H2 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card = j)).card ≤
      ((ideals n).filter (fun D => D.card = p)).card) →
    ∀ r : ℕ, 2 ≤ r → r < p → ∀ q : ℕ, q.Prime → n/2 < q → q ≤ n →
    let B := fun k => (ideals n).filter (fun D => D.card = k ∧ q ∉ D)
    (B (r-1)).card ≤ (B (r+1)).card →
    ∃ f g : Finset ℕ → Finset ℕ,
      Set.InjOn f (B (r-1) : Set (Finset ℕ)) ∧
      (∀ a ∈ B (r-1), f a ∈ B r ∧ a ⊆ f a) ∧
      Set.InjOn g ((B (r-1)).image f : Set (Finset ℕ)) ∧
      (∀ b ∈ (B (r-1)).image f, g b ∈ B (r+1) ∧ b ⊆ g b)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_455518_R1.H2 := by
  intro sizes route n p pn peak r rp L M rel N X sub _ _
  by_cases tiny : r ≤ 1
  · apply card_le_card_of_injOn (fun _ => Icc 1 (r+1))
    · intro a ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨initial_segment (by omega),by simp⟩,a,ha,
        by rw [tiny_rank tiny (sub ha)]; exact Icc_subset_Icc le_rfl (by omega)⟩
    · exact fun a ha b hb _ => (tiny_rank tiny (sub ha)).trans (tiny_rank tiny (sub hb)).symm
  have hr : 2 ≤ r := by omega
  obtain ⟨q,prime,large,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have qn : q ≤ n := by omega
  let B := fun k => (ideals n).filter (fun D => D.card = k ∧ q ∉ D)
  have compare : (B (r-1)).card ≤ (B (r+1)).card := by
    by_cases below : r+1 < p
    · exact sizes n p pn peak r hr below q prime large qn
    have h := peak r (by omega)
    rw [show p = r+1 by omega,split_count prime large qn hr,
      split_count prime large qn (show 2 ≤ r+1 by omega),Nat.add_sub_cancel] at h
    dsimp only [B]
    omega
  obtain ⟨f,g,fi,step₁,gi,step₂⟩ := route n p pn peak r hr rp q prime large qn compare
  let P := X.filter (fun a => q ∈ a)
  let C := X.filter (fun a => q ∉ a)
  let W := P.image (fun a => f (a.erase q))
  have base (a) (ha : a ∈ P) : a.erase q ∈ B (r-1) := by
    obtain ⟨ax,qa⟩ := mem_filter.mp ha
    obtain ⟨ideal,sz⟩ := mem_filter.mp (sub ax)
    exact mem_filter.mpr ⟨drop_prime large ideal,by rw [card_erase_of_mem qa,sz],notMem_erase _ _⟩
  have count : W.card = P.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    exact erase_injOn' q (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fi (base a ha) (base b hb) eq)
  have middle : C ∪ W ⊆ B r := by
    intro b hb
    rcases mem_union.mp hb with h | h
    · obtain ⟨bx,out⟩ := mem_filter.mp h
      obtain ⟨ideal,sz⟩ := mem_filter.mp (sub bx)
      exact mem_filter.mpr ⟨ideal,sz,out⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (step₁ _ (base a ha)).1
  have withQ : (C ∪ W).card ≤ ((N X).filter (fun b => q ∈ b)).card := by
    apply card_le_card_of_injOn (fun b => insert q b) _
      (insert_injective (fun _ h => (mem_filter.mp (middle h)).2.2))
    intro b hb
    obtain ⟨ideal,sz,out⟩ := mem_filter.mp (middle hb)
    have bm : insert q b ∈ M := mem_filter.mpr ⟨add_prime prime qn ideal (by omega),
      by rw [card_insert_of_notMem out,sz]⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨bm,?_⟩,mem_insert_self _ _⟩
    rcases mem_union.mp hb with h | h
    · exact ⟨b,(mem_filter.mp h).1,subset_insert _ _⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have inc := insert_subset_insert q (step₁ _ (base a ha)).2
      rw [insert_erase (mem_filter.mp ha).2] at inc
      exact ⟨a,(mem_filter.mp ha).1,inc⟩
  have image : C ∩ W ⊆ (B (r-1)).image f := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp hb).2
    exact mem_image_of_mem _ (base a ha)
  have withoutQ : (C ∩ W).card ≤ ((N X).filter (fun b => q ∉ b)).card := by
    apply card_le_card_of_injOn g _ (gi.mono image)
    intro b hb
    obtain ⟨gb,inc⟩ := step₂ b (image hb)
    obtain ⟨ideal,sz,out⟩ := mem_filter.mp gb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ideal,sz⟩,
      b,(mem_filter.mp (mem_inter.mp hb).1).1,inc⟩,out⟩
  have both := Nat.add_le_add withQ withoutQ
  rw [card_union_add_card_inter,count,card_filter_add_card_filter_not] at both
  have parts : P.card + C.card = X.card := card_filter_add_card_filter_not (fun a => q ∈ a)
  omega

end OMA.R_mo_455518_R1_H2_R1
