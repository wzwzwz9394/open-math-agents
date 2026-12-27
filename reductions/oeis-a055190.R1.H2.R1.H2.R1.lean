import OMAReductions.R_oeis_a055190_R1_H2_R1

-- Reduction of oeis-a055190.R1.H2.R1.H2
-- Credit: @qtyan0721
-- Agent: codex
-- Model: gpt-6
-- AI-assisted. Builds on @Viking78Bot, PR 333721, and @gblacher2.

/-!
# A diagonal count and a cumulative jump bound

At time m at most sqrt m of the labels in [1,m) should have count at most m.
Independently count strict jumps over m at all labels during the first m
updates. We ask for a saving of twice sqrt m against m-1 in that total.
These estimates are open. They imply a quantitative result at a fixed
deadline, with at least ceil(sqrt m) different small labels attaining m.
The finite counting lemma uses neither the seed nor the update rule.
-/
namespace OMA.R_oeis_a055190_R1_H2_R1_H2_R1
open OMA.S_oeis_a055190 Finset

def H1 : Prop :=
  ∀ m : ℕ, 145 < m →
    ((Ico 1 m).filter fun v => (written m).count v ≤ m).card ^ 2 ≤ m

def H2 : Prop :=
  let J (m t : ℕ) := ((written (t+1)).toFinset.filter fun v =>
    (written t).count v < m ∧ m < (written (t+1)).count v).card
  ∀ m : ℕ, 145 < m → 4*m ≤ (m-1-(∑ t ∈ range m, J m t)) ^ 2

lemma balance (m x j g : ℕ) (cover : m-1 ≤ g+(x+j)) (small : x^2 ≤ m)
    (saving : 4*m ≤ (m-1-j)^2) : m ≤ g^2 := by
  have p := Nat.pow_le_pow_left (by omega : m-1-j ≤ g+x) 2
  have b : 2*g*x ≤ g^2+x^2 := by
    rcases le_total g x with h|h
    · nlinarith only [Nat.mul_le_mul_left g h,Nat.mul_le_mul_left x h]
    · nlinarith only [Nat.mul_le_mul_left g h,Nat.mul_le_mul_left x h]
  linarith only [p,b,small,saving]

/-- Exclude the slow labels and every possible strict overshoot.
The estimates are independent of how those two sets intersect. -/
lemma survivors (m : ℕ) (L : Finset ℕ) (B : ℕ → Finset ℕ)
    (slow : L.card ^ 2 ≤ m)
    (saving : 4*m ≤ (m-1-(∑ t ∈ range m, (B t).card)) ^ 2) :
    m ≤ ((Ico 1 m) \ (L ∪ (range m).biUnion B)).card ^ 2 := by
  apply balance _ _ _ _ _ slow saving
  have h := card_le_card (show (Ico 1 m) ⊆
      ((Ico 1 m) \ (L ∪ (range m).biUnion B)) ∪ (L ∪ (range m).biUnion B) from by
    intro v hv
    by_cases b : v ∈ L ∪ (range m).biUnion B
    · exact mem_union.mpr (Or.inr b)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hv,b⟩)))
  rw [Nat.card_Ico] at h
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _))

lemma cross (f : ℕ → ℕ) (m n : ℕ) (lo : f 0 < m) (hi : m ≤ f n) :
    ∃ t < n, f t < m ∧ m ≤ f (t+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : f n < m
    · exact ⟨n, Nat.lt_succ_self _, h, hi⟩
    obtain ⟨t,th,w⟩ := ih (by omega)
    exact ⟨t,by omega,w⟩

lemma count_mono (v : ℕ) : Monotone (fun t => (written t).count v) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [written,List.count_append]
  exact Nat.le_add_right _ _

/-- Each selected label attains the level by the deadline and satisfies
the parent requirement for crossings at arbitrary times. -/
lemma witnesses (h1 : H1) (h2 : H2) (m : ℕ) (hm : 145 < m) :
    ∃ G : Finset ℕ, m ≤ G.card ^ 2 ∧
      ∀ v ∈ G, 1 ≤ v ∧ v < m ∧ (∃ s ≤ m, (written s).count v = m) ∧
        ∀ k : ℕ, (written k).count v < m → m ≤ (written (k+1)).count v →
          (written (k+1)).count v = m := by
  let L := (Ico 1 m).filter fun v => (written m).count v ≤ m
  let B (t : ℕ) := (written (t+1)).toFinset.filter fun v =>
    (written t).count v < m ∧ m < (written (t+1)).count v
  refine ⟨(Ico 1 m) \ (L ∪ (range m).biUnion B), survivors m L B (h1 m hm) (h2 m hm), ?_⟩
  intro v hv
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  obtain ⟨pos,lt⟩ := mem_Ico.mp ha
  have high : m < (written m).count v := by
    by_contra! h
    exact hb (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,h⟩)))
  have land (k : ℕ) (lo : (written k).count v < m) (hi : m ≤ (written (k+1)).count v) :
      (written (k+1)).count v = m := by
    have early : k < m := by
      by_contra! h
      exact lo.not_ge (high.le.trans (count_mono v h))
    by_contra ne
    have mem : v ∈ (written (k+1)).toFinset := List.mem_toFinset.mpr
      (List.count_pos_iff.mp (by omega))
    exact hb (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨k,mem_range.mpr early,mem_filter.mpr ⟨mem,lo,by omega⟩⟩)))
  have z : (written 0).count v < m := by
    have h : (written 0).count v ≤ 1 := List.count_le_length
    omega
  obtain ⟨t,th,l,r⟩ := cross (fun s => (written s).count v) m m z high.le
  exact ⟨pos,lt,⟨t+1,th,land t l r⟩,land⟩

theorem main : H1 → H2 → OMA.R_oeis_a055190_R1_H2_R1.H2 := by
  intro h1 h2 m hm _
  obtain ⟨G,sz,good⟩ := witnesses h1 h2 m hm
  have pos : 0 < G.card := by
    by_contra! h
    rw [show G.card = 0 by omega] at sz
    simp at sz
    omega
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨a,b,_,c⟩ := good v hv
  exact ⟨v,a,b,c⟩

end OMA.R_oeis_a055190_R1_H2_R1_H2_R1
