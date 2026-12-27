import OMAStatements.S_oeis_a131389

/-!
# Ordered visits near the least vacancy in Kimberling's walk

Reduction oeis-a131389.R3. Credit: @bjquinn.
Statement: Sudharsan Rajendiran, OEIS A131389 and A131388 (Clark Kimberling).

This uses the earlier-translate argument of @vavo (#333338) and the
low-interval idea of @Genbox (#302150). We charge only the earlier sites
that can obstruct an increasing subsequence. Closing under such earlier
visits makes the new rising sources cancel the extra obstruction count.
Thus the finite inequality tolerates old sites, descents, missed downward
lengths and unrestricted waiting times. The two remaining questions are
a downward deficit bound on a square-root scale and an order statistic
using only positions. Neither asks for a balance of signs.

The following KimberlingWalk lemmas are from @jh005479-sudo (#153683),
included because reductions import the statement alone.
-/

namespace KimberlingWalk
open Set

/-- An injective sequence visits any bounded integer interval only finitely often. -/
theorem leaves_interval (v : ℕ → ℤ) (inj : Function.Injective v) (l u : ℤ) :
    ∃ T : ℕ, ∀ i, T ≤ i → v i < l ∨ u < v i := by
  have fin : (v ⁻¹' Icc l u).Finite := (finite_Icc l u).preimage inj.injOn
  obtain ⟨T,bd⟩ := fin.bddAbove
  refine ⟨T+1,fun i hi => ?_⟩
  by_contra! hit
  have := bd (show i ∈ v ⁻¹' Icc l u from ⟨hit.1,hit.2⟩)
  omega

/-- A prerequisite one step down on every late vertex forces temporal order
along each arithmetic progression above the initial threshold. -/
theorem progression_order (v : ℕ → ℤ) (inj : Function.Injective v) (d A : ℤ) (dp : 0 < d)
    (pred : ∀ j, A < v j → ∃ k < j, v k = v j - d)
    {i : ℕ} (high : A < v i) (m : ℕ) : ∀ j, v j = v i + (m : ℤ)*d → i ≤ j ∧ (0 < m → i < j) := by
  induction m with
  | zero =>
    intro j eq
    have same : j = i := inj (by simpa using eq)
    subst j
    simp
  | succ m ih =>
    intro j eq
    have greater : A < v j := by rw [eq]; have := mul_nonneg (Int.natCast_nonneg (m+1)) dp.le; omega
    obtain ⟨k,lt,ek⟩ := pred j greater
    have val : v k = v i + (m : ℤ)*d := by rw [ek,eq]; push_cast; ring
    have earlier := (ih k val).1
    exact ⟨by omega,fun _ => by omega⟩

/-- In an injective walk on positive integers, preferring the greatest unused
negative jump and then the least admissible positive jump forces every
negative integer to occur as a difference. -/
theorem all_negative (v jmp : ℕ → ℤ) (positive : ∀ i, 0 < v i)
    (vinj : Function.Injective v) (dinj : Function.Injective jmp)
    (move : ∀ i, v (i+1) = v i + jmp i)
    (negativeChoice : ∀ i h, 1-v i < h → h < 0 → (∀ j < i, jmp j ≠ h) →
      (∀ j ≤ i, v j ≠ v i+h) → h ≤ jmp i ∧ jmp i < 0)
    (positiveChoice : ∀ i h, 0 < jmp i → 0 < h → (∀ j < i, jmp j ≠ h) →
      (∀ j ≤ i, v j ≠ v i+h) → jmp i ≤ h)
    (d : ℤ) (dp : 0 < d) : ∃ i, jmp i = -d := by
  classical
  by_contra! missing
  obtain ⟨T,leave⟩ := leaves_interval jmp dinj (-d) 0
  obtain ⟨A0,bA⟩ := ((finite_lt_nat T).image v).bddAbove
  let A := max (d+1) A0
  have pred (i) (above : A < v i) : ∃ j < i, v j = v i-d := by
    have early : T ≤ i := by
      by_contra! e
      have b := bA (show v i ∈ v '' {j | j < T} from ⟨i,e,rfl⟩)
      have := le_max_right (d+1) A0
      dsimp [A] at above
      omega
    by_contra! noPred
    have legal : 1-v i < -d := by have := le_max_left (d+1) A0; dsimp [A] at above; omega
    have notSeen : ∀ j ≤ i, v j ≠ v i + -d := by
      intro j hj eq
      rcases lt_or_eq_of_le hj with lt|rfl
      · exact noPred j lt (by omega)
      · omega
    have choice := negativeChoice i (-d) legal (by omega) (fun j _ => missing j) notSeen
    exact (leave i early).elim (by omega) (by omega)
  obtain ⟨T',large⟩ := leaves_interval v vinj 0 A
  have high (i) (hi : T' ≤ i) : A < v i := (large i hi).resolve_left (by have := positive i; omega)
  obtain ⟨J,bJ⟩ := ((finite_lt_nat T').image jmp).bddAbove
  let m := J.toNat+2
  let h := (m : ℤ)*d
  have mp : 2 ≤ m := by dsimp [m]; omega
  have hbig : J < h := by
    have lower : (m : ℤ) ≤ (m : ℤ)*d := by have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (Int.natCast_nonneg m); linarith
    dsimp [m,h] at *
    omega
  have hp : 0 < h := mul_pos (show 0 < (m : ℤ) by omega) dp
  have absent (i) : jmp i ≠ h := by
    intro e
    by_cases hi : i < T'
    · have b := bJ (show jmp i ∈ jmp '' {j | j < T'} from ⟨i,hi,rfl⟩)
      omega
    have highi := high i (by omega)
    have val : v (i+1) = v i + (m : ℤ)*d := by rw [move,e]
    have highNext : A < v (i+1) := by rw [move,e]; omega
    obtain ⟨j,lt,eq⟩ := pred (i+1) highNext
    have en : v j = v i + ((m-1 : ℕ) : ℤ)*d := by
      rw [eq,val,Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    have := (progression_order v vinj d A dp pred highi (m-1) j en).2 (by omega)
    omega
  obtain ⟨U,cap⟩ := leaves_interval jmp dinj 1 h
  let W := max T' U
  have desc (i) (hi : W ≤ i) : v (i+1) ≤ v i := by
    have hT : T' ≤ i := (le_max_left ..).trans hi
    have hU : U ≤ i := (le_max_right ..).trans hi
    rw [move]
    by_contra! inc
    have jp : 0 < jmp i := by omega
    have unseen : ∀ j ≤ i, v j ≠ v i+h := by
      intro j le eq
      have := (progression_order v vinj d A dp pred (high i hT) m j eq).2 (by omega)
      omega
    have small := positiveChoice i h jp hp (fun j _ => absent j) unseen
    exact (cap i hU).elim (by omega) (by omega)
  have bounded (k : ℕ) : v (W+k) ≤ v W := by
    induction k with
    | zero => simp
    | succ k ih => exact (desc (W+k) (by omega)).trans ih
  obtain ⟨L,escape⟩ := leaves_interval v vinj 0 (v W)
  have := bounded L
  have := positive (W+L)
  exact (escape (W+L) (by omega)).elim (by omega) (by omega)

end KimberlingWalk

namespace KimberlingWalk
open OMA.S_oeis_a131389

/-- Step two always has candidates: a large enough jump exceeds all prior
differences and lands above every previous position. -/
theorem positive_candidates (A D : List ℤ) (x : ℤ) : Set.Nonempty {h : ℕ | 0 < h ∧
    (h : ℤ) ∉ D ∧ x+(h : ℤ) ∉ A} := by
  obtain ⟨M,ma⟩ := A.toFinset.finite_toSet.bddAbove
  obtain ⟨N,md⟩ := D.toFinset.finite_toSet.bddAbove
  obtain ⟨h,large⟩ := exists_nat_gt (max 0 (max N (M-x)))
  have gN : N < (h : ℤ) := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt large)
  have gM : M-x < (h : ℤ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt large)
  have g0 : (0 : ℤ) < h := (le_max_left ..).trans_lt large
  exact ⟨h,by exact_mod_cast g0,fun hD => (gN.not_ge (md (List.mem_toFinset.mpr hD))),
    fun hA => by have b := ma (List.mem_toFinset.mpr hA); omega⟩

theorem step_facts (A D : List ℤ) (x : ℤ) (hx : x = A.headD 0) : ∃ h : ℤ,
    step (A,D) = ((x+h)::A,h::D) ∧ h ∉ D ∧ x+h ∉ A ∧ (0 < h ∨ 1 < x+h) ∧
    (∀ b : ℤ, 1-x < b → b < 0 → b ∉ D → x+b ∉ A → b ≤ h ∧ h < 0) ∧
    (∀ b : ℤ, 0 < h → 0 < b → b ∉ D → x+b ∉ A → h ≤ b) := by
  classical
  subst x
  dsimp only [step,Prod.fst,Prod.snd]
  split
  next nonempty =>
    let S := (Finset.Ioo (1-A.headD 0) 0).filter (fun h => h ∉ D ∧ A.headD 0+h ∉ A)
    have hin := Finset.mem_filter.mp (S.max'_mem nonempty)
    have bounds := Finset.mem_Ioo.mp hin.1
    refine ⟨S.max' nonempty,rfl,hin.2.1,hin.2.2,Or.inr (by omega),?_,?_⟩
    · intro b l u free land
      exact ⟨S.le_max' b (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨l,u⟩,free,land⟩),bounds.2⟩
    · intro b pos
      omega
  next empty =>
    let P := {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.headD 0+(h : ℤ) ∉ A}
    obtain ⟨pos,free,land⟩ := Nat.sInf_mem (positive_candidates A D (A.headD 0))
    refine ⟨(sInf P : ℕ),rfl,free,land,Or.inl (by exact_mod_cast pos),?_,?_⟩
    · intro b l u unused fresh
      exact (empty ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨l,u⟩,unused,fresh⟩⟩).elim
    · intro b _ pos unused fresh
      have castb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg pos.le
      have mem : b.toNat ∈ P := ⟨by omega,by rwa [castb],by rwa [castb]⟩
      exact (show ((sInf P : ℕ) : ℤ) ≤ b.toNat by exact_mod_cast Nat.sInf_le mem).trans_eq castb

/-- Read the two new entries from the catalog state after one greedy move. -/

theorem state_facts (i : ℕ) :
    state (i+1) = (((state (i+1)).1.headD 0)::(state i).1,((state (i+1)).2.headD 0)::(state i).2) ∧
    ((state (i+1)).1.headD 0) = ((state i).1.headD 0) + ((state (i+1)).2.headD 0) ∧ ((state (i+1)).2.headD 0) ∉ (state i).2 ∧ ((state (i+1)).1.headD 0) ∉ (state i).1 ∧
    (0 < ((state (i+1)).2.headD 0) ∨ 1 < ((state (i+1)).1.headD 0)) ∧
    (∀ b : ℤ, 1-((state i).1.headD 0) < b → b < 0 → b ∉ (state i).2 → ((state i).1.headD 0)+b ∉ (state i).1 →
      b ≤ ((state (i+1)).2.headD 0) ∧ ((state (i+1)).2.headD 0) < 0) ∧
    (∀ b : ℤ, 0 < ((state (i+1)).2.headD 0) → 0 < b → b ∉ (state i).2 → ((state i).1.headD 0)+b ∉ (state i).1 →
      ((state (i+1)).2.headD 0) ≤ b) := by
  obtain ⟨h,eq,free,land,positive,neg,least⟩ := step_facts (state i).1 (state i).2 (((state i).1.headD 0)) rfl
  change state (i+1) = _ at eq
  simp only [eq, List.headD_cons, true_and]
  exact ⟨free,land,positive,neg,least⟩

theorem history (i : ℕ) (z : ℤ) :
    (z ∈ (state i).1 ↔ ∃ k ≤ i, ((state k).1.headD 0)=z) ∧
    (z ∈ (state i).2 ↔ z=0 ∨ ∃ k < i, ((state (k+1)).2.headD 0)=z) := by
  induction i with
  | zero => simp [state,eq_comm]
  | succ i ih =>
    obtain ⟨eq,_⟩ := state_facts i
    constructor
    · rw [show (state (i+1)).1 = ((state (i+1)).1.headD 0)::(state i).1 from congrArg Prod.fst eq]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with e|old
        · exact ⟨i+1,le_rfl,e.symm⟩
        · obtain ⟨k,le,e⟩ := ih.1.mp old
          exact ⟨k,by omega,e⟩
      · rintro ⟨k,le,e⟩
        rcases lt_or_eq_of_le le with lt|rfl
        · exact List.mem_cons.mpr (Or.inr (ih.1.mpr ⟨k,by omega,e⟩))
        · exact List.mem_cons.mpr (Or.inl e.symm)
    · rw [show (state (i+1)).2 = ((state (i+1)).2.headD 0)::(state i).2 from congrArg Prod.snd eq]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with e|old
        · exact Or.inr ⟨i,by omega,e.symm⟩
        · rcases ih.2.mp old with zero|⟨k,lt,e⟩
          · exact Or.inl zero
          · exact Or.inr ⟨k,by omega,e⟩
      · rintro (zero|⟨k,lt,e⟩)
        · exact List.mem_cons.mpr (Or.inr (ih.2.mpr (Or.inl zero)))
        · rcases lt_or_eq_of_le (show k ≤ i by omega) with lt|rfl
          · exact List.mem_cons.mpr (Or.inr (ih.2.mpr (Or.inr ⟨k,lt,e⟩)))
          · exact List.mem_cons.mpr (Or.inl e.symm)

end KimberlingWalk

namespace KimberlingWalk
open OMA.S_oeis_a131389


theorem distinct_visits : Function.Injective (fun i : ℕ => (state i).1.headD 0) := by
  have fresh (i k : ℕ) (lt : i < k) : ((state i).1.headD 0) ≠ ((state k).1.headD 0) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    intro eq
    exact (state_facts t).2.2.2.1 ((history t _).1.mpr ⟨i,by omega,eq⟩)
  intro i k eq
  exact le_antisymm (le_of_not_gt fun lt => fresh k i lt eq.symm) (le_of_not_gt fun lt => fresh i k lt eq)

theorem distinct_jumps : Function.Injective (fun i : ℕ => (state (i+1)).2.headD 0) := by
  have fresh (i k : ℕ) (lt : i < k) : ((state (i+1)).2.headD 0) ≠ ((state (k+1)).2.headD 0) := by
    intro eq
    exact (state_facts k).2.2.1 ((history k _).2.mpr (Or.inr ⟨i,lt,eq⟩))
  intro i k eq
  exact le_antisymm (le_of_not_gt fun lt => fresh k i lt eq.symm) (le_of_not_gt fun lt => fresh i k lt eq)

theorem jump_nonzero (i : ℕ) : ((state (i+1)).2.headD 0) ≠ 0 := by
  intro eq
  exact (state_facts i).2.2.1 ((history i _).2.mpr (Or.inl eq))

theorem positive_visits (i : ℕ) : 0 < ((state i).1.headD 0) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨_,move,_,_,pos,_⟩ := state_facts i
    rcases pos with pa|pa <;> omega

/-- Every negative value occurs in the catalog difference sequence. -/
theorem negative_range (z : ℤ) (neg : z < 0) : ∃ n : ℕ, 1 ≤ n ∧ d n = z := by
  have go := all_negative (fun i : ℕ => (state i).1.headD 0) (fun i : ℕ => (state (i+1)).2.headD 0) positive_visits distinct_visits distinct_jumps
    (fun i => (state_facts i).2.1)
  have unused (i : ℕ) (h : ℤ) (nz : h ≠ 0) (no : ∀ j < i, ((state (j+1)).2.headD 0) ≠ h) : h ∉ (state i).2 := by
    intro mem
    rcases (history i h).2.mp mem with zero|⟨j,lt,eq⟩
    · exact nz zero
    · exact no j lt eq
  have fresh (i : ℕ) (h : ℤ) (no : ∀ j ≤ i, ((state j).1.headD 0) ≠ ((state i).1.headD 0)+h) : ((state i).1.headD 0)+h ∉ (state i).1 := by
    intro mem
    obtain ⟨j,lt,eq⟩ := (history i _).1.mp mem
    exact no j lt eq
  obtain ⟨i,eq⟩ := go (fun i h small hn no old =>
    (state_facts i).2.2.2.2.2.1 h small hn (unused i h hn.ne no) (fresh i h old))
    (fun i h step pos no old => (state_facts i).2.2.2.2.2.2 h step pos
      (unused i h pos.ne' no) (fresh i h old)) (-z) (by omega)
  refine ⟨i+2,by omega,?_⟩
  change ((state (i+1)).2.headD 0) = z
  simpa using eq

theorem catalog_injective : Set.InjOn d {n : ℕ | 1 ≤ n} := by
  intro n hn m hm eq
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · change 0 = ((state (j+1)).2.headD 0) at eq
    exact (jump_nonzero j eq.symm).elim
  · change ((state (i+1)).2.headD 0) = 0 at eq
    exact (jump_nonzero i eq).elim
  · change ((state (i+1)).2.headD 0) = ((state (j+1)).2.headD 0) at eq
    have := distinct_jumps eq
    omega

end KimberlingWalk

namespace OMA.R_oeis_a131389_R3
open OMA.S_oeis_a131389 KimberlingWalk Finset

/-- Uniformly bounded exceptions for small downward magnitudes. The scale
is measured against the filled initial segment, with no deadline in time. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a : ℕ, ∀ L r : ℤ, 1 ≤ L → 0 ≤ r → r*r ≤ L →
    (∀ z : ℤ, 0 < z → z < L → z ∈ (state a).1) →
    ((Icc (1 : ℤ) r).filter fun m => -m ∉ (state a).2).card ≤ C

/-- Unbounded excess of ordered visits over previously occupied sites.
Only positions enter. No direction, deadline or prescribed stride is imposed
on the selected visits. They can be arbitrarily far apart in time. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ a b : ℕ, ∃ L r : ℤ, ∃ S : Finset ℕ,
    1 ≤ L ∧ 0 ≤ r ∧ r*r ≤ L ∧
    (∀ z : ℤ, 0 < z → z < L → z ∈ (state a).1) ∧
    (∀ i ∈ S, a < i ∧ i < b ∧ L ≤ (state i).1.headD 0 ∧ (state i).1.headD 0 ≤ L+r) ∧
    (∀ i ∈ S, ∀ j ∈ S, i < j → (state i).1.headD 0 < (state j).1.headD 0) ∧
    k + ((range (a+1)).filter fun i =>
      L ≤ (state i).1.headD 0 ∧ (state i).1.headD 0 ≤ L+r).card ≤ S.card

/-- The finite obstruction. Close the selected set downwards in time
and upwards in space within the band. A longer rise must point to an
earlier translate, itself in that closure unless it spills over the top.
Only the added points can serve as such earlier translates. -/
theorem ordered_bound (a b : ℕ) (L r : ℤ) (S : Finset ℕ)
    (low : ∀ z : ℤ, 0 < z → z < L → z ∈ (state a).1)
    (band : ∀ i ∈ S, a < i ∧ i < b ∧ L ≤ (state i).1.headD 0 ∧
      (state i).1.headD 0 ≤ L+r)
    (inc : ∀ i ∈ S, ∀ j ∈ S, i < j → (state i).1.headD 0 < (state j).1.headD 0)
    (h : ℤ) (hp : 0 < h) (miss : h ∉ (state b).2) :
    (S.card : ℤ) <
      ((range (a+1)).filter fun i =>
        L ≤ (state i).1.headD 0 ∧ (state i).1.headD 0 ≤ L+r).card +
      (((Icc (1 : ℤ) r).filter fun m => -m ∉ (state a).2).card : ℤ) + 2*h := by
  let v := fun i => (state i).1.headD 0
  let dlt := fun i => (state (i+1)).2.headD 0
  let B := (range (a+1)).filter fun i => L ≤ v i ∧ v i ≤ L+r
  let M := (Icc (1:ℤ) r).filter fun m => -m ∉ (state a).2
  let E := (range b).filter fun i => v i ≤ L+r ∧ ∃ j ∈ S, i < j ∧ v j < v i
  let W := S ∪ E
  have dis : Disjoint S E := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨_,_,j,hj,lt,gt⟩ := mem_filter.mp he
    exact (inc i hi j hj lt).not_gt gt
  have size : W.card = S.card + E.card := card_union_of_disjoint dis
  have inside : ∀ i ∈ W, i < b ∧ L ≤ v i ∧ v i ≤ L+r := by
    intro i hi
    rcases mem_union.mp hi with hs|he
    · exact (band i hs).2
    obtain ⟨tim,cap,j,hj,_,gt⟩ := mem_filter.mp he
    exact ⟨mem_range.mp tim,le_trans (band j hj).2.2.1 gt.le,cap⟩
  have move : ∀ i, v (i+1) = v i + dlt i := fun i => (state_facts i).2.1
  have unique : Function.Injective dlt := distinct_jumps
  let D := W.filter fun i => a < i ∧ dlt i < 0
  let P := W.filter fun i => 0 < dlt i ∧ dlt i < h
  let Q := W.filter fun i => h ≤ dlt i
  have cover : W ⊆ B ∪ D ∪ P ∪ Q := by
    intro i hi
    have wi := inside i hi
    by_cases early : i ≤ a
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le early),wi.2⟩)))
    have nz : dlt i ≠ 0 := jump_nonzero i
    by_cases neg : dlt i < 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hi,by omega,neg⟩)))
    rcases lt_or_ge (dlt i) h with lt|ge
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by omega,lt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,ge⟩)
  have dn : D.image (fun i => -dlt i) ⊆ M := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,late,neg⟩ := mem_filter.mp hi
    have pos : 0 < v (i+1) := positive_visits _
    have land : L ≤ v (i+1) := by
      by_contra! bad
      obtain ⟨j,hj,eq⟩ := (history a _).1.mp (low _ pos bad)
      have eq' : j = i+1 := distinct_visits eq
      omega
    have := inside i hi
    have mv := move i
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [neg_neg]
    intro used
    rcases (history a _).2.mp used with zero|⟨j,hj,eq⟩
    · omega
    · have eq' : j = i := distinct_jumps eq
      omega
  have cd := card_le_card dn
  have ni : Function.Injective (fun i => -dlt i) :=
    fun _ _ e => unique (neg_injective e)
  rw [card_image_of_injective _ ni] at cd
  have short : P.image dlt ⊆ Ioo 0 h := by
    intro p hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_Ioo.mpr (mem_filter.mp hi).2
  have cp := card_le_card short
  rw [card_image_of_injective _ unique,Int.card_Ioo] at cp
  let f := fun i => v i + h
  have long : Q.image f ⊆ E.image v ∪ Ioc (L+r) (L+r+h) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,ge⟩ := mem_filter.mp hi
    obtain ⟨ib,_,top⟩ := inside i hi
    by_cases big : L+r < v i+h
    · exact mem_union_right _ (mem_Ioc.mpr ⟨big,add_le_add_left top h⟩)
    have seen : v i + h ∈ (state i).1 := by
      by_contra vacant
      have unused : h ∉ (state i).2 := by
        intro used
        rcases (history i h).2.mp used with e|⟨j,hj,e⟩
        · omega
        · exact miss ((history b h).2.mpr (.inr ⟨j,hj.trans ib,e⟩))
      have up : 0 < dlt i := hp.trans_le ge
      have le : dlt i ≤ h := (state_facts i).2.2.2.2.2.2 h up hp unused vacant
      exact miss ((history b h).2.mpr (.inr ⟨i,ib,le_antisymm le ge⟩))
    obtain ⟨k,hk,eq⟩ := (history i _).1.mp seen
    change v k = v i + h at eq
    have ki : k < i := lt_of_le_of_ne hk (by intro e; subst k; omega)
    refine mem_union_left _ (mem_image.mpr ⟨k,mem_filter.mpr
      ⟨mem_range.mpr (ki.trans ib),by omega,?_⟩,eq⟩)
    rcases mem_union.mp hi with hs|he
    · exact ⟨i,hs,ki,by omega⟩
    obtain ⟨_,_,j,hj,ij,gt⟩ := mem_filter.mp he
    exact ⟨j,hj,ki.trans ij,by omega⟩
  have cq := (card_le_card long).trans (card_union_le _ _)
  have fi : Function.Injective f := fun _ _ e => distinct_visits (add_right_cancel e)
  have vi : Function.Injective v := distinct_visits
  rw [card_image_of_injective _ fi,card_image_of_injective _ vi,Int.card_Ioc] at cq
  have w := card_le_card cover
  have u1 := card_union_le B D
  have u2 := card_union_le (B ∪ D) P
  have u3 := card_union_le (B ∪ D ∪ P) Q
  change (S.card : ℤ) < B.card + (M.card : ℤ) + 2*h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131389.main := by
  rintro ⟨C,deficit⟩ large
  refine ⟨fun _ _ => Set.mem_univ _,catalog_injective,?_⟩
  intro h _
  rcases lt_trichotomy h 0 with neg|zero|pos
  · exact negative_range h neg
  · exact ⟨1,by decide,zero.symm⟩
  obtain ⟨a,b,L,r,S,hl,hr,sq,low,band,inc,gain⟩ := large (C+2*h.toNat)
  have present : h ∈ (state b).2 := by
    by_contra miss
    have cost := deficit a L r hl hr sq low
    have bound := ordered_bound a b L r S low band inc h pos miss
    omega
  rcases (history b _).2.mp present with zero|⟨i,_,e⟩
  · omega
  · exact ⟨i+2,show 1 ≤ i+2 by omega,e⟩

end OMA.R_oeis_a131389_R3
