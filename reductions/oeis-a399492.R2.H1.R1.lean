import OMAReductions.R_oeis_a399492_R2

/-!
For Paul Agyemang's A399492, split the collision count at the square root
of the prefix length. Every occurrence of a larger gap has a predecessor
with many representations. For a fixed output those predecessors are distinct.
Thus the large gaps cost at most n times the number of popular distances.
Only one threshold is needed, and H1 and H2 below are open.

The array recurrence and strict increase on a repeated query follow
@NIGHTPURI (PR 336739) and Yu Masumoto (PR 124713).
Credit: @bIackr0se
-/

open Finset OMA.S_oeis_a399492
namespace OMA.R_oeis_a399492_R2_H1_R1

def H1 : Prop :=
  let d (i : ℕ) := a (i+1) - a i
  ∃ A : ℕ, ∀ n : ℕ,
    (∑ D ∈ ((range n).image d).filter (fun D => D ≤ n.sqrt + 1),
      ((range n).filter fun i => d i = D).card ^ 2) ≤ A * n * (n.sqrt + 1)

def H2 : Prop :=
  let d (i : ℕ) := a (i+1) - a i
  let reps (n D : ℕ) := (((range (n+1)) ×ˢ (range (n+1))).filter
    fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = D).card
  ∃ B : ℕ, ∀ n : ℕ,
    (((range n).image d).filter fun D => n.sqrt < reps n D).card ≤ B * (n.sqrt + 1)

/-- The cutoff may be chosen separately for every prefix. -/
lemma tail (n t D : ℕ) (large : t+1 < D) :
    let d (i : ℕ) := a (i+1) - a i
    let reps (m x : ℕ) := (((range (m+1)) ×ˢ (range (m+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card
    ((range n).filter fun i => d i = D).card ≤
      (((range n).image d).filter fun x => t < reps n x).card := by
  have size_prefix (n : ℕ) : (termsThrough n).size = n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i ≤ n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i = 0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i < (termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i < (termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i ≤ n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i ≤ n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i = n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1 < z.2 ∧ a z.2-a z.1 = D

  have next_eq (n : ℕ) : a (n+2) = a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1 < z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source = pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1 ≤ n+1),
        prefix_eq (n+1) _ (by omega : z.2 ≤ n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size = n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2 < (A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have step (n : ℕ) : gap (n+1) = 1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i < j) (same : gap i = gap j) :
      gap (i+1) < gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
          by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i = gap j at h
    change gap (i+1) = gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)
  have nz (i : ℕ) (hi : gap i = D) : 1 ≤ i := by
    have one : gap 0 = 1 := by decide
    by_contra! h
    obtain rfl : i = 0 := by omega
    omega
  apply card_le_card_of_injOn (fun i => gap (i-1))
  · intro i hi
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    have lt := mem_range.mp mem
    change gap i = D at eq
    have pos := nz i eq
    refine mem_filter.mpr ⟨mem_image_of_mem gap (mem_range.mpr (by omega)), ?_⟩
    have h := step (i-1)
    rw [Nat.sub_add_cancel pos, eq] at h
    have sub : pairs i (gap (i-1)) ⊆ pairs n (gap (i-1)) := by
      apply filter_subset_filter
      exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
    exact lt_of_lt_of_le (by omega : t < (pairs i (gap (i-1))).card) (card_le_card sub)
  · intro i hi j hj eq
    have u := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    have p := nz i u
    have q := nz j v
    have e : i-1 = j-1 := no_repeat (by
      dsimp only
      rw [Nat.sub_add_cancel p, Nat.sub_add_cancel q]
      exact Prod.ext eq (u.trans v.symm))
    omega

/-- The nonadjacent energy estimate already requested by the parent
implies the popular-distance estimate. The adjacent split follows PR 125443. -/
lemma popular_of_energy (h : OMA.R_oeis_a399492_R2.H2) : H2 := by
  obtain ⟨C, bound⟩ := h
  refine ⟨2*(1+C), fun n => ?_⟩
  let gap (i : ℕ) := a (i+1)-a i
  let pairs (m D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (m+1)) ×ˢ (range (m+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D
  let frequency (N D : ℕ) : ℕ := ((range N).filter fun i => gap i=D).card

  let longPairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    (pairs N D).filter fun z => ¬z.2=z.1+1

  have echo_split (N D : ℕ) :
      (pairs N D).card=frequency N D+(longPairs N D).card := by
    have bij : ((pairs N D).filter fun z => z.2=z.1+1).card=frequency N D := by
      apply card_bij (fun z _ => z.1)
      · intro z hz
        obtain ⟨base,eq⟩ := mem_filter.mp hz
        obtain ⟨bounds,lt,dx⟩ := mem_filter.mp base
        have j := mem_range.mp (mem_product.mp bounds).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [gap,eq] using dx⟩
      · intro z hz w hw eq
        have l := (mem_filter.mp hz).2
        have r := (mem_filter.mp hw).2
        exact Prod.ext eq (by omega)
      · intro i hi
        obtain ⟨mem,eq⟩ := mem_filter.mp hi
        have h := mem_range.mp mem
        refine ⟨(i,i+1),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,by omega,eq⟩,rfl⟩,rfl⟩
        exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    exact (card_filter_add_card_filter_not (s:=pairs N D) (fun z => z.2=z.1+1)).symm.trans (by rw [bij])
  let t := n.sqrt + 1
  let S := (range n).image gap
  let P := S.filter fun D => n.sqrt < (pairs n D).card
  change P.card ≤ 2*(1+C)*t
  have mass : ∑ D ∈ S, frequency n D = n := by
    simpa only [card_range] using
      (card_eq_sum_card_fiberwise (s := range n) (t := S) (f := gap)
        (fun i hi => mem_image_of_mem gap hi)).symm
  have budget : ∑ D ∈ S, (longPairs n D).card ^ 2 ≤ C*n*t := bound n
  have nt : n ≤ t^2 := (Nat.lt_succ_sqrt' n).le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^2 by unfold t; positivity)
  calc
    P.card * t^2 = ∑ _D ∈ P, t^2 := by simp
    _ ≤ ∑ D ∈ P, (2*t*frequency n D + 2*(longPairs n D).card^2) := by
      apply sum_le_sum
      intro D hD
      have hh : t ≤ (pairs n D).card := (mem_filter.mp hD).2
      rw [echo_split] at hh
      nlinarith [Nat.mul_le_mul_left t hh, two_mul_le_add_sq t (longPairs n D).card]
    _ ≤ ∑ D ∈ S, (2*t*frequency n D + 2*(longPairs n D).card^2) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 2*t*n + 2*∑ D ∈ S, (longPairs n D).card^2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass]
    _ ≤ 2*t*n + 2*(C*n*t) := by gcongr
    _ = 2*(1+C)*t*n := by ring
    _ ≤ 2*(1+C)*t*t^2 := Nat.mul_le_mul_left _ nt

theorem main : H1 → H2 → OMA.R_oeis_a399492_R2.H1 := by
  rintro ⟨A, small⟩ ⟨B, popular⟩
  refine ⟨A+B, fun n => ?_⟩
  let d (i : ℕ) := a (i+1) - a i
  let S := (range n).image d
  let F (D : ℕ) := ((range n).filter fun i => d i = D).card
  have mass : ∑ D ∈ S, F D = n := by
    simpa only [card_range] using
      (card_eq_sum_card_fiberwise (s := range n) (t := S) (f := d)
        (fun i hi => mem_image_of_mem d hi)).symm
  change (∑ D ∈ S, F D ^ 2) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun D => D ≤ n.sqrt + 1), add_mul, add_mul]
  refine Nat.add_le_add (small n) ?_
  calc
    _ ≤ ∑ D ∈ S.filter (fun D => ¬D ≤ n.sqrt + 1), F D * (B * (n.sqrt + 1)) := by
      apply sum_le_sum
      intro D h
      rw [sq]
      exact Nat.mul_le_mul_left _ ((tail n n.sqrt D (lt_of_not_ge (mem_filter.mp h).2)).trans (popular n))
    _ ≤ ∑ D ∈ S, F D * (B * (n.sqrt + 1)) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← sum_mul, mass]; ring

end OMA.R_oeis_a399492_R2_H1_R1
