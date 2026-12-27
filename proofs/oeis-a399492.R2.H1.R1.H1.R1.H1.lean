import OMAReductions.R_oeis_a399492_R2_H1_R1_H1_R1

-- Credit: @inho6019-star
-- AI-assisted formalization of the exact lag-two hypothesis.
-- The short-distance counting argument is from @masmt555, PR #124713.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124713
-- Related earlier lag observation: @vavo (board #3015060, December 23).
-- The same prefix-row approach was independently proposed by @Brian-Otten
-- in board note #3231973; credit to these contributors for related work.


/-! Gap recurrence and consecutive-pair uniqueness. The proofs from `size_prefix`
through `no_repeat` are adapted from Yu Masumoto (@masmt555), reduction
oeis-a399492.R1, https://github.com/lefttosolve2/open-math-agents/pull/124713 .
The singleton decomposition is adapted from the project's oeis-a399492.R2. -/
open Finset OMA.S_oeis_a399492
namespace Echo5

lemma size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

lemma old_value (n i : ℕ) (hi : i≤n) :
    (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
  cases n with
  | zero => have : i=0 := by omega
            subst i; rfl
  | succ n =>
    have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
    have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
    rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
    simp only [termsThrough,Array.getElem_push_lt in0]

lemma prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    by_cases lt : i≤n
    · exact (old_value n i lt).trans (ih lt)
    · obtain rfl : i=n+1 := by omega
      rfl

def gap (i : ℕ) : ℕ := a (i+1)-a i

def pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

lemma next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
  let A := termsThrough (n+1)
  let x := A[n+1]!
  let D := x-A[n]!
  let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
  have heq : source=pairs (n+1) (gap n) := by
    ext z
    simp only [source,pairs,mem_filter,mem_product,mem_range]
    apply and_congr_right
    rintro ⟨h1,h2⟩
    simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
      prefix_eq (n+1) _ (by omega : z.2≤n+1),
      prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
  have hs : A.size=n+2 := size_prefix _
  change (A.push (x+1+source.card))[n+2]! = _
  have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
  rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
  simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
  rfl

lemma advance (n : ℕ) : a n<a (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [next_eq]; omega

lemma mono : StrictMono a := strictMono_nat_of_lt_succ advance

lemma step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
  simp only [gap,next_eq n]
  omega

lemma echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
    gap (i+1)<gap (j+1) := by
  rw [step i,step j,←same]
  apply Nat.add_lt_add_left
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
  · apply Finset.filter_subset_filter
    exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
  · refine ⟨(j,j+1),?_,?_⟩
    · apply mem_filter.mpr
      exact ⟨by simp only [mem_product, mem_range]; constructor <;> omega, by omega, same.symm⟩
    · simp [pairs]
      omega

lemma no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
  intro i j eq
  have h := congrArg Prod.fst eq
  have e := congrArg Prod.snd eq
  change gap i=gap j at h
  change gap (i+1)=gap (j+1) at e
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact False.elim ((echo_increases lt h).ne e)
  · rfl
  · exact False.elim ((echo_increases gt h.symm).ne e.symm)
lemma gap_pos (i : ℕ) : 0 < gap i := by
  have := advance i
  unfold gap
  omega

lemma pairs_mono {m n : ℕ} (mn : m ≤ n) (h : ℕ) : pairs m h ⊆ pairs n h := by
  apply filter_subset_filter
  exact product_subset_product (range_mono (by omega)) (range_mono (by omega))

lemma step_le {i n h : ℕ} (hin : i+1 ≤ n) (e : gap i = h) :
    gap (i+1) ≤ 1+(pairs n h).card := by
  rw [step, e]
  exact Nat.add_le_add_left (card_le_card (pairs_mono hin h)) 1

lemma row_inj (h : ℕ) : Set.InjOn (fun i => gap (i+1)) {i | gap i = h} := by
  intro i hi j hj e
  apply no_repeat
  change gap i = h at hi
  change gap j = h at hj
  exact Prod.ext (hi.trans hj.symm) e

end Echo5


-- Credit: @masmt555
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124713
-- Extracted first conjunct of the accepted counting theorem.
open Finset OMA.S_oeis_a399492
namespace Echo5
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4200 in
theorem short_count (N D L b : ℕ) (bp : 0<b) (smallN : N≤L^2) (smallD : D≤L*b) :
    (((range N) ×ˢ (range N)).filter fun z : ℕ×ℕ =>
        z.1<z.2 ∧ a z.2≤a z.1+D).card ≤ 130*b*L^2 := by
  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  have sum_width (i m : ℕ) :
      (∑ t ∈ Ico i (i+m), (gap t+gap (t+1)))+a i+a (i+1)=a (i+m)+a (i+m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega)]
      simp only [Nat.succ_eq_add_one] at *
      have h := add_gap (i+m)
      have h' := add_gap (i+m+1)
      omega

  let windows (N D r : ℕ) : Finset ℕ :=
    (range N).filter fun i => i+2*r+1<N ∧ a (i+2*r+1)≤a i+D

  /- A window of 2r+1 steps and length at most D contains at least r
  starting points of consecutive-gap pairs of total width at most H. -/
  have many_small {i r H D : ℕ} (large : 2*D<r*H) (short : a (i+2*r+1)≤a i+D) :
      r ≤ ((Ico i (i+2*r)).filter fun t => gap t+gap (t+1)≤H).card := by
    let S := Ico i (i+2*r)
    let bad := S.filter fun t => ¬gap t+gap (t+1)≤H
    have smallSum : (∑ t ∈ S, (gap t+gap (t+1)))≤2*D := by
      have tot := sum_width i (2*r)
      have mid := (advance (i+2*r)).le
      have start := (advance i).le
      dsimp [S]
      omega
    have total : bad.card*H ≤ ∑ t ∈ S, (gap t+gap (t+1)) := by
      calc
        _ = ∑ _t ∈ bad, H := by simp
        _ ≤ ∑ t ∈ bad, (gap t+gap (t+1)) := by
          apply sum_le_sum
          intro t ht
          exact Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp ht).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    have br : bad.card<r := by
      by_contra! h
      exact (not_lt_of_ge (by exact (Nat.mul_le_mul_right H h).trans (total.trans smallSum))) large
    have split := card_filter_add_card_filter_not (s:=S) (fun t => gap t+gap (t+1)≤H)
    change _+bad.card=S.card at split
    change r ≤ (S.filter fun t => gap t+gap (t+1)≤H).card
    have cardS : S.card=2*r := by simp [S]
    omega

  /- Each ordered adjacent-gap pair occurs at most once, so there are only
  quadratically many possible short pairs in the entire prefix. -/
  have small_pair_count (N H : ℕ) :
      ((range N).filter fun t => gap t+gap (t+1)≤H).card ≤ (H+1)^2 := by
    let box := range (H+1) ×ˢ range (H+1)
    have ho : box.card=(H+1)^2 := by simp [box,pow_two]
    rw [←ho]
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ no_repeat.injOn
    intro i hi
    have := (mem_filter.mp hi).2
    change (gap i,gap (i+1)) ∈ range (H+1) ×ˢ range (H+1)
    simpa only [mem_product,mem_range] using (show gap i<H+1 ∧ gap (i+1)<H+1 by omega)

  /- Count short spans of a given index length over all start positions.
  A fixed adjacent gap pair lies in at most 2r of the windows. -/
  have window_count {N D r H : ℕ} (rp : 0<r) (large : 2*D<r*H) :
      (windows N D r).card ≤ 2*(H+1)^2 := by
    let S := windows N D r
    let B := (range N).filter fun t => gap t+gap (t+1)≤H
    let rel (i t : ℕ) : Prop := i≤t ∧ t < i+2*r
    let : DecidableRel rel := fun i t => inferInstanceAs (Decidable (i≤t ∧ t < i+2*r))
    have low (i : ℕ) (hi : i∈S) : r ≤ (B.bipartiteAbove rel i).card := by
      obtain ⟨endpt,dist⟩ := (mem_filter.mp hi).2
      apply (many_small large dist).trans
      apply card_le_card
      intro t ht
      obtain ⟨hm,hs⟩ := mem_filter.mp ht
      obtain ⟨lo,up⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩,lo,up⟩
    have high (t : ℕ) (_ht : t∈B) : (S.bipartiteBelow rel t).card ≤2*r := by
      apply (card_le_card (t:=Ico (t+1-2*r) (t+1)) ?_).trans
      · rw [Nat.card_Ico]; omega
      · intro i hi
        obtain ⟨lo,up⟩ := (mem_filter.mp hi).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have q := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (s:=S) (t:=B) (m:=r) (n:=2*r) rel low high
    change S.card*r≤B.card*(2*r) at q
    have bd := small_pair_count N H
    change B.card≤(H+1)^2 at bd
    apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
    calc
      _ ≤ B.card*(2*r) := q
      _ ≤ (H+1)^2*(2*r) := Nat.mul_le_mul_right _ bd
      _ = _ := by ring

  have window_moment (N D r : ℕ) (rp : 0<r) :
      (windows N D r).card*r^2 ≤ 32*D^2 := by
    by_cases non : (windows N D r).Nonempty
    · obtain ⟨i,hi⟩ := non
      have short : a (i+2*r+1)≤a i+D := (mem_filter.mp hi).2.2
      have dist : ∀ m : ℕ, a i+m≤a (i+m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have p := advance (i+m)
          change a i+m+1 ≤ a (i+m+1)
          omega
      have small : r≤D := by have h := dist (2*r+1); simp only [←Nat.add_assoc] at h; omega
      let H := 2*D/r+1
      have lb : 2*D<r*H := Nat.lt_mul_div_succ _ rp
      have c := window_count (N:=N) rp lb
      have ub : (H+1)*r≤4*D := by
        have hr := Nat.div_mul_le_self (2*D) r
        dsimp [H]
        nlinarith
      calc
        _ ≤ 2*(H+1)^2*r^2 := Nat.mul_le_mul_right _ c
        _ = 2*((H+1)*r)^2 := by ring
        _ ≤ 2*(4*D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp

  /- Summing the inverse-square bound by telescoping at an arbitrary cutoff.
  This avoids taking a maximum over the spans of individual windows. -/
  have window_tail (N D b m : ℕ) (bp : 0<b) :
      (∑ r ∈ Ico b (b+m), ((windows N D r).card:ℝ)) ≤
        64*(D:ℝ)^2*(1/b-1/(b+m:ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let r := b+m
      have rp : 0<r := by dsimp [r]; omega
      have rpos : (0:ℝ)<r := by exact_mod_cast rp
      have one : (1:ℝ)≤r := by exact_mod_cast rp
      have moment : ((windows N D r).card:ℝ)*(r:ℝ)^2 ≤32*(D:ℝ)^2 := by exact_mod_cast window_moment N D r rp
      have num : ((windows N D r).card:ℝ)*((r:ℝ)*(r+1)) ≤64*(D:ℝ)^2 := by
        have bb : (r:ℝ)*(r+1)≤2*(r:ℝ)^2 := by nlinarith [mul_nonneg rpos.le (sub_nonneg.mpr one)]
        nlinarith [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (windows N D r).card)]
      have inv : 1/(r:ℝ)-1/((r:ℝ)+1) = 1/((r:ℝ)*(r+1)) := by field_simp; ring
      have add : ((windows N D r).card:ℝ) ≤64*(D:ℝ)^2*(1/(r:ℝ)-1/((r:ℝ)+1)) := by
        rw [inv,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
        exact num
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega),Nat.cast_succ]
      change _ + ((windows N D r).card:ℝ) ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/((r:ℝ)+1))
      change _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/(r:ℝ)) at ih
      linarith

  let closePairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    ((range N) ×ˢ (range N)).filter fun z => z.1<z.2 ∧ a z.2≤a z.1+D

  have all_short (N D : ℕ) :
      (closePairs N D).card ≤ 2 * ∑ r ∈ range N, (windows N D r).card := by
    let target := (range N).sigma (fun r => windows N D r ×ˢ range 2)
    let encode (z : ℕ×ℕ) : Σ _ : ℕ, ℕ×ℕ :=
      ⟨(z.2-z.1-1)/2,z.1,(z.2-z.1-1)%2⟩
    have tc : target.card=2*∑ r ∈ range N, (windows N D r).card := by
      simp [target,Finset.mul_sum,mul_comm]
    rw [←tc]
    apply card_le_card_of_injOn encode
    · rintro ⟨i,j⟩ h
      obtain ⟨hm,ij,short⟩ := mem_filter.mp h
      obtain ⟨ii,jj⟩ := mem_product.mp hm
      have iN := mem_range.mp ii
      have jN := mem_range.mp jj
      change i<j at ij
      change a j≤a i+D at short
      change i<N at iN
      change j<N at jN
      have si : i+2*((j-i-1)/2)+1≤j := by omega
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr (show (j-i-1)/2<N by omega),mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨ii,si.trans_lt jN,(mono.monotone si).trans short⟩
      · exact mem_range.mpr (Nat.mod_lt _ (by decide : 0<2))
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' eq
      have s1 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.1) eq
      have s2 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.1) eq
      have s3 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.2) eq
      change (j-i-1)/2=(j'-i'-1)/2 at s1
      change i=i' at s2
      change (j-i-1)%2=(j'-i'-1)%2 at s3
      have lt : i<j := (mem_filter.mp h).2.1
      have lt' : i'<j' := (mem_filter.mp h').2.1
      congr 1
      omega

  /- Among the first L² vertices there are at most 130 b L² pairs at
  distance at most bL. This counts all positions, including nonconsecutive
  ones, and uses only the uniqueness of ordered consecutive-gap pairs. -/
  have short_distance_bound {N D L b : ℕ} (bp : 0<b) (smallN : N≤L^2)
      (smallD : D≤L*b) : (closePairs N D).card≤130*b*L^2 := by
    have head : ∑ r ∈ range b, ((windows N D r).card:ℝ) ≤ (b:ℝ)*N := by
      calc
        _ ≤ ∑ _r ∈ range b, (N:ℝ) := by
          apply sum_le_sum
          intro r _
          exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq (card_range N) :
            (windows N D r).card≤N)
        _ = _ := by simp
    have tail := window_tail N D b N bp
    have bpR : (0:ℝ)<b := by exact_mod_cast bp
    have d : (D:ℝ)≤L*b := by exact_mod_cast smallD
    have n : (N:ℝ)≤(L:ℝ)^2 := by exact_mod_cast smallN
    have top : 64*(D:ℝ)^2*(1/(b:ℝ)-1/(b+N:ℕ)) ≤ 64*(b:ℝ)*(L:ℝ)^2 := by
      calc
        _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ 64*((L:ℝ)*b)^2*(1/(b:ℝ)) := by gcongr
        _ = _ := by field_simp
    have all : ∑ r ∈ range N, ((windows N D r).card:ℝ) ≤65*(b:ℝ)*(L:ℝ)^2 := by
      have sub := sum_le_sum_of_subset_of_nonneg (f:=fun r => ((windows N D r).card:ℝ))
        (range_mono (show N≤b+N by omega)) (by intros; positivity)
      rw [←sum_range_add_sum_Ico (f:=fun r => ((windows N D r).card:ℝ)) (by omega : b≤b+N)] at sub
      linarith [tail.trans top,mul_le_mul_of_nonneg_left n bpR.le]
    have ac : ((closePairs N D).card:ℝ) ≤2*∑ r ∈ range N, ((windows N D r).card:ℝ) :=
      by exact_mod_cast all_short N D
    exact_mod_cast (show ((closePairs N D).card:ℝ) ≤130*(b:ℝ)*(L:ℝ)^2 by linarith)

  exact short_distance_bound bp smallN smallD
end Echo5


-- Short-distance bound from the accepted reduction of @masmt555.
open Finset OMA.S_oeis_a399492

namespace OMA.WindowSpectrum

def spec (N d : ℕ) : ℕ :=
  (((range N) ×ˢ (range N)).filter fun z : ℕ×ℕ =>
    z.1 < z.2 ∧ a z.2 - a z.1 = d).card

theorem prefix_bound (N H L : ℕ) (hL : 0 < L) (hN : N ≤ L^2) :
    (∑ d ∈ range (H+1), spec N d) ≤ 130*(L^2 + H*L) := by
  classical
  let P := ((range N) ×ˢ (range N)).filter fun z : ℕ×ℕ =>
    z.1 < z.2 ∧ a z.2 ≤ a z.1 + H
  let R := fun d (z : ℕ×ℕ) => a z.2 - a z.1 = d
  let : DecidableRel R := fun d z => inferInstanceAs (Decidable (a z.2 - a z.1 = d))
  have row (d : ℕ) (hd : d∈range (H+1)) : spec N d = (P.bipartiteAbove R d).card := by
    apply congrArg Finset.card
    ext z
    simp only [P, R, Finset.bipartiteAbove, Finset.mem_filter]
    have hd' := mem_range.mp hd
    constructor
    · rintro ⟨hz, hij, he⟩
      exact ⟨⟨hz, hij, by omega⟩, he⟩
    · rintro ⟨⟨hz, hij, _⟩, he⟩
      exact ⟨hz, hij, he⟩
  have col (z : ℕ×ℕ) : ((range (H+1)).bipartiteBelow R z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
  have hsum : (∑ d ∈ range (H+1), spec N d) ≤ P.card := by
    calc
      _ = ∑ d ∈ range (H+1), (P.bipartiteAbove R d).card := sum_congr rfl row
      _ = ∑ z ∈ P, ((range (H+1)).bipartiteBelow R z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
      _ ≤ ∑ _z ∈ P, 1 := Finset.sum_le_sum (fun z _ => col z)
      _ = _ := by simp
  have hD : H ≤ L*(H/L + 1) := by
    have h₁ := Nat.mod_add_div H L
    have h₂ := Nat.mod_lt H hL
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcnt := Echo5.short_count N H L (H/L+1) (Nat.zero_lt_succ _) hN hD
  have hmul := Nat.mul_le_mul_right L (Nat.div_mul_le_self H L)
  exact hsum.trans (hcnt.trans (by nlinarith only [hmul]))

end OMA.WindowSpectrum

open Finset
namespace Echo5

lemma row_bound (n L d : ℕ) (hL : 0<L) (hn : n+3≤L^2) :
    (∑ i ∈ (range n).filter (fun i => gap i = d), gap (i+2)) ≤
      n+130*(L^2+(1+(pairs (n+2) d).card)*L) := by
  classical
  let S := (range n).filter (fun i => gap i = d)
  let y := fun i => gap (i+1)
  let G := fun D => (pairs (n+2) D).card
  let H := 1+G d
  have hb (i : ℕ) (hi : i ∈ S) : i<n ∧ gap i=d :=
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have ie : Set.InjOn y (S : Set ℕ) := by
    intro i hi j hj e
    exact row_inj d (hb i hi).2 (hb j hj).2 e
  have hsub : S.image y ⊆ range (H+1) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have h := hb i hi
    have hh : y i ≤ H := step_le (by omega) h.2
    exact mem_range.mpr (by omega)
  have he : ∀ i ∈ S, gap (i+2) ≤ 1 + G (y i) := by
    intro i hi
    have h := (hb i hi).1
    exact step_le (i := i+1) (by omega) rfl
  have hs : S.card ≤ n := by
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range n)
  have bounds := OMA.WindowSpectrum.prefix_bound (n+3) H L hL hn
  calc
    _ ≤ ∑ i ∈ S, (1 + G (y i)) := sum_le_sum he
    _ = S.card + ∑ q ∈ S.image y, G q := by rw [sum_add_distrib, sum_image ie]; simp
    _ ≤ n + ∑ q ∈ range (H+1), G q := by
      exact Nat.add_le_add hs (sum_le_sum_of_subset_of_nonneg hsub (by intros; omega))
    _ ≤ _ := Nat.add_le_add_left bounds n
end Echo5


open Finset
namespace Echo5

set_option maxRecDepth 4000 in
/-- Summing the per-input prefix estimates. The argument uses no separate
estimate for longer windows, nor does it need translated frequency bands. -/
lemma lag_finish (n : ℕ) (d f R : ℕ → ℕ)
    (row : ∀ h ∈ range (n.sqrt + 2),
      (∑ i ∈ (range n).filter (fun i => d i = h), f i) ≤
        n + 130*((n.sqrt+3)^2 + (1+R h)*(n.sqrt+3)))
    (short : (∑ h ∈ range (n.sqrt+2), R h) ≤
        130*((n.sqrt+3)^2+(n.sqrt+1)*(n.sqrt+3))) :
    (∑ i ∈ range n, if d i ≤ n.sqrt + 1 then f i else 0)
      ≤ 1700000*n*(n.sqrt+1) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  let s := n.sqrt
  let L := s+3
  let T := s+1
  let S := range (s+2)
  change (∑ i ∈ range n, if d i ≤ T then f i else 0) ≤ 1700000*n*T
  have group_eq : (∑ i ∈ range n, if d i ≤ T then f i else 0) =
      ∑ h ∈ S, ∑ i ∈ (range n).filter (fun i => d i = h), f i := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    by_cases hh : d i ∈ S
    · have ht : d i ≤ T := by simpa [S, T, Nat.lt_succ_iff] using hh
      simp only [ht, hh, sum_ite_eq, if_true]
    · have ht : ¬ d i ≤ T := by simpa [S, T, Nat.lt_succ_iff] using hh
      simp only [ht, hh, sum_ite_eq, if_false]
  have sq : s*s ≤ n := Nat.sqrt_le _
  have ltS : n < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have sp : 1 ≤ s := by
    by_contra! h
    have : s=0 := by omega
    simp [this] at ltS
    omega
  have lpos : 0<L := by dsimp [L]; omega
  have small : L^2 ≤ 16*n := by
    have w : s ≤ s*s := by nlinarith [Nat.mul_le_mul_left s sp]
    dsimp [L]; nlinarith
  have sl : T*L ≤ L^2 := by
    calc T*L ≤ L*L := Nat.mul_le_mul_right L (by dsimp [L,T]; omega)
         _ = L^2 := by ring
  have lb : L ≤ 16*n := by
    calc L ≤ L^2 := by nlinarith [Nat.mul_le_mul_left L (show 1≤L by omega)]
         _ ≤ _ := small
  have localBound : n+130*(L^2+L) ≤ 4161*n := by omega
  have sumBound : (∑ h ∈ S, R h) ≤ 4160*n := by
    change (∑ h ∈ S, R h) ≤ 130*(L^2+T*L) at short
    omega
  have nrows : S.card ≤ 2*T := by simp only [S, Finset.card_range, T]; omega
  have scale : 130*L ≤ 390*T := by dsimp [L,T]; omega
  calc
    _ = ∑ h ∈ S, ∑ i ∈ (range n).filter (fun i => d i=h), f i := group_eq
    _ ≤ ∑ h ∈ S, (n+130*(L^2+(1+R h)*L)) := sum_le_sum row
    _ = S.card*(n+130*(L^2+L)) + (130*L)*(∑ h ∈ S, R h) := by
      calc
        _ = ∑ h ∈ S, ((n+130*(L^2+L)) + (130*L)*R h) := by
          apply sum_congr rfl
          intro h _
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    _ ≤ (2*T)*(4161*n) + (390*T)*(4160*n) :=
        Nat.add_le_add (Nat.mul_le_mul nrows localBound) (Nat.mul_le_mul scale sumBound)
    _ ≤ 1700000*n*T := by nlinarith
end Echo5


open Finset
theorem OMA.solution : OMA.R_oeis_a399492_R2_H1_R1_H1_R1.H1 := by
  change ∃ A : ℕ, ∀ n : ℕ,
    (∑ i ∈ range n, if Echo5.gap i ≤ n.sqrt + 1 then Echo5.gap (i+2) else 0)
      ≤ A * n * (n.sqrt+1)
  refine ⟨1700000, ?_⟩
  intro n
  have hL : 0 < n.sqrt+3 := by omega
  have hn : n+3 ≤ (n.sqrt+3)^2 := by
    have hs := Nat.lt_succ_sqrt n
    nlinarith
  refine Echo5.lag_finish n Echo5.gap (fun i => Echo5.gap (i+2))
    (fun h => (Echo5.pairs (n+2) h).card) ?_ ?_
  · intro h _
    exact Echo5.row_bound n (n.sqrt+3) h hL hn
  · exact OMA.WindowSpectrum.prefix_bound (n+3) (n.sqrt+1) (n.sqrt+3) hL hn
