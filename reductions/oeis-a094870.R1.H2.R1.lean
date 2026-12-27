import OMAReductions.R_oeis_a094870_R1

-- Reduction oeis-a094870.R1.H2.R1 of step oeis-a094870.R1.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# A uniform bound for missed extrapolations in Hegarty's greedy permutation

Source: https://oeis.org/A094870 and P. Hegarty, Electron. J. Combin. 11 (2004),
R39, Section 3. We use Hegarty's distinct witnesses and the elementary upper
bound. The new estimate counts the first values of chains in two prefixes.
The parent reduction and its greedy lemmas are by @OriRune. See also the
displacement observations on the problem board by @Qwert-ly and @micmor624.

For an unused positive t, each forbidden stage has a witness z followed by y
with z = 2y-t. All the y are distinct. Above t we can trace y back to z,
doubling the distance to t inside any prefix that already contains y.
Position parity gives an additional bound on the largest output before t.
Theorems uniform_bound, lower_bound, peak, improved_lower and deadline
are unconditional. The two time-window hypotheses remain open.

Prior work on the inverse sequence A095689:
* See @TexanJimBo's board note 2414259 and the earlier parity ceiling in
  https://wiki.lefttosolve.com/api/lemmas/e6b6ed804f23c92c0d4d
  (stronger than peak below). A related surplus estimate counting all
  midpoint matches is https://wiki.lefttosolve.com/api/lemmas/76d67f16be498c4d811a .
  We do not claim the parity ceiling or the 12/31 bound as new.
* @parton69, reductions/oeis-a095689.R2.lean, transfers sparse large
  displacements to estimates on missed values.
* @vovakirdan, https://github.com/lefttosolve2/open-math-agents/pull/376251
  (reductions/oeis-a095689.R3.H2.R1.lean) gives 181m+20 <= 448a(m).
  We use the idea of considering the first crossing of the midpoint
  between the peak and the missing label, with position parity classes.
  Here we also charge missing middle labels at a second cut and share
  a single small-label count across the two classes in lemma combine.
  This gives 5385m+3020 <= 13238a(m). The Lean proof is self-contained
  over the stated parent import.
-/

open Finset OMA.S_oeis_a094870 OMA.R_oeis_a094870_R1
namespace OMA.R_oeis_a094870_R1_H2_R1

variable (F : ℕ → Finset ℕ)
variable (hF : ∀ j, F j = (Icc 1 (j/2)).image
  (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0))

private theorem entry {i n : ℕ} (h : i < n) :
    (terms n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append_term]
    have len : (terms n).length = n := by
      clear ih h
      induction n with
      | zero => rfl
      | succ k hk => rw [append_term,List.length_append,hk]; simp
    by_cases hi : i < n
    · rw [List.getD, List.getElem?_append_left (by omega)]
      exact ih hi
    · have eq : i = n := by omega
      subst i
      rw [List.getD, List.getElem?_append_right (by omega),len]
      simp

private theorem seen_eq (n : ℕ) : (terms n).toFinset = (range n).image (fun i => a (i+1)) := by
  induction n with
  | zero => simp [terms]
  | succ k ih => rw [append_term,List.toFinset_append,ih,range_add_one,image_insert]; simp

private theorem nested {u v : ℕ} (h : u ≤ v) :
    (terms u).toFinset ⊆ (terms v).toFinset := by
  rw [seen_eq,seen_eq]
  exact image_mono _ (range_mono h)

section
include hF

private theorem count_terms (n : ℕ) : (terms n).toFinset.card = n := by
  rw [seen_eq,card_image_of_injective _ (distinct F hF),card_range]

private theorem envelope {n y : ℕ} (hy : y ∈ (terms n).toFinset) :
    0 < y ∧ 2*y < 3*n := by
  rw [seen_eq] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have u := (displacement F hF i).1
  have k := (greedy F hF i).1
  have h := card_le_card (sdiff_subset (s := F i) (t := (terms i).toFinset))
  have c : (F i).card ≤ i/2 := by
    rw [hF]
    exact card_image_le.trans (by simp [Nat.card_Icc])
  rw [mem_range] at hi
  omega

private theorem skipped {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n) :
    n + 1 ≤ t + ((range n).filter (fun j => t ∈ F j)).card := by
  let D := (range n).filter (fun j => t ∈ F j)
  have b : ((range n) \ D).image (fun j => a (j+1)) ⊆ Ico 1 t := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,exc⟩ := mem_sdiff.mp hj
    have h := mem_range.mp lo
    have ne : t ∉ terms j := fun g => miss (terms_subset h.le g)
    have bound := (greedy F hF j).2.2 t ht ne (fun g => exc (mem_filter.mpr ⟨lo,g⟩))
    have no : a (j+1) ≠ t := fun eq => miss (eq ▸ past h)
    exact mem_Ico.mpr ⟨(greedy F hF j).1,by omega⟩
  have c := card_le_card b
  rw [card_image_of_injective _ (distinct F hF),card_sdiff_of_subset (filter_subset _ _),
    card_range,Nat.card_Ico] at c
  omega

private theorem select_pairs {n t : ℕ} (ht : 0 < t) :
    let D := (range n).filter (fun j => t ∈ F j)
    ∃ r p : ℕ → ℕ, (∀ j ∈ D, r j < p j) ∧ (∀ j ∈ D, p j < j) ∧
      (∀ j ∈ D, j + r j = 2*p j) ∧ (∀ j ∈ D, 2*a (p j+1) = t+a (r j+1)) ∧
      Set.InjOn (fun j => a (p j+1)) ↑D ∧ Set.InjOn (fun j => a (r j+1)) ↑D := by
  let D := (range n).filter (fun j => t ∈ F j)
  have pick (j : ℕ) (hj : j ∈ D) :
      ∃ r p : ℕ, r < p ∧ p < j ∧ j+r=2*p ∧ 2*a (p+1) = t+a (r+1) := by
    have hj' := (mem_filter.mp hj).2
    rw [hF] at hj'
    obtain ⟨i,hi,e⟩ := mem_image.mp hj'
    rw [mem_Icc] at hi
    rw [entry (show j-i < j by omega),entry (show j-2*i < j by omega)] at e
    exact ⟨j-2*i,j-i,by omega,by omega,by omega,by omega⟩
  choose! r p hr hp hi he using pick
  let y := fun j => a (p j+1)
  have inj : Set.InjOn y ↑D := by
    intro j hj k hk eq
    have h₁ : p j = p k := distinct F hF eq
    have h₂ : r j = r k := by
      apply distinct F hF
      have := he j hj
      have := he k hk
      simp only [h₁] at *
      omega
    have := hi j hj
    have := hi k hk
    omega
  refine ⟨r,p,hr,hp,hi,he,inj,?_⟩
  intro i hi' j hj' e
  apply inj hi' hj'
  dsimp only [y] at *
  have := he i hi'
  have := he j hj'
  omega

/-- Choose a middle value for each distinct stage. The start value is present
in every prefix containing that middle value. -/
private theorem witnesses {n t : ℕ} (ht : 0 < t) :
    ∃ Y : Finset ℕ, Y ⊆ (terms n).toFinset ∧
      Y.card = ((range n).filter (fun j => t ∈ F j)).card ∧
      ∀ y ∈ Y, t < 2*y ∧ ∀ p, y ∈ (terms p).toFinset → 2*y-t ∈ (terms p).toFinset := by
  obtain ⟨r,p,hr,hp,_,he,inj,_⟩ := select_pairs F hF (n := n) ht
  let D := (range n).filter (fun j => t ∈ F j)
  let y := fun j => a (p j+1)
  refine ⟨D.image y,?_,card_image_of_injOn inj,?_⟩
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact List.mem_toFinset.mpr (past ((hp j hj).trans (mem_range.mp (mem_filter.mp hj).1)))
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  dsimp [y]
  have h := he j hj
  have pos := (greedy F hF (r j)).1
  refine ⟨by omega,?_⟩
  intro m hm
  rw [seen_eq] at hm
  obtain ⟨i,hi',e⟩ := mem_image.mp hm
  have ei : i = p j := distinct F hF e
  rw [mem_range] at hi'
  rw [show 2*a (p j+1)-t = a (r j+1) by omega]
  exact List.mem_toFinset.mpr (past ((hr j hj).trans (by omega)))

end

/-- Each step back doubles the positive excess. -/
private theorem trace_step (A Y : Finset ℕ) (t U c : ℕ)
    (back : ∀ y ∈ A, y ∈ Y → t < 2*y ∧ 2*y-t ∈ A) :
    #{y ∈ A | U < 2*c*(y-t)} ≤
      #(A \ Y) + #{z ∈ A | U < c*(z-t)} := by
  let C := {y ∈ A | U < 2*c*(y-t)}
  have bound : #(C ∩ Y) ≤ #{z ∈ A | U < c*(z-t)} := by
    apply card_le_card_of_injOn (fun y => 2*y-t)
    · intro y hy
      obtain ⟨hC,hY⟩ := mem_inter.mp hy
      obtain ⟨ha,h⟩ := mem_filter.mp hC
      have ht : t < y := by
        by_contra! he
        rw [Nat.sub_eq_zero_of_le he,mul_zero] at h
        omega
      refine mem_filter.mpr ⟨(back y ha hY).2,?_⟩
      rw [show 2*y-t-t = 2*(y-t) by omega]
      exact h.trans_eq (by ring)
    intro i hi j hj e
    have := (back i (mem_filter.mp (mem_inter.mp hi).1).1 (mem_inter.mp hi).2).1
    have := (back j (mem_filter.mp (mem_inter.mp hj).1).1 (mem_inter.mp hj).2).1
    dsimp only at e
    omega
  have ex : C ⊆ (A \ Y) ∪ (C ∩ Y) := by
    intro i hi
    by_cases h : i ∈ Y
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,h⟩)
  exact (card_le_card ex).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

private theorem below (A : Finset ℕ) (t U c : ℕ) (hc : 0 < c)
    (big : ∀ y ∈ A, t < y) :
    A.card ≤ U/c + #{y ∈ A | U < c*(y-t)} := by
  have sub : A ⊆ Ioc t (t+U/c) ∪ {y ∈ A | U < c*(y-t)} := by
    intro y hy
    rw [mem_union]
    by_cases h : U < c*(y-t)
    · exact Or.inr (mem_filter.mpr ⟨hy,h⟩)
    have : y-t ≤ U/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
    exact Or.inl (mem_Ioc.mpr ⟨big y hy, by omega⟩)
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using
    (card_le_card sub).trans (card_union_le _ _)

/-- Two nested time cutoffs. The last levels of the two counts spend
disjoint subsets of A minus Y. -/
private theorem two_cuts (A C Y : Finset ℕ) (t U : ℕ)
    (big : ∀ y ∈ A, t < y) (sub : C ⊆ A)
    (ba : ∀ y ∈ A, y ∈ Y → t < 2*y ∧ 2*y-t ∈ A)
    (bc : ∀ y ∈ C, y ∈ Y → t < 2*y ∧ 2*y-t ∈ C)
    (ca : ∀ y ∈ A, 4*(y-t) ≤ U)
    (cc : ∀ y ∈ C, 8*(y-t) ≤ U) :
    32*A.card + 32*#(C \ Y) ≤ 96*#(A \ Y)+U ∧
    128*C.card ≤ 512*#(C \ Y)+U ∧
    512*C.card ≤ 3072*#(C \ Y)+U := by
  have top : #{y ∈ A | U < 8*(y-t)} + #(C \ Y) ≤ #(A \ Y) := by
    let R := {y ∈ A | U < 8*(y-t)}
    have dis : Disjoint R (C \ Y) := by
      apply disjoint_left.mpr
      intro y hy hz
      have := (mem_filter.mp hy).2
      have := cc y (mem_sdiff.mp hz).1
      omega
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨ha,e⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ha,fun hY => ?_⟩
      have := ca _ (ba y ha hY).2
      omega
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have last : #{y ∈ C | U < 16*(y-t)} ≤ #(C \ Y) := by
    apply card_le_card
    intro y hy
    obtain ⟨hh,h⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hh,fun hY => ?_⟩
    have := cc _ (bc y hh hY).2
    omega
  constructor
  · have a₁ := below A t U 32 (by decide) big
    have a₂ := trace_step A Y t U 16 ba
    have a₃ := trace_step A Y t U 8 ba
    norm_num only [Nat.reduceMul] at a₂ a₃
    omega
  · have c₁ := below C t U 128 (by decide) (fun y h => big y (sub h))
    have c₂ := trace_step C Y t U 64 bc
    have c₃ := trace_step C Y t U 32 bc
    have c₄ := trace_step C Y t U 16 bc
    have c₅ := trace_step C Y t U 128 bc
    have c₆ := trace_step C Y t U 256 bc
    have c₇ := below C t U 512 (by decide) (fun y h => big y (sub h))
    norm_num only [Nat.reduceMul] at c₂ c₃ c₄ c₅ c₆
    constructor <;> omega

/-- Count four disjoint sets by two refined partitions. -/
private theorem pack (S Y L A H : Finset ℕ)
    (ys : Y ⊆ S) (ls : L ⊆ S) (as' : A ⊆ S) (hs : H ⊆ S)
    (yl : Disjoint Y L) (yh : Disjoint Y H)
    (la : Disjoint L A) (lh : Disjoint L H) (ah : Disjoint A H) :
    #Y + #L + #(A \ Y) + #H ≤ #S := by
  have all : Y ∪ L ∪ (A \ Y) ∪ H ⊆ S :=
    union_subset (union_subset (union_subset ys ls) (sdiff_subset.trans as')) hs
  have d : Disjoint (Y ∪ L) (A \ Y) := by
    rw [disjoint_union_left]
    exact ⟨disjoint_left.mpr fun _ hy ha => (mem_sdiff.mp ha).2 hy, la.mono_right sdiff_subset⟩
  have e : Disjoint (Y ∪ L ∪ (A \ Y)) H := by
    simp only [disjoint_union_left]
    exact ⟨⟨yh,lh⟩,ah.mono_left sdiff_subset⟩
  rw [← card_union_of_disjoint yl,← card_union_of_disjoint d,← card_union_of_disjoint e]
  exact card_le_card all

section
include hF

/-- All middle values are at most t+U/4, assuming 2z ≤ U+2t for every seen z. A middle
above t+U/8 therefore gives a start outside both Y and the early set A.
The occupied initial interval compensates for all the small middles.
C minus Y is excluded from the low middle interval as well. -/
private theorem roots {n t U : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (env : ∀ z ∈ (terms n).toFinset, 2*z ≤ U+2*t)
    (A C Y : Finset ℕ) (as' : A ⊆ (terms n).toFinset)
    (cb : ∀ y ∈ C, t < y ∧ 8*(y-t) ≤ U)
    (big : ∀ y ∈ A, t < y ∧ 4*(y-t) ≤ U)
    (small : Icc 1 (t/2) ⊆ (terms n).toFinset)
    (ys : Y ⊆ (terms n).toFinset)
    (prior : ∀ y ∈ Y, t < 2*y ∧ ∀ p, y ∈ (terms p).toFinset → 2*y-t ∈ (terms p).toFinset) :
    8*#(A \ Y) + 8*#(C \ Y) + 16*#Y ≤ 8*n + U := by
  let L := Icc 1 (t/2)
  let T := {y ∈ Y | U < 8*(y-t)}
  let H := T.image fun y => 2*y-t
  have yb (y : ℕ) (hy : y ∈ Y) : t < 2*y ∧ 4*(y-t) ≤ U := by
    have := (prior y hy).1
    have := env _ ((prior y hy).2 n (ys hy))
    omega
  have high (v : ℕ) (hv : v ∈ H) : v ∈ (terms n).toFinset ∧ U < 4*(v-t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨a₁,a₂⟩ := mem_filter.mp hy
    exact ⟨(prior y a₁).2 n (ys a₁),by omega⟩
  have hcard : #H = #T := by
    refine card_image_of_injOn ?_
    intro y hy z hz e
    dsimp only at e
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp hz).2
    omega
  have count := pack (terms n).toFinset Y L A H ys small as' (fun v h => (high v h).1)
    (disjoint_left.mpr fun y hy h => by
      have := (yb y hy).1
      have := (mem_Icc.mp h).2
      omega)
    (disjoint_left.mpr fun y hy h => (not_lt.mpr (yb y hy).2) (high y h).2)
    (disjoint_left.mpr fun y hy h => by
      have := (mem_Icc.mp hy).2
      have := (big y h).1
      omega)
    (disjoint_left.mpr fun y hy h => by
      have := (mem_Icc.mp hy).2
      have := (high y h).2
      omega)
    (disjoint_left.mpr fun y hy h => (not_lt.mpr (big y hy).2) (high y h).2)
  rw [hcard,count_terms F hF] at count
  have low : insert t (Y \ T) ⊆ Ioc (t/2) (t+U/8) := by
    intro y hy
    rw [mem_Ioc]
    rcases mem_insert.mp hy with rfl|h
    · omega
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp h
    have bound : 8*(y-t) ≤ U := le_of_not_gt (fun u => a₂ (mem_filter.mpr ⟨a₁,u⟩))
    have := (yb y a₁).1
    omega
  have notin : t ∉ Y \ T := fun h => miss (List.mem_toFinset.mp (ys (mem_sdiff.mp h).1))
  have inc : (insert t (Y \ T)) ∪ (C \ Y) ⊆ Ioc (t/2) (t+U/8) := by
    refine union_subset low ?_
    intro y hy
    have := cb y (mem_sdiff.mp hy).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have dis : Disjoint (insert t (Y \ T)) (C \ Y) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp hy with rfl|z
    · exact (lt_irrefl _) (cb _ a₁).1
    exact a₂ (mem_sdiff.mp z).1
  have size := card_le_card inc
  rw [card_union_of_disjoint dis] at size
  rw [card_insert_of_notMem notin,card_sdiff_of_subset (filter_subset _ _),Nat.card_Ioc] at size
  have len : #L = t/2 := by simp [L,Nat.card_Icc]
  unfold T at count
  omega

private theorem early {p t : ℕ} (ht : 0 < t) (miss : t ∉ terms p) :
    p + 1 ≤ t + #{y ∈ (terms p).toFinset | t < y} := by
  have sub : (terms p).toFinset ⊆ Ico 1 t ∪ {y ∈ (terms p).toFinset | t < y} := by
    intro y hy
    have ne : y ≠ t := by rintro rfl; exact miss (List.mem_toFinset.mp hy)
    have := (envelope F hF hy).1
    by_cases h : t < y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_Ico.mpr ⟨this,by omega⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [count_terms F hF,Nat.card_Ico] at c
  omega

/-- For a missed t, entries of the opposite value parity can be
charged to small outputs, separately in either position parity. -/
private theorem minority {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (S : Finset ℕ) (sub : S ⊆ range n)
    (closed : ∀ i ∈ S, ∀ j, j < i → j%2=i%2 → j ∈ S) :
    #{i ∈ S | a (i+1)%2 ≠ t%2} ≤ #{i ∈ S | a (i+1) < t} := by
  let D := {j ∈ range n | t ∈ F j}
  obtain ⟨r,p,hr,hp,hi,he,_,ir⟩ := select_pairs F hF (n := n) ht
  have inc (i : ℕ) (h : i ∈ S) (e : ¬ a (i+1) < t) : i ∈ D := by
    have m := mem_range.mp (sub h)
    have ne : a (i+1) ≠ t := fun eq => miss (eq ▸ past m)
    refine mem_filter.mpr ⟨sub h,?_⟩
    by_contra abs
    have c := (greedy F hF i).2.2 t ht (fun z => miss (terms_subset m.le z)) abs
    omega
  have bd : #{i ∈ S | ¬ a (i+1) < t} ≤ #{i ∈ S | ¬ a (i+1)%2 ≠ t%2} := by
    apply card_le_card_of_injOn r
    · intro i g
      obtain ⟨e,f⟩ := mem_filter.mp g
      have m := inc i e f
      have := hi i m
      have := he i m
      exact mem_filter.mpr ⟨closed i e (r i) ((hr i m).trans (hp i m)) (by omega), by omega⟩
    intro i gi j gj eq
    apply ir (inc i (mem_filter.mp gi).1 (mem_filter.mp gi).2)
      (inc j (mem_filter.mp gj).1 (mem_filter.mp gj).2)
    exact congrArg (fun k => a (k+1)) eq
  have := card_filter_add_card_filter_not (s := S) (fun i => a (i+1) < t)
  have := card_filter_add_card_filter_not (s := S) (fun i => a (i+1)%2 ≠ t%2)
  omega

/-- At least floor(t/3) early outputs of the other position parity are
below t whenever the current output exceeds t. -/
private theorem parity_budget {n t i : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (hi : i < n) (large : t < a (i+1)) :
    let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
    let R := {j ∈ K | j%2=i%2}
    K.card ≤ t-1 ∧ R.card + t/3 ≤ t-1 := by
  let D := {j ∈ range n | a (j+1) < t}
  let S := {j ∈ range n | j%2=i%2}
  have d : #D ≤ t-1 := by
    have sub : D.image (fun j => a (j+1)) ⊆ Ico 1 t := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Ico.mpr ⟨(greedy F hF j).1,(mem_filter.mp hj).2⟩
    have c := card_le_card sub
    rwa [card_image_of_injective _ (distinct F hF),Nat.card_Ico] at c
  have e := (envelope F hF (List.mem_toFinset.mpr (past (Nat.lt_succ_self i)))).2
  have m : #{j ∈ S | a (j+1) < t} + t/3 ≤ #D := by
    let f := fun j => 2*j + (1-i%2)
    have good (j : ℕ) (hj : j ∈ range (t/3)) : f j < n ∧ a (f j+1)<t ∧ f j%2 ≠ i%2 := by
      rw [mem_range] at hj
      have c := (envelope F hF (List.mem_toFinset.mpr (past (Nat.lt_succ_self (f j))))).2
      unfold f at *
      omega
    let A := {j ∈ S | a (j+1) < t}
    let B := (range (t/3)).image f
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro v hv hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact (good j hj).2.2 (mem_filter.mp (mem_filter.mp hv).1).2
    have sub : A ∪ B ⊆ D := by
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (good k hk).1,(good k hk).2.1⟩
    have card : #B = t/3 := by
      unfold B
      rw [card_image_of_injective,card_range]
      intro u v eq
      unfold f at eq
      omega
    have := card_le_card sub
    rwa [card_union_of_disjoint dis,card] at this
  dsimp only
  constructor
  · exact (minority F hF ht miss (range n) Subset.rfl
      (fun _ h _ l _ => mem_range.mpr (l.trans (mem_range.mp h)))).trans d
  have e₁ := minority F hF ht miss S (filter_subset _ _) (by
    intro j hj k l r
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (l.trans (mem_range.mp h₁)),r.trans h₂⟩)
  unfold S at e₁ m
  simp only [filter_filter] at e₁ m ⊢
  simpa only [and_comm] using (Nat.add_le_add_right e₁ (t/3)).trans (m.trans d)

/-- At a fixed stage, smaller labels of parity opposite to t must be seen
or blocked by a start of that parity in the same position class. -/
private theorem row {n i : ℕ} (t : ℕ) (hi : i ≤ n) :
    let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
    a (i+1) ≤ 2*(K.card + #{j ∈ K | j%2=i%2})+2 := by
  let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
  let R := {j ∈ K | j%2=i%2}
  let g := fun j => 2*a ((j+i)/2+1)-a (j+1)
  let f := fun k => 2*k+1+t%2
  let X := range ((a (i+1)-1)/2)
  have sub : X.image f ⊆ (K.image (fun j => a (j+1))) ∪ R.image g := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    have pk : 0 < f k ∧ f k < a (i+1) ∧ f k%2 ≠ t%2 := by
      unfold f
      have := mem_range.mp hk
      omega
    by_cases u : f k ∈ terms i
    · have m := List.mem_toFinset.mpr u
      rw [seen_eq] at m
      obtain ⟨j,hj,eq⟩ := mem_image.mp m
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨range_mono hi hj,by omega⟩,eq⟩)
    have inc : f k ∈ F i := by
      by_contra e
      exact (not_le_of_gt pk.2.1) ((greedy F hF i).2.2 _ pk.1 u e)
    rw [hF] at inc
    obtain ⟨d,hd,eq⟩ := mem_image.mp inc
    rw [mem_Icc] at hd
    rw [entry (show i-d < i by omega),entry (show i-2*d < i by omega)] at eq
    refine mem_union_right _ (mem_image.mpr ⟨i-2*d,?_,?_⟩)
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩, by omega⟩
    · unfold g
      rwa [show (i-2*d+i)/2=i-d by omega]
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have inj : Function.Injective f := by
    intro j l e
    unfold f at e
    omega
  unfold X at c
  rw [card_image_of_injective _ inj,card_range] at c
  change a (i+1) ≤ 2*(#K + #R)+2
  omega

theorem peak {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    {v : ℕ} (mem : v ∈ (terms n).toFinset) : 3*v ≤ 10*t := by
  rw [seen_eq] at mem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  rw [mem_range] at hi
  by_cases large : t < a (i+1)
  · obtain ⟨x,y⟩ := parity_budget F hF ht miss hi large
    have c := row F hF t hi.le
    dsimp only at c
    omega
  omega

private theorem prefixes {n t U p : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (small : Icc 1 (t/2) ⊆ (terms n).toFinset)
    (env : ∀ z ∈ (terms n).toFinset, 2*z ≤ U+2*t)
    (a₀ : p ≤ n) (p₂ : U+4*t ≤ 6*p+5)
    (cut : ∀ z ∈ (terms p).toFinset, 4*z ≤ U+4*t) :
    9216 * ((range n).filter (fun j => t ∈ F j)).card + 288 ≤
      4608*n + 339*U + 640*t ∧
    13824 * ((range n).filter (fun j => t ∈ F j)).card + 512 ≤
      6912*n + 427*U + 1280*t ∧
    ∃ W V : ℕ, 8*W+8*V+16*((range n).filter (fun j => t ∈ F j)).card ≤ 8*n+U ∧
      125*U+128 ≤ 9216*V+512*t ∧
      #{z ∈ (terms p).toFinset | t < z ∧ z%2 ≠ t%2} ≤ W := by
  obtain ⟨Y,ys,size,prior⟩ := witnesses F hF (n := n) ht
  rw [← size]
  let q := (U+8*t)/12
  let A := {y ∈ (terms p).toFinset | t < y}
  let C := {y ∈ (terms q).toFinset | t < y}
  have c₀ : q ≤ p := by unfold q; omega
  have sub : C ⊆ A := fun _ hy => mem_filter.mpr
    ⟨nested c₀ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have big (y : ℕ) (hy : y ∈ A) : t < y := (mem_filter.mp hy).2
  have a₁ (y : ℕ) (hy : y ∈ A) : 4*(y-t) ≤ U := by
    have := cut y (mem_filter.mp hy).1
    omega
  have c₁ (y : ℕ) (hy : y ∈ C) : 8*(y-t) ≤ U := by
    have := (envelope F hF (mem_filter.mp hy).1).2
    unfold q at this
    omega
  have back (m : ℕ) (y : ℕ) (hy : y ∈ (terms m).toFinset) (gt : t < y) (hY : y ∈ Y) :
      t < 2*y ∧ 2*y-t ∈ {z ∈ (terms m).toFinset | t < z} :=
    ⟨(prior y hY).1,mem_filter.mpr ⟨(prior y hY).2 m hy,by omega⟩⟩
  obtain ⟨u,v,v'⟩ := two_cuts A C Y t U big sub
    (fun y hy => back p y (mem_filter.mp hy).1 (big y hy))
    (fun y hy => back q y (mem_filter.mp hy).1 (big y (sub hy))) a₁ c₁
  have w := roots F hF ht miss (U := U) env A C Y
    (fun _ hy => nested a₀ (mem_filter.mp hy).1)
    (fun y hy => ⟨big y (sub hy),c₁ y hy⟩)
    (fun y hy => ⟨big y hy,a₁ y hy⟩) small ys prior
  have p₁ : p + 1 ≤ t + #A := early F hF ht (fun e => miss (terms_subset a₀ e))
  have q₁ : q + 1 ≤ t + #C := early F hF ht (fun e => miss (terms_subset (c₀.trans a₀) e))
  have q₂ : U+8*t ≤ 12*q+11 := by unfold q; omega
  have d : 125*U+128 ≤ 9216*#(C \ Y)+512*t := by linarith only [v',q₁,q₂]
  refine ⟨?_,?_,#(A \ Y),#(C \ Y),w,d,?_⟩
  · linarith only [u,v,w,p₁,q₁,p₂,q₂,Nat.zero_le (#(C \ Y))]
  · linarith only [u,d,w,p₁,p₂]
  have inj : #(A ∩ Y) ≤ #{z ∈ A | ¬ z%2 ≠ t%2} := by
    apply card_le_card_of_injOn (fun y => 2*y-t)
    · intro y hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      obtain ⟨g,h⟩ := back p y (mem_filter.mp a).1 (big y a) b
      exact mem_filter.mpr ⟨h,by dsimp only; omega⟩
    intro x hx y hy eq
    have := big x (mem_inter.mp hx).1
    have := big y (mem_inter.mp hy).1
    dsimp only at eq
    omega
  have s₁ := card_filter_add_card_filter_not (s := A) (fun z => z%2 ≠ t%2)
  have s₂ := card_sdiff_add_card_inter A Y
  have b : #{z ∈ A | z%2 ≠ t%2} ≤ #(A \ Y) := by omega
  simpa only [A,filter_filter] using b

private theorem cuts_bound {n t U : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (small : Icc 1 (t/2) ⊆ (terms n).toFinset) (h : U+2*t ≤ 3*n)
    (env : ∀ z ∈ (terms n).toFinset, 2*z ≤ U+2*t) :
    9216 * ((range n).filter (fun j => t ∈ F j)).card + 288 ≤
      4608*n + 339*U + 640*t ∧
    13824 * ((range n).filter (fun j => t ∈ F j)).card + 512 ≤
      6912*n + 427*U + 1280*t := by
  obtain ⟨u,v,_⟩ := prefixes F hF ht miss small env (p := (U+4*t)/6) (by omega) (by omega) (by
    intro z hz
    have := (envelope F hF hz).2
    omega)
  exact ⟨u,v⟩

private theorem small_target {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (small : Icc 1 (t/2) ⊆ (terms n).toFinset) :
    9178 * ((range n).filter (fun j => t ∈ F j)).card ≤ 5587*n := by
  by_cases h : 2*t ≤ 3*n
  · have c := cuts_bound F hF ht miss small (U := 3*n-2*t) (by omega) (by
      intro z hz
      have := (envelope F hF hz).2
      omega)
    have := skipped F hF ht miss
    omega
  obtain ⟨Y,ys,size,prior⟩ := witnesses F hF (n := n) ht
  rw [← size]
  have dis : Disjoint (Icc 1 (t/2)) Y := by
    apply disjoint_left.mpr
    intro y hy hz
    have := (mem_Icc.mp hy).2
    have := (prior y hz).1
    omega
  have c := card_le_card (union_subset small ys)
  rw [card_union_of_disjoint dis,Nat.card_Icc,count_terms F hF] at c
  have : n ≤ 2*(t/2) := by omega
  omega

/-- Uniform in every unused positive integer, including ones larger than n. -/
theorem uniform_bound {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n) :
    9178 * ((range n).filter (fun j => t ∈ F j)).card ≤ 5587*n := by
  let P := fun u : ℕ => 0 < u ∧ u ∉ terms n
  have hP : ∃ u, P u := ⟨t,ht,miss⟩
  let s := Nat.find hP
  have spec : 0 < s ∧ s ∉ terms n := Nat.find_spec hP
  have low (x : ℕ) (hx : 0 < x) (hs : x < s) : x ∈ (terms n).toFinset := by
    rw [List.mem_toFinset]
    exact of_not_not (fun h => (not_le_of_gt hs) (Nat.find_min' hP ⟨hx,h⟩))
  by_cases h : t < 2*s
  · apply small_target F hF ht miss
    intro x hx
    rw [mem_Icc] at hx
    exact low x hx.1 (by omega)
  have c := small_target F hF spec.1 spec.2 (by
    intro x hx
    rw [mem_Icc] at hx
    exact low x hx.1 (by omega))
  have m := skipped F hF spec.1 spec.2
  obtain ⟨Y,ys,sz,prior⟩ := witnesses F hF (n := n) ht
  have sub : Ico 1 s ⊆ (terms n).toFinset := fun x hx =>
    low x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
  have dis : Disjoint (Ico 1 s) Y := by
    apply disjoint_left.mpr
    intro y hy hz
    have := (mem_Ico.mp hy).2
    have := (prior y hz).1
    omega
  have b := card_le_card (union_subset sub ys)
  rw [card_union_of_disjoint dis,Nat.card_Ico,count_terms F hF] at b
  omega

private theorem missing {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n) :
    3591*n + 9178 ≤ 9178*t := by
  have := skipped F hF ht miss
  have := uniform_bound F hF ht miss
  omega

/-- At most u distinct positive integers of one parity fit below 2u+1. -/
private theorem colour {u : ℕ} (S : Finset ℕ)
    (bd : ∀ j ∈ S, a (j+1) ≤ 2*u)
    (same : ∀ j ∈ S, ∀ k ∈ S, a (j+1)%2 = a (k+1)%2) : #S ≤ u := by
  rw [← card_range u]
  apply card_le_card_of_injOn (fun j => (a (j+1)-1)/2)
  · intro j hj
    have := bd j hj
    have := (greedy F hF j).1
    apply mem_range.mpr
    dsimp only
    omega
  intro j hj k hk eq
  dsimp only at eq
  have := same j hj k hk
  have := (greedy F hF j).1
  have := (greedy F hF k).1
  exact distinct F hF (show a (j+1) = a (k+1) by omega)

/-- Share a single allowance for small labels across two position classes. -/
private theorem mixed {p t W : ℕ} (S : Finset ℕ)
    (cap : #{z ∈ (terms p).toFinset | t < z ∧ z%2 ≠ t%2} ≤ W)
    (opp : ∀ j ∈ S, a (j+1)%2 ≠ t%2)
    (earlyHigh : ∀ j ∈ S, t < a (j+1) → j < p) :
    #S ≤ t/2 + W := by
  let L := {j ∈ S | ¬ t < a (j+1)}
  let H := {j ∈ S | t < a (j+1)}
  have low : #L ≤ t/2 := by
    apply colour F hF
    · intro j hj
      obtain ⟨h,v⟩ := mem_filter.mp hj
      have := opp j h
      have ne : a (j+1) ≠ t := fun e => this (congrArg (fun x => x%2) e)
      omega
    intro j hj k hk
    have := opp j (mem_filter.mp hj).1
    have := opp k (mem_filter.mp hk).1
    omega
  have high : #H ≤ W := by
    apply le_trans _ cap
    apply card_le_card_of_injOn (fun j => a (j+1)) _ (distinct F hF).injOn
    intro j hj
    obtain ⟨h,v⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (past (earlyHigh j h v)),v,opp _ h⟩
  have c : #H + #L = #S := card_filter_add_card_filter_not _
  omega

/-- For the rows before p with position parity different from p,
the row bound only needs the smaller of the two earlier allowances
if the other position class carries many opposite-parity labels. -/
private theorem combine {n p t W : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (cap : #{z ∈ (terms p).toFinset | t < z ∧ z%2 ≠ t%2} ≤ W)
    (large : 2*t < a (p+1)) :
    let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
    let P := {j ∈ range p | a (j+1)%2 ≠ t%2}
    let b := #{j ∈ K | j%2=p%2}
    let y := #{j ∈ P | ¬ j%2=p%2}
    let D := {j ∈ range p | j%2 ≠ p%2}
    p ≤ 2*D.card ∧ D.card + b ≤ P.card + y + 1 + (t/2+W) := by
  let S := {j ∈ range n | j%2=p%2}
  let L := {j ∈ S | a (j+1) < t}
  let D := {j ∈ range p | j%2 ≠ p%2}
  let P := {j ∈ range p | a (j+1)%2 ≠ t%2}
  let Y := {j ∈ P | ¬ j%2=p%2}
  let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
  let R := {j ∈ K | j%2=p%2}
  have d : p ≤ 2*#D := by
    have sub : (range ((p+1)/2)).image (fun j => 2*j+(1-p%2)) ⊆ D := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    have c := card_le_card sub
    rw [card_image_of_injective,card_range] at c
    · omega
    intro j k e
    dsimp only at e
    omega
  have res : #R ≤ #L := by
    have c := minority F hF ht miss S (filter_subset _ _) (by
      intro j hj k h e
      obtain ⟨u,v⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (h.trans (mem_range.mp u)),e.trans v⟩)
    simpa only [R,L,K,S,filter_filter,and_comm] using c
  have dis : Disjoint D L := by
    apply disjoint_left.mpr
    intro j hj h
    exact (mem_filter.mp hj).2 (mem_filter.mp (mem_filter.mp h).1).2
  let T := D ∪ L
  have one : #{j ∈ T | a (j+1)%2 ≠ t%2} ≤ t/2+W := by
    refine mixed F hF _ cap (fun j h => (mem_filter.mp h).2) ?_
    intro j hj v
    rcases mem_union.mp (mem_filter.mp hj).1 with h|h
    · exact mem_range.mp (mem_filter.mp h).1
    exact False.elim (not_lt_of_gt v (mem_filter.mp h).2)
  have two : #{j ∈ T | ¬ a (j+1)%2 ≠ t%2} ≤ #P + #Y + 1 := by
    apply colour F hF
    · intro j hj
      rcases mem_union.mp (mem_filter.mp hj).1 with h|h
      · obtain ⟨u,v⟩ := mem_filter.mp h
        have r : a (j+1) ≤ 2*(#P + #{k ∈ P | k%2=j%2})+2 :=
          row F hF t (mem_range.mp u).le
        have sub : {k ∈ P | k%2=j%2} ⊆ Y := by
          intro k hk
          obtain ⟨e,f⟩ := mem_filter.mp hk
          exact mem_filter.mpr ⟨e,fun c => v (f.symm.trans c)⟩
        have := card_le_card sub
        omega
      have r : a (p+1) ≤ 2*(#P + #{k ∈ P | k%2=p%2})+2 := row F hF t le_rfl
      have := card_filter_le P (fun k => k%2=p%2)
      have := (mem_filter.mp h).2
      omega
    intro j hj k hk
    exact (not_not.mp (mem_filter.mp hj).2).trans (not_not.mp (mem_filter.mp hk).2).symm
  have ct := card_filter_add_card_filter_not (s := T) (fun j => a (j+1)%2 ≠ t%2)
  have all : #T = #D + #L := card_union_of_disjoint dis
  refine ⟨d,?_⟩
  change #D + #R ≤ #P + #Y + 1 + (t/2+W)
  omega

/-- At the first crossing of the midpoint between t and the peak M,
the scarce early labels control both the crossing row and the other class. -/
private theorem crossing {n p t M : ℕ} (ht : 0 < t) (miss : t ∉ terms n)
    (small : Icc 1 (t/2) ⊆ (terms n).toFinset)
    (env : ∀ z ∈ (terms n).toFinset, z ≤ M) (hM : M ∈ (terms n).toFinset)
    (high : 63*t < 20*M) (hp : p < n) (jump : M+t < 2*a (p+1))
    (before : ∀ j < p, 2*a (j+1) ≤ M+t) :
    5385*(n+1)+3020 ≤ 13238*t := by
  have hp₁ := (envelope F hF (List.mem_toFinset.mpr (past (Nat.lt_succ_self p)))).2
  let U := 2*M-2*t
  have e : U + 2*t = 2*M := by unfold U; omega
  obtain ⟨_,c,W,V,pack,tail,cap⟩ := prefixes F hF ht miss small (U := U)
    (fun z hz => by have := env z hz; omega) hp.le (by omega) (by
      intro z hz
      rw [seen_eq] at hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have := before j (mem_range.mp hj)
      omega)
  have skip := skipped F hF ht miss
  have wv : 4*W+4*V+4*n+8 ≤ M+7*t := by omega
  have cut : 6912*n+14336 ≤ 14250*t+854*M := by omega
  have vc : 250*M+128 ≤ 9216*V+762*t := by omega
  let K := {j ∈ range n | a (j+1)%2 ≠ t%2}
  let P := {j ∈ range p | a (j+1)%2 ≠ t%2}
  let Y := {j ∈ P | ¬ j%2=p%2}
  let J := {j ∈ P | j%2=p%2}
  let D := {j ∈ range p | j%2 ≠ p%2}
  let R := {j ∈ K | j%2=p%2}
  have pcap : #P ≤ t/2+W := mixed F hF P cap (fun j h => (mem_filter.mp h).2)
    (fun _ h _ => mem_range.mp (mem_filter.mp h).1)
  have r : a (p+1) ≤ 2*(#P + #J)+2 := row F hF t le_rfl
  have split : #J + #Y = #P := card_filter_add_card_filter_not _
  have kcap : #K ≤ t-1 := (parity_budget F hF ht miss hp (by omega)).1
  obtain ⟨d,s⟩ := combine F hF ht miss cap (by omega : 2*t < a (p+1))
  change p ≤ 2*#D at d
  change #D + #R ≤ #P + #Y + 1 + (t/2+W) at s
  rw [seen_eq] at hM
  obtain ⟨i,hi,im⟩ := mem_image.mp hM
  change a (i+1) = M at im
  let I := {j ∈ K | j%2=i%2}
  have ip : a (i+1) ≤ 2*(#K + #I)+2 := row F hF t (mem_range.mp hi).le
  by_cases parity : i%2 = p%2
  · have b : #I = #R := by unfold I R; rw [parity]
    have d₁ : M+t ≤ 6*#D+1 := by omega
    have s₁ : 2*#D+2*#R ≤ 2*#P+2*#Y+t+2*W+2 := by omega
    have p₁ : 2*#P ≤ t+2*W := by omega
    have r₁ : M+t ≤ 4*#P+4*#J+3 := by omega
    have m₁ : M ≤ 2*t+2*#R := by omega
    linarith only [d₁,s₁,p₁,r₁,m₁,split,wv,cut,vc]
  have sub : J ⊆ K := by
    intro j hj
    obtain ⟨a,_⟩ := mem_filter.mp hj
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨range_mono hp.le b,c⟩
  have dis : Disjoint J I := by
    apply disjoint_left.mpr
    intro j hj hi
    exact parity ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have size := card_le_card (union_subset sub (show I ⊆ K from filter_subset _ _))
  rw [card_union_of_disjoint dis] at size
  omega

private theorem strong_missing {n t : ℕ} (ht : 0 < t) (miss : t ∉ terms n) :
    5385*(n+1)+3020 ≤ 13238*t := by
  by_cases h : 20*t ≤ 9*n
  · have small : Icc 1 (t/2) ⊆ (terms n).toFinset := by
      intro u hu
      rw [mem_Icc] at hu
      rw [List.mem_toFinset]
      by_contra e
      have := missing F hF hu.1 e
      omega
    by_cases big : ∀ z ∈ (terms n).toFinset, 20*z ≤ 63*t
    · have c := cuts_bound F hF ht miss small (U := 43*t/10) (by omega) (by
        intro z hz
        have := big z hz
        omega)
      have := skipped F hF ht miss
      omega
    push Not at big
    obtain ⟨z,hz,hz'⟩ := big
    let X := (terms n).toFinset
    have ne : X.Nonempty := ⟨z,hz⟩
    let M := X.max' ne
    have top : ∀ z ∈ X, z ≤ M := fun z h => le_max' X z h
    have mem : M ∈ (terms n).toFinset := max'_mem X ne
    have high : 63*t < 20*M := by have := top z hz; omega
    have ex : ∃ i, i < n ∧ M+t < 2*a (i+1) := by
      rw [seen_eq] at mem
      obtain ⟨i,hi,eq⟩ := mem_image.mp mem
      change a (i+1) = M at eq
      exact ⟨i,mem_range.mp hi,by omega⟩
    let p := Nat.find ex
    have spec : p < n ∧ M+t < 2*a (p+1) := Nat.find_spec ex
    apply crossing F hF ht miss small top mem high spec.1 spec.2
    intro j hj
    exact le_of_not_gt (fun e => not_le_of_gt hj (Nat.find_min' ex ⟨hj.trans spec.1,e⟩))
  have := missing F hF ht miss
  omega

end

/-- Improvement of Hegarty's Theorem 3.3. -/
theorem lower_bound {m : ℕ} (hm : 0 < m) : 3591*m + 5587 ≤ 9178*a m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let G := fun j => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  have u := greedy G (fun _ => rfl) n
  rw [Nat.mul_succ, Nat.add_assoc]
  exact missing G (fun _ => rfl) u.1 u.2.1

/-- A stronger bound using position parity as well as the two cuts. -/
theorem improved_lower {m : ℕ} (hm : 0 < m) : 5385*m+3020 ≤ 13238*a m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let G := fun j => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  have u := greedy G (fun _ => rfl) n
  exact strong_missing G (fun _ => rfl) u.1 u.2.1

/-- Labels still missing at m but first seen by twice their own value. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ m ≥ N,
    L * #{t ∈ Ioc (m/2) m | t ∉ terms m ∧ t ∈ terms (2*t)} ≤ m

/-- Labels first seen after twice their own value, up to the proved deadline. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ m ≥ N,
    L * #{t ∈ Ioc (m/2) m | t ∉ terms (2*t) ∧ t ∈ terms ((13238*t-3020)/5385)} ≤ m

theorem deadline {t : ℕ} (ht : 0 < t) :
    t ∈ terms ((13238*t-3020)/5385) := by
  let G := fun j => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  by_contra e
  have := strong_missing G (fun _ => rfl) ht e
  omega

/-- Both time windows suffice to bound all earlier holes, with additive
slack to allow arbitrary behaviour on an initial segment. -/
private theorem holes (h : H1) (g : H2) (L : ℕ) :
    ∃ C : ℕ, ∀ m, L * #{t ∈ Icc 1 m | t ∉ terms m} ≤ m+C := by
  obtain ⟨N,hN⟩ := h (4*L)
  obtain ⟨M,hM⟩ := g (4*L)
  refine ⟨L*(N+M),?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 0
    · subst m; simp
    by_cases e : N+M ≤ m
    · let A := {t ∈ Icc 1 (m/2) | t ∉ terms (m/2)}
      let B := {t ∈ Ioc (m/2) m | t ∉ terms m ∧ t ∈ terms (2*t)}
      let D := {t ∈ Ioc (m/2) m | t ∉ terms (2*t) ∧ t ∈ terms ((13238*t-3020)/5385)}
      have sub : {t ∈ Icc 1 m | t ∉ terms m} ⊆ A ∪ (B ∪ D) := by
        intro t ht
        obtain ⟨hy,miss⟩ := mem_filter.mp ht
        obtain ⟨l,u⟩ := mem_Icc.mp hy
        by_cases a₀ : t ≤ m/2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨l,a₀⟩,
            fun hy => miss (terms_subset (by omega : m/2 ≤ m) hy)⟩)
        apply mem_union_right
        have mid := mem_Ioc.mpr ⟨lt_of_not_ge a₀,u⟩
        by_cases a₁ : t ∈ terms (2*t)
        · exact mem_union_left _ (mem_filter.mpr ⟨mid,miss,a₁⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mid,a₁,deadline l⟩)
      have bd := (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le B D) _))
      have a₁ : L*#A ≤ m/2 + L*(N+M) := ih _ (by omega)
      have a₂ : 4*L*#B ≤ m := hN m (by omega)
      have a₃ : 4*L*#D ≤ m := hM m (by omega)
      rw [Nat.mul_assoc] at a₂ a₃
      apply (Nat.mul_le_mul_left L bd).trans
      rw [Nat.mul_add,Nat.mul_add]
      omega
    have z := card_filter_le (Icc 1 m) (fun t => t ∉ terms m)
    rw [Nat.card_Icc] at z
    exact (Nat.mul_le_mul_left L (z.trans (by omega : m+1-1 ≤ N+M))).trans (Nat.le_add_left _ _)

section
include hF

private theorem grid (n h L C : ℕ) (pos : 0 < h)
    (tail : ∀ m, L * #{t ∈ Icc 1 m | t ∉ terms m} ≤ m+C) :
    ∃ E : Finset ℕ, L * #E ≤ (n/h+2)*(2*(n+h+C)) ∧
      ∀ i < n, a (i+1) ∉ E → a (i+1) ≤ i+h ∧ i ≤ a (i+1)+h := by
  let b := fun k => (terms k).toFinset
  let seg := fun k => Icc 1 k
  let M := fun k => (seg k \ b k) ∪ (b k \ seg k)
  have one (k : ℕ) : L * #(M k) ≤ 2*(k+C) := by
    have same : #(b k \ seg k) = #(seg k \ b k) := by
      rw [card_sdiff,card_sdiff,inter_comm]
      simp [b,seg,count_terms F hF,Nat.card_Icc]
    have h₁ : L * #(seg k \ b k) ≤ k+C := by
      have eq : seg k \ b k = {t ∈ Icc 1 k | t ∉ terms k} := by
        ext
        simp [seg,b]
      rw [eq]
      exact tail k
    apply (Nat.mul_le_mul_left L (card_union_le _ _)).trans
    rw [same,Nat.mul_add]
    omega
  let R := range (n/h+2)
  let E := R.biUnion fun j => M (j*h)
  refine ⟨E,?_,?_⟩
  · apply (Nat.mul_le_mul_left L (card_biUnion_le (s := R) (t := fun j => M (j*h)))).trans
    rw [Finset.mul_sum]
    apply le_trans (b := ∑ _j ∈ R, 2*(n+h+C))
    · apply sum_le_sum
      intro j hj
      have l : j ≤ n/h + 1 := Nat.le_of_lt_succ (mem_range.mp hj)
      have v : j*h ≤ n+h := by
        have := Nat.mul_le_mul_right h l
        rw [Nat.add_mul,one_mul] at this
        exact this.trans (Nat.add_le_add_right (Nat.div_mul_le_self n h) _)
      exact (one _).trans (by omega)
    simp [R]
  intro i hi good
  have cut (j : ℕ) (hj : j ∈ R) : a (i+1) ∈ terms (j*h) ↔ a (i+1) ∈ Icc 1 (j*h) := by
    have ne : a (i+1) ∉ M (j*h) := fun g => good (mem_biUnion.mpr ⟨j,hj,g⟩)
    simp only [M,b,seg,mem_union,mem_sdiff,List.mem_toFinset] at ne
    tauto
  have bd : i/h ≤ n/h := Nat.div_le_div_right hi.le
  have l := Nat.div_mul_le_self i h
  have u : i < (i/h+1)*h := by
    have z : i < h * (i/h+1) := (Nat.div_lt_iff_lt_mul pos).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
    rwa [Nat.mul_comm]
  have lo : a (i+1) ∉ Icc 1 (i/h*h) := by
    intro e
    have mem := (cut (i/h) (mem_range.mpr (by omega))).mpr e
    exact (greedy F hF i).2.1 (terms_subset l mem)
  have up := (cut (i/h+1) (mem_range.mpr (by omega))).mp (past u)
  rw [mem_Icc] at up lo
  rw [Nat.add_mul,one_mul] at u up
  omega

private theorem hit_count {n t h : ℕ} (ht : 0 < t) (E : Finset ℕ)
    (near : ∀ i < n, a (i+1) ∉ E → a (i+1) ≤ i+h ∧ i ≤ a (i+1)+h) :
    ((range n).filter (fun j => t ∈ F j)).card ≤ 2*#E + 6*h+1 := by
  obtain ⟨r,p,hr,hp,hi,he,i₁,i₂⟩ := select_pairs F hF (n := n) ht
  let D := (range n).filter (fun j => t ∈ F j)
  have cap (v : ℕ → ℕ) (inj : Set.InjOn (fun i => a (v i+1)) ↑D) :
      #{i ∈ D | a (v i+1) ∈ E} ≤ #E := by
    apply card_le_card_of_injOn (fun i => a (v i+1))
    · exact fun _ h => (mem_filter.mp h).2
    exact inj.mono (fun _ h => (mem_filter.mp h).1)
  let A := {j ∈ D | a (p j+1) ∈ E}
  let B := {j ∈ D | a (r j+1) ∈ E}
  have sub : D ⊆ A ∪ B ∪ Icc (t-3*h) (t+3*h) := by
    intro j hj
    by_cases u : a (p j+1) ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,u⟩))
    by_cases v : a (r j+1) ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,v⟩))
    have l := (hp j hj).trans (mem_range.mp (mem_filter.mp hj).1)
    have b₁ := near _ l u
    have b₂ := near _ ((hr j hj).trans l) v
    have := hi j hj
    have := he j hj
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have b : #A+#B ≤ #E+#E := Nat.add_le_add (cap p i₁) (cap r i₂)
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at c
  have := card_union_le A B
  change #D ≤ _
  omega

end

/-- In the reverse direction, sublinear blocking pushes every missing
label to the right edge, uniformly. -/
private theorem front (h : OMA.R_oeis_a094870_R1.H2) (L : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ t : ℕ, 0 < t → t ∉ terms m → L*(m+1-t) ≤ m := by
  obtain ⟨N,b⟩ := h (1 / (2*((L:ℝ)+1))) (by positivity)
  refine ⟨N+1,?_⟩
  intro m hm t ht miss
  let G := fun j => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  let D := (range m).filter (fun j => t ∈ G j)
  have u : (#D:ℝ) ≤ 1 / (2*((L:ℝ)+1)) * (m+1) := b m (by omega) t ht miss
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at u
  have v : #D * (2*(L+1)) ≤ m+1 := by exact_mod_cast u
  have s : m+1 ≤ t + #D := skipped G (fun _ => rfl) ht miss
  apply (Nat.mul_le_mul_left L (show m+1-t ≤ #D by omega)).trans
  nlinarith [show 1 ≤ m by omega]

/-- The two windows are necessary as well. In fact the later window
must eventually be empty, although the reduction asks only for density zero. -/
theorem converse (h : OMA.R_oeis_a094870_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro L
    obtain ⟨N,b⟩ := front h L
    refine ⟨N,?_⟩
    intro m hm
    by_cases e : L = 0
    · simp [e]
    have sub : {t ∈ Ioc (m/2) m | t ∉ terms m ∧ t ∈ terms (2*t)} ⊆ Ioc (m-m/L) m := by
      intro t ht
      obtain ⟨hy,miss,_⟩ := mem_filter.mp ht
      obtain ⟨l,u⟩ := mem_Ioc.mp hy
      have c := b m hm t (by omega) miss
      have d : m+1-t ≤ m/L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by
        rw [Nat.mul_comm]
        exact c)
      exact mem_Ioc.mpr ⟨by omega,u⟩
    have c := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_sub_self (Nat.div_le_self m L)] at c
    exact (Nat.mul_le_mul_left L c).trans
      (Nat.mul_div_le m L)
  intro L
  obtain ⟨N,b⟩ := front h 2
  refine ⟨N,?_⟩
  intro m hm
  have empty : {t ∈ Ioc (m/2) m | t ∉ terms (2*t) ∧ t ∈ terms ((13238*t-3020)/5385)} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hy,miss,_⟩ := mem_filter.mp ht
    have l := (mem_Ioc.mp hy).1
    have := b (2*t) (by omega) t (by omega) miss
    omega
  rw [empty,card_empty,Nat.mul_zero]
  exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_oeis_a094870_R1.H2 := by
  intro h g ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (15/ε)
  have e : 15 < ε*(k:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hk
  have pos : 0 < k := by
    have pk : (0:ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast pk
  let L := (k+2)*(6*k)
  obtain ⟨C,hC⟩ := holes h g L
  refine ⟨C+k,?_⟩
  intro n hn t ht _miss
  let G := fun j => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  let r := n/k+1
  have pr : 0 < r := Nat.succ_pos _
  have rn : r ≤ n+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have nr : n/r ≤ k := by
    have w : n < r*k := (Nat.div_lt_iff_lt_mul pos).mp (by unfold r; omega)
    rw [Nat.mul_comm] at w
    exact le_of_lt ((Nat.div_lt_iff_lt_mul pr).mpr w)
  have ub : k*r ≤ n+k := by
    unfold r
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n k) _
  obtain ⟨E,size,close⟩ := grid G (fun _ => rfl) n r L C pr hC
  have cap : k * #E ≤ n := by
    have big : L * #E ≤ (k+2)*(6*n) :=
      size.trans (Nat.mul_le_mul (by omega) (by omega))
    unfold L at big
    rw [Nat.mul_assoc,Nat.mul_assoc] at big
    have small := Nat.le_of_mul_le_mul_left big (by omega : 0 < k+2)
    omega
  let D := (range n).filter (fun j => t ∈ G j)
  have bound : k * #D ≤ 15*n := by
    have a₁ := Nat.mul_le_mul_left k (hit_count G (fun _ => rfl) ht E close)
    change k * #D ≤ _ at a₁
    linarith only [a₁,ub,cap,show k ≤ n by omega]
  change (#D:ℝ) ≤ ε*(n+1)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : (0:ℝ) < k)
  have j : (k:ℝ) * #D ≤ 15*(n:ℝ) := by exact_mod_cast bound
  calc
    _ ≤ 15*((n:ℝ)+1) := by linarith
    _ ≤ ε*k*((n:ℝ)+1) := mul_le_mul_of_nonneg_right e.le (by positivity)
    _ = _ := by ring

end OMA.R_oeis_a094870_R1_H2_R1
