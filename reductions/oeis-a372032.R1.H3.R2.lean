import OMAReductions.R_oeis_a372032_R1

/-!
# A372032. Count missing labels at four positions in the greedy XOR sequence

Credit: @billylubanski with Codex (GPT-6).
Source: https://oeis.org/A372032, conjecture of Rémy Sigrist.
Statement by Sudharsan Rajendiran. Parent reduction by @er3s56.
The adjacent intervals and several prefix lemmas come from @flash631,
whose R1 on this step uses a lower bound on each left child.
The two entry lemmas from @longvvy are marked below.

Let Cj = [jB,(j+1)B), where B is a power of two. Suppose F and G
are the holes in C1 and C5 after position 2N+1. For every x in
F XOR G the parent label x belongs to C4. If processed in the
chosen window, that parent could have selected a member of F,
so its actual left child is below 2B. A choice below B uses a
second, late C4 label. A choice in C1 fills an earlier hole in C1.
Injectivity bounds the total cost of both kinds of choices.

The theorem two_holes proves a sumset bound for arbitrary cuts.
Here N=6B, and the earlier target holes are measured at position
4B+1. The two hypotheses bound the cost of exceptional parents and
early holes separately. They allow both kinds of exception. A mask
calculation in the kernel proves that every label from 1 through
255 has appeared by position 499.
-/

namespace OMA.R_oeis_a372032_R1_H3_R2

open OMA.S_oeis_a372032
open OMA.R_oeis_a372032_R1 (same_entry prefix_facts positive_injective)
open Finset

-- Credit: @flash631 for the adjacent blocks and the prefix and partner lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/14857f0bfe4d5d7c040603a792dc054519c120e3/reductions/oeis-a372032.R1.H3.R1.lean
lemma extend_prefix {m k N : ℕ} (hk : k ≤ N) (h : m ∈ terms k) : m ∈ terms N := by
  induction N, hk using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    change m ∈ terms j ++ _
    exact List.mem_append_left _ ih

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a372032.R1.H2.lean#L7-L20 (via LTS Wiki)
private lemma choose_eq_a_even (k : ℕ) :
    a (2 * k + 2) = choose (terms k) (k + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen1 : (terms (k + 1)).length = 2 * (k + 1) + 1 := (prefix_facts (k + 1)).1
  have hidx : 2 * k + 1 < (terms (k + 1)).length := by omega
  have hle : k + 1 ≤ 2 * k + 2 := by omega
  change (terms (2 * k + 2)).getD (2 * k + 1) 0 = choose (terms k) (k + 1)
  rw [same_entry hle hidx]
  have hstep : terms (k + 1) = terms k ++ [choose (terms k) (k + 1),
      op (choose (terms k) (k + 1)) ((terms k).getD k 0)] := rfl
  rw [hstep, List.getD_eq_getElem _ 0 (by simpa [hstep] using hidx)]
  have hlen' : (terms k).length ≤ 2 * k + 1 := by omega
  rw [List.getElem_append_right hlen']
  simp [hlen]

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a372032.R1.H2.lean#L22-L30 (via LTS Wiki)
private lemma getD_terms_eq_a (k i : ℕ) (hi : i < (terms k).length) :
    (terms k).getD i 0 = a (i + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen_i : (terms (i + 1)).length = 2 * (i + 1) + 1 := (prefix_facts (i + 1)).1
  have hii : i < (terms (i + 1)).length := by omega
  change (terms k).getD i 0 = (terms (i + 1)).getD i 0
  rcases le_or_gt k (i + 1) with hki | hik
  · exact (same_entry hki hi).symm
  · exact same_entry hik.le hii

lemma position_bound {m N : ℕ} (h : m ∈ terms N) :
    ∃ n : ℕ, n + 1 ≤ 2 * N + 1 ∧ a (n + 1) = m := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨n, ?_, ?_⟩
  · rw [(prefix_facts N).1] at hn
    omega
  · rw [← getD_terms_eq_a N n hn, List.getD_eq_getElem _ 0 hn]

/-- If a row has passed a still missing value, the positive partner
for that value must have been used before that row. -/
lemma used_partner {m i N : ℕ} (hm : 0 < m) (hi : 1 ≤ i) (hiN : i ≤ N + 1)
    (absent : m ∉ terms N) (hleft : m < a (2 * i)) (hp : 0 < m ^^^ a i) :
    m ^^^ a i ∈ terms N := by
  obtain _ | k := i
  · omega
  have hm0 : m ∉ terms k := fun h => absent (extend_prefix (by omega) h)
  have ha : (terms k).getD k 0 = a (k + 1) := by
    apply getD_terms_eq_a
    rw [(prefix_facts k).1]
    omega
  have hd : m ^^^ a (k + 1) ≠ m := by
    intro h
    have h0 : a (k + 1) = 0 := by
      calc
        a (k + 1) = m ^^^ (m ^^^ a (k + 1)) := by simp
        _ = 0 := by rw [h, Nat.xor_self]
    have hpos : 1 ≤ a (k + 1) := positive_injective.1 hi
    omega
  apply extend_prefix (show k ≤ N by omega)
  by_contra free
  apply hleft.not_ge
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, choose_eq_a_even]
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel, op, ha]
  exact ⟨hm, hm0, hp, free, hd⟩

/-- The child on the right has the specified XOR label. -/
lemma second_child (i : ℕ) (hi : 1 ≤ i) :
    a (2 * i + 1) = a (2 * i) ^^^ a i := by
  obtain _ | k := i
  · omega
  have h := (prefix_facts k).1
  have hx := (prefix_facts (k+1)).1
  have hp := getD_terms_eq_a k k (by omega)
  have hy := getD_terms_eq_a (k+1) (2*k+2) (by omega)
  rw [show 2*(k+1) = 2*k+2 by omega, ← hy, choose_eq_a_even]
  change (terms k ++ [choose (terms k) (k+1),
    op (choose (terms k) (k+1)) ((terms k).getD k 0)]).getD _ _ = _
  rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega)]
  simp [h, op]
  simpa using hp

lemma before_cut {i n : ℕ} (hi : 1 ≤ i) (ht : i ≤ 2*n+1) :
    a i ∈ terms n := by
  obtain _ | k := i
  · omega
  have h : k < (terms n).length := by rw [(prefix_facts n).1]; omega
  rw [← getD_terms_eq_a n k h,List.getD_eq_getElem _ 0 h]
  exact List.getElem_mem h

lemma after_cut {i n : ℕ} (ht : 2*n+1 < i) :
    a i ∉ terms n := by
  intro hin
  obtain ⟨k, hk, he⟩ := position_bound hin
  have := positive_injective.2 (show 1 ≤ k+1 by omega) (show 1 ≤ i by omega) he
  omega

lemma div_block {x B j : ℕ} (hb : 0 < B) :
    x ∈ Ico (j*B) ((j+1)*B) ↔ x / B = j := by
  rw [mem_Ico, ← Nat.le_div_iff_mul_le hb, ← Nat.div_lt_iff_lt_mul hb]
  omega

/-- A row taking a label below the target interval has to spend a
different label of the parent block beyond the parent cutoff. -/
lemma pay_rows (e J L N : ℕ) (rows : Finset ℕ)
    (hj : J ≤ L) (hN : N ≤ 2*L+1)
    (times : ∀ i ∈ rows, L < i ∧ i ≤ N)
    (band : ∀ i ∈ rows, a i / 2^e = 4)
    (small : ∀ i ∈ rows, a (2*i) < 2 * 2^e) :
    let B := 2^e
    let C := Ico B (2*B)
    let F := C \ (terms N).toFinset
    let H := C \ (terms J).toFinset
    let U := Ico (4*B) (5*B) \ (Icc 1 N).image a
    rows.card ≤ U.card + (H \ F).card := by
  intro B C F H U
  let charge := fun i : ℕ => if a (2*i) < B then 2*i+1 else 2*i
  have ctimes (i : ℕ) : 2*i ≤ charge i ∧ charge i ≤ 2*i+1 := by
    dsimp only [charge]
    split <;> omega
  have hb : 0 < B := pow_pos (by decide) _
  apply le_trans _ (card_union_le U (H \ F))
  apply card_le_card_of_injOn (fun i => a (charge i))
  · intro i hi
    obtain ⟨hlt, hle⟩ := times i hi
    have ip : 1 ≤ i := by omega
    change a (charge i) ∈ U ∪ (H \ F)
    by_cases lo : a (2*i) < B
    · have hc : charge i = 2*i+1 := if_pos lo
      rw [hc]
      apply mem_union_left
      apply mem_sdiff.mpr
      constructor
      · apply (div_block (j := 4) hb).mpr
        have hz := Nat.div_eq_of_lt lo
        change a (2*i) / 2^e = 0 at hz
        change a (2*i+1) / 2^e = 4
        rw [second_child _ ip,Nat.xor_div_two_pow,hz,Nat.zero_xor,band i hi]
      · intro he
        obtain ⟨j,hj',eq⟩ := mem_image.mp he
        obtain ⟨h1, h2⟩ := mem_Icc.mp hj'
        have := positive_injective.2 h1 (show 1 ≤ 2*i+1 by omega) eq
        omega
    · have hc : charge i = 2*i := if_neg lo
      rw [hc]
      apply mem_union_right
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt lo, small i hi⟩, ?_⟩, ?_⟩
      · rw [List.mem_toFinset]
        exact after_cut (by omega)
      · intro hin
        exact (mem_sdiff.mp hin).2 (List.mem_toFinset.mpr (before_cut (by omega) (by omega)))
  · intro i hi j hk he
    have ti := times i hi
    have tj := times j hk
    have ci := ctimes i
    have cj := ctimes j
    have := positive_injective.2 (show 1 ≤ charge i by omega) (show 1 ≤ charge j by omega) he
    omega

/-- Count distinct XORs of two sets of holes. Each parent in the
middle window must use a small left label. That choice either fills an
earlier hole in the target band or costs a second late parent label. -/
theorem two_holes (e J L N : ℕ) (hj : J ≤ L) (hl : L ≤ N) (hn : N ≤ 2*L+1) :
    let B := 2^e
    let F := Ico B (2*B) \ (terms N).toFinset
    let G := Ico (5*B) (6*B) \ (terms N).toFinset
    let H := Ico B (2*B) \ (terms J).toFinset
    let X := Ico (4*B) (5*B)
    let U := X \ (Icc 1 N).image a
    let V := X ∩ (Icc 1 L).image a
    F.card + (image₂ (fun x y : ℕ => x ^^^ y) F G).card ≤ H.card + 2*U.card + V.card := by
  intro B F G H X U V
  let S := image₂ (fun x y : ℕ => x ^^^ y) F G
  let rows := (Ioc L N).filter (fun i => a i ∈ S)
  have hb : 0 < B := pow_pos (by decide) _
  have band : ∀ z ∈ S, z ∈ X := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
    have h1 : x / 2^e = 1 := (div_block (j := 1) hb).mp (by simpa using (mem_sdiff.mp hx).1)
    have h5 : y / 2^e = 5 := (div_block (j := 5) hb).mp (mem_sdiff.mp hy).1
    apply (div_block (j := 4) hb).mpr
    change (x ^^^ y) / 2^e = 4
    rw [Nat.xor_div_two_pow, h1, h5]
    decide
  have loc : S ⊆ (U ∪ V) ∪ (rows.image a) := by
    intro z hz
    have hz' := band z hz
    by_cases notYet : z ∈ (Icc 1 N).image a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp notYet
      obtain ⟨hi1, hin⟩ := mem_Icc.mp hi
      by_cases early : i ≤ L
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
          ⟨hz', mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi1,early⟩,rfl⟩⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨lt_of_not_ge early,hin⟩,hz⟩,rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hz', notYet⟩))
  have times : ∀ i ∈ rows, L < i ∧ i ≤ N := fun i hi => mem_Ioc.mp (mem_filter.mp hi).1
  have small : ∀ i ∈ rows, a (2*i) < 2*B := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := times i hi
    obtain ⟨x,hx,y,hy,eq⟩ := mem_image₂.mp (mem_filter.mp hi).2
    have xbounds := mem_Ico.mp (mem_sdiff.mp hx).1
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    have ybounds := mem_Ico.mp hy1
    change x ^^^ y = a i at eq
    have hxy : x ^^^ a i = y := by rw [← eq]; simp
    have abs : x ∉ terms N := fun h => (mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
    by_contra! hlo'
    have used := used_partner (m := x) (i := i) (N := N) (by omega)
      (by omega) (by omega) abs (by omega) (by omega)
    exact hy2 (List.mem_toFinset.mpr (hxy ▸ used))
  have inband : ∀ i ∈ rows, a i / 2^e = 4 := fun i hi =>
    (div_block (j := 4) hb).mp (band _ (mem_filter.mp hi).2)
  have bound : rows.card ≤ U.card + (H \ F).card := pay_rows e J L N rows hj hn times inband small
  have sub : F ⊆ H := by
    intro x hx
    obtain ⟨hb', hx⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hb', fun he => hx (List.mem_toFinset.mpr
      (extend_prefix (hj.trans hl) (List.mem_toFinset.mp he)))⟩
  have ha := card_sdiff_add_card_eq_card sub
  have hc := (card_le_card loc).trans (card_union_le (U ∪ V) (rows.image a))
  have hu := card_union_le U V
  have hr : (rows.image a).card ≤ rows.card := card_image_le
  change F.card + S.card ≤ _
  omega

/-- If the adjacent gaps can pay for all early target holes and
the two types of parent defect, the entire target interval is filled.
No inductive assumption of completeness below the interval is needed. -/
theorem covered (e J L N : ℕ) (hj : J ≤ L) (hl : L ≤ N) (hn : N ≤ 2*L+1) :
    let B := 2^e
    let G := Ico (5*B) (6*B) \ (terms N).toFinset
    let H := Ico B (2*B) \ (terms J).toFinset
    let X := Ico (4*B) (5*B)
    let U := X \ (Icc 1 N).image a
    let V := X ∩ (Icc 1 L).image a
    H.card + 2*U.card + V.card ≤ G.card →
    ∀ m ∈ Ico B (2*B), m ∈ terms N := by
  intro B G H X U V gap m hm
  by_contra miss
  let F := Ico B (2*B) \ (terms N).toFinset
  have hfm : m ∈ F := mem_sdiff.mpr ⟨hm, fun he => miss (List.mem_toFinset.mp he)⟩
  have hf := card_pos.mpr (show F.Nonempty from ⟨m, hfm⟩)
  have hi : G.card ≤ (image₂ (fun x y : ℕ => x ^^^ y) F G).card := by
    apply card_le_card_of_injOn (fun y => m ^^^ y)
    · exact fun y hy => mem_image₂.mpr ⟨m, hfm, y, hy, rfl⟩
    · exact fun _ _ _ _ he => Nat.xor_right_inj.mp he
  have hi' : F.card + (image₂ (fun x y : ℕ => x ^^^ y) F G).card ≤
      H.card + 2*U.card + V.card := two_holes e J L N hj hl hn
  omega

lemma greedy_bit (k b w n : ℕ) (bits : ∀ x : ℕ, w.testBit x = true ↔ x = 0 ∨ x ∈ terms k)
    (ok : (List.range n).find? (fun x =>
        !(w.testBit x || w.testBit (x ^^^ (terms k).getD k 0))) = some b) :
    terms (k+1) = terms k ++ [b,b ^^^ (terms k).getD k 0] := by
  let p := (terms k).getD k 0
  let T := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 0 < x ^^^ p ∧ x ^^^ p ∉ terms k ∧ x ^^^ p ≠ x}
  have guard (x : ℕ) :
      (!(w.testBit x || w.testBit (x ^^^ p))) = true ↔ x ∈ T := by
    have hp : 0 < p := by
      have len : k < (terms k).length := by rw [(prefix_facts k).1]; omega
      have mem : p ∈ terms k := by
        dsimp only [p]
        rw [List.getD_eq_getElem _ 0 len]
        exact List.getElem_mem len
      exact (prefix_facts k).2.2 p mem
    have hne : x ^^^ p ≠ x := by
      intro h
      have h0 : p = 0 := calc
        p = x ^^^ (x ^^^ p) := by simp
        _ = 0 := by rw [h, Nat.xor_self]
      omega
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, bits, bits]
    change ¬(_ ∨ _) ↔ 0 < x ∧ x ∉ terms k ∧ 0 < x ^^^ p ∧ x ^^^ p ∉ terms k ∧ x ^^^ p ≠ x
    simp [not_or, Nat.pos_iff_ne_zero, hne, and_assoc]
  obtain ⟨h,_,minim⟩ := List.find?_range_eq_some.mp ok
  have hb := (guard b).mp h
  have hchoose : choose (terms k) (k+1) = b := by
    change sInf T = b
    refine le_antisymm (Nat.sInf_le hb) (le_of_not_gt ?_)
    intro hlt
    have hm := (guard _).mpr (Nat.sInf_mem (s := T) ⟨b,hb⟩)
    have hf := minim _ hlt
    dsimp only [p] at hm
    rw [hm] at hf
    contradiction
  change terms k ++ [choose (terms k) (k+1),op (choose (terms k) (k+1)) p] = _
  rw [hchoose]
  rfl

/-- The mask records precisely the used labels and zero, the forbidden
label. The list is stored backwards. Its middle entry is unchanged. -/
lemma replay (t n m : ℕ) (hm : 0 < m) (lt : m < n) :
  let step := fun (k : ℕ) (s : ℕ × List ℕ) =>
    let p := s.2.getD k 0
    if s.1 = 0 then (0, []) else
    match (List.range (4*k+6)).find? (fun x =>
        !(s.1.testBit x || s.1.testBit (x ^^^ p))) with
    | none => (0, [])
    | some x => ((s.1 ||| 2^x) ||| 2^(x ^^^ p), (x ^^^ p) :: x :: s.2)
  let run := Nat.rec (motive := fun _ => ℕ × List ℕ) (3,[1]) step
  (List.range n).all ((run t).1.testBit) = true → m ∈ terms t := by
  intro step run coverage
  have spec (k : ℕ) (good : (run k).1 ≠ 0) :
      (run k).2 = (terms k).reverse ∧
        ∀ x, (run k).1.testBit x = true ↔ x = 0 ∨ x ∈ terms k := by
    induction k with
    | zero =>
      change [1] = [1].reverse ∧ ∀ x, (3 : ℕ).testBit x = true ↔ x = 0 ∨ x ∈ [1]
      refine ⟨rfl, fun x => ?_⟩
      rw [show (3 : ℕ) = (2^0 ||| 2^1 : ℕ) by decide, Nat.testBit_or,
        Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_singleton]
      rw [eq_comm (a := 0), eq_comm (a := 1)]
    | succ k ih =>
      change (step k (run k)).1 ≠ 0 at good
      change (step k (run k)).2 = _ ∧ ∀ x, (step k (run k)).1.testBit x = true ↔ _
      have gn : (run k).1 ≠ 0 := by
        intro he
        simp [step, he] at good
      obtain ⟨hl, bits⟩ := ih gn
      have hp : (run k).2.getD k 0 = (terms k).getD k 0 := by
        have len := (prefix_facts k).1
        rw [hl, List.getD_reverse k (by omega),
          show (terms k).length - 1 - k = k by omega]
      dsimp only [step] at good ⊢
      rw [if_neg gn, hp] at good ⊢
      cases hc : (List.range (4*k+6)).find? (fun x =>
          !((run k).1.testBit x || (run k).1.testBit (x ^^^ (terms k).getD k 0))) with
      | none => rw [hc] at good; exact (good rfl).elim
      | some x =>
        have ht := greedy_bit _ _ _ _ bits hc
        rw [ht]
        constructor
        · simp [hl]
        · intro y
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
            bits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rw [eq_comm (a := x) (b := y), eq_comm (a := x ^^^ (terms k).getD k 0) (b := y)]
          simp only [or_assoc]
  have bit := List.all_eq_true.mp coverage m (List.mem_range.mpr lt)
  have good : (run t).1 ≠ 0 := by
    intro hn
    rw [hn] at bit
    simp at bit
  exact ((spec _ good).2 m |>.mp bit).resolve_left hm.ne'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem initial_block {m : ℕ} (hm : 0 < m) (lt : m < 256) :
    m ∈ terms 249 := by
  exact replay 249 256 m hm lt (by decide +kernel)

/-- Twice the number of late parent labels plus the early ones
uses at most half of the available holes in the adjacent interval. -/
def H1 : Prop := ∀ e : ℕ, 8 ≤ e →
  let B := 2^e
  let X := Ico (4*B) (5*B)
  let U := X \ (Icc 1 (6*B)).image a
  let V := X ∩ (Icc 1 (3*B)).image a
  let G := Ico (5*B) (6*B) \ (terms (6*B)).toFinset
  4*U.card + 2*V.card ≤ G.card

/-- Compare holes in equal length intervals at two different times.
This allows an incomplete target interval at position 4B+1. -/
def H2 : Prop := ∀ e : ℕ, 8 ≤ e →
  let B := 2^e
  let H := Ico B (2*B) \ (terms (2*B)).toFinset
  let G := Ico (5*B) (6*B) \ (terms (6*B)).toFinset
  2*H.card ≤ G.card

theorem main : H1 → H2 → OMA.R_oeis_a372032_R1.H3 := by
  intro windows early m hm _
  by_cases little : m < 256
  · obtain ⟨i, _, he⟩ := position_bound (initial_block hm little)
    exact ⟨i,he⟩
  let e := Nat.log 2 m
  let B := 2^e
  have lo : 8 ≤ e := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm.ne').mpr
    (show 256 ≤ m by omega)
  have h₁ := windows e lo
  have h₂ := early e lo
  have hmem : m ∈ Ico B (2*B) := by
    refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hm.ne', ?_⟩
    change m < 2 * 2 ^ (Nat.log 2 m)
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hcov := covered e (2*B) (3*B) (6*B) (by omega) (by omega) (by omega)
  have hit : m ∈ terms (6*B) := by
    refine hcov ?_ m hmem
    dsimp only [B] at h₁ h₂ ⊢
    omega
  obtain ⟨i, _, he⟩ := position_bound hit
  exact ⟨i,he⟩

end OMA.R_oeis_a372032_R1_H3_R2
