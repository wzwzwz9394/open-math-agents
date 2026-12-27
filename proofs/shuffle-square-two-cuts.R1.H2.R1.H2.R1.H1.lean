import OMAReductions.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1

-- Step shuffle-square-two-cuts.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction shuffle-square-two-cuts.R1.H2.R1.H2.R1
-- Credit: @sturdy4days

/-!
# Two cuts suffice for every even binary word of at most ten runs

ShufTen.ten_run_result uses no exclusion hypotheses. Multiplicities
can be arbitrarily large. Either letter can come first.

1. Represent the word by ten alternating slots of nonnegative lengths.
2. Split two slots of opposite colours and permute the pieces. Merge
   equal neighbours and pad to ten or twelve slots. Route checks each cut.
3. Pending records the unmatched part of the leading trace. It has at most
   two constant blocks. At intermediate slots use pop-push pairs and swaps.
   The end slots absorb surplus equal pairs.
4. Each of 83 cones in length space yields an explicit cut. Its positions
   come from separate systems of integer inequalities. Reversal together
   with colour exchange supplies further cones. Compare subset sums of
   the five lengths of each colour to establish that some cone applies.

Linear arithmetic and SAT search located the finite cover. Lean checks
each comparison, each cut and each instance of integer rounding here.
-/

namespace ShufTen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L21-L106
-- Credit: @justinehler for the tag, symmetry and run lemmas adapted below.
@[local simp] lemma fin2_sub_zero : (1 : Fin 2) - 0 = 1 := rfl
@[local simp] lemma fin2_sub_one : (1 : Fin 2) - 1 = 0 := rfl

lemma fin2_other_ne (d : Fin 2) : 1 - d ≠ d := by
  fin_cases d <;> decide

lemma fin2_eq_or_other (d x : Fin 2) : x = d ∨ x = 1 - d := by
  fin_cases d <;> fin_cases x <;> decide

lemma count_map_flip (w : List (Fin 2)) (d : Fin 2) :
    (w.map (fun x : Fin 2 => 1 - x)).count d = w.count (1 - d) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    fin_cases x <;> fin_cases d <;> simp

lemma map_flip_flip (w : List (Fin 2)) :
    (w.map (fun x : Fin 2 => 1 - x)).map (fun x : Fin 2 => 1 - x) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

def TaggedSS (w : List (Fin 2)) : Prop :=
  ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
    (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

def CutSS (w : List (Fin 2)) : Prop :=
  ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    (TaggedSS (b ++ a ++ c) ∨ TaggedSS (a ++ c ++ b) ∨ TaggedSS (c ++ b ++ a))

lemma cutSS_to_goal {w : List (Fin 2)} (h : CutSS w) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨a, b, c, hw, h1 | h2 | h3⟩ := h
  · obtain ⟨z, hm, he⟩ := h1; exact ⟨a, b, c, hw, z, Or.inl hm, he⟩
  · obtain ⟨z, hm, he⟩ := h2; exact ⟨a, b, c, hw, z, Or.inr (Or.inl hm), he⟩
  · obtain ⟨z, hm, he⟩ := h3; exact ⟨a, b, c, hw, z, Or.inr (Or.inr hm), he⟩

lemma taggedSS_reverse {w : List (Fin 2)} (h : TaggedSS w) : TaggedSS w.reverse := by
  obtain ⟨z, hm, he⟩ := h
  refine ⟨z.reverse, by simp [List.map_reverse, hm], ?_⟩
  have h2 := congrArg List.reverse he
  simpa [List.filter_reverse, List.map_reverse] using h2

lemma cutSS_reverse {w : List (Fin 2)} (h : CutSS w.reverse) : CutSS w := by
  obtain ⟨a, b, c, hw, hss⟩ := h
  have hw' : w = c.reverse ++ b.reverse ++ a.reverse := by
    have := congrArg List.reverse hw
    simpa [List.reverse_append, List.append_assoc] using this
  rcases hss with h1 | h2 | h3
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inr (Or.inl ?_)⟩
    have := taggedSS_reverse h1
    simpa [List.reverse_append, List.append_assoc] using this
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inl ?_⟩
    have := taggedSS_reverse h2
    simpa [List.reverse_append, List.append_assoc] using this
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inr (Or.inr ?_)⟩
    have := taggedSS_reverse h3
    simpa [List.reverse_append, List.append_assoc] using this

lemma taggedSS_flip {w : List (Fin 2)} (h : TaggedSS w) :
    TaggedSS (w.map (fun x : Fin 2 => 1 - x)) := by
  obtain ⟨z, hm, he⟩ := h
  refine ⟨z.map (fun p => (1 - p.1, p.2)), ?_, ?_⟩
  · have h1 := congrArg (List.map (fun x : Fin 2 => 1 - x)) hm
    simpa [List.map_map, Function.comp_def] using h1
  · have h2 := congrArg (List.map (fun x : Fin 2 => 1 - x)) he
    simpa [List.filter_map, List.map_map, Function.comp_def] using h2

lemma cutSS_map_flip {w : List (Fin 2)} (h : CutSS (w.map (fun x : Fin 2 => 1 - x))) :
    CutSS w := by
  obtain ⟨a, b, c, hw, hss⟩ := h
  have hw' : w = a.map (fun x => 1 - x) ++ b.map (fun x => 1 - x) ++ c.map (fun x => 1 - x) := by
    have := congrArg (List.map (fun x : Fin 2 => 1 - x)) hw
    rw [map_flip_flip] at this
    simpa [List.map_append, List.append_assoc] using this
  refine ⟨a.map (fun x => 1 - x), b.map (fun x => 1 - x), c.map (fun x => 1 - x), hw', ?_⟩
  rcases hss with h1 | h2 | h3
  · left; simpa [List.map_append] using taggedSS_flip h1
  · right; left; simpa [List.map_append] using taggedSS_flip h2
  · right; right; simpa [List.map_append] using taggedSS_flip h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L932-L955
def evalRuns (ps : List (Fin 2 × ℕ)) : List (Fin 2) :=
  ps.flatMap fun p => List.replicate p.2 p.1

lemma evalRuns_append (ps qs : List (Fin 2 × ℕ)) :
    evalRuns (ps ++ qs) = evalRuns ps ++ evalRuns qs :=
  List.flatMap_append

def ten (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ) : List (Fin 2) :=
  List.replicate a0 0 ++ List.replicate b0 1 ++
  List.replicate a1 0 ++ List.replicate b1 1 ++
  List.replicate a2 0 ++ List.replicate b2 1 ++
  List.replicate a3 0 ++ List.replicate b3 1 ++
  List.replicate a4 0 ++ List.replicate b4 1

end ShufTen

namespace ShufTen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L21-L106
-- Credit: @justinehler for the colour exchange and reversal lemmas used here.

/-- Reversing and exchanging colours simultaneously preserves the normal form. -/
lemma ten_reverse_flip {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (h : CutSS (ten b4 a4 b3 a3 b2 a2 b1 a1 b0 a0)) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  apply cutSS_reverse
  apply cutSS_map_flip
  simpa only [ten,List.reverse_append,List.reverse_replicate,List.map_append,
    List.map_replicate,fin2_sub_zero,fin2_sub_one,List.append_assoc] using h

/-- A fixed-length alternating presentation. Zero lengths are allowed. -/
private def slots (d : Fin 2) : ℕ → List (Fin 2) → Prop
  | 0, w => w = []
  | n+1, w => ∃ k u, w = List.replicate k d ++ u ∧ slots (1-d) n u

private lemma slots_nil (d : Fin 2) (n : ℕ) : slots d n [] := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ⟨0,[],rfl,ih _⟩

/-- When two consecutive blocks have the same colour, coalesce them and
spend the unused slot on an empty run of the other colour. -/
private lemma slots_prepend {u : List (Fin 2)} {e : Fin 2} {n : ℕ}
    (h : slots e n u) (k : ℕ) (d : Fin 2) :
    ∃ c, slots c (n+1) (List.replicate k d ++ u) := by
  cases n with
  | zero => exact ⟨d,k,u,rfl,h⟩
  | succ n =>
    rcases fin2_eq_or_other d e with eq|eq
    · subst e
      obtain ⟨j,t,rfl,ht⟩ := h
      refine ⟨1-d,0,List.replicate k d ++ (List.replicate j d ++ t),rfl,?_⟩
      rw [show 1-(1-d) = d by fin_cases d <;> decide]
      exact ⟨k+j,t,by rw [List.replicate_add,List.append_assoc],ht⟩
    · rw [eq] at h
      exact ⟨d,k,u,rfl,h⟩

private lemma slots_of_blocks (rs : List (List (Fin 2))) (n : ℕ) (le : rs.length ≤ n)
    (mono : ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) : ∃ d, slots d n (rs.flatMap id) := by
  induction rs generalizing n with
  | nil => exact ⟨0,slots_nil 0 n⟩
  | cons r rs ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      obtain ⟨d,hd⟩ := mono r List.mem_cons_self
      obtain ⟨e,h⟩ := ih n (Nat.le_of_succ_le_succ le) fun s hs =>
        mono s (List.mem_cons_of_mem _ hs)
      have rep : r = List.replicate r.length d := List.eq_replicate_iff.mpr ⟨rfl,hd⟩
      have step := slots_prepend h r.length d
      rw [← rep] at step
      exact step

private lemma slots_flip {w : List (Fin 2)} {d : Fin 2} {n : ℕ} (h : slots d n w) :
    slots (1-d) n (w.map (fun x => 1-x)) := by
  induction n generalizing d w with
  | zero =>
    change w = [] at h
    subst w
    rfl
  | succ n ih =>
    obtain ⟨k,u,rfl,hu⟩ := h
    exact ⟨k,u.map (fun x => 1-x),by rw [List.map_append,List.map_replicate],ih hu⟩

private lemma slots_expand {w : List (Fin 2)} (h : slots 0 10 w) :
    ∃ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ,
      w = ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 := by
  obtain ⟨a0,u0,rfl,h⟩ := h
  obtain ⟨b0,v0,rfl,h⟩ := h
  obtain ⟨a1,u1,rfl,h⟩ := h
  obtain ⟨b1,v1,rfl,h⟩ := h
  obtain ⟨a2,u2,rfl,h⟩ := h
  obtain ⟨b2,v2,rfl,h⟩ := h
  obtain ⟨a3,u3,rfl,h⟩ := h
  obtain ⟨b3,v3,rfl,h⟩ := h
  obtain ⟨a4,u4,rfl,h⟩ := h
  obtain ⟨b4,v4,rfl,h⟩ := h
  change v4 = [] at h
  refine ⟨a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,?_⟩
  simp only [ten,h,List.append_nil,List.append_assoc,fin2_sub_zero,fin2_sub_one]

/-- The alternating ten-slot problem. Each slot may have length zero. -/
def UpToTen : Prop :=
  ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ,
    Even (a0+a1+a2+a3+a4) → Even (b0+b1+b2+b3+b4) →
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4)

/-- The normalized theorem implies the unrestricted result through ten runs,
including the empty word, without bounds on the counts of either colour. -/
theorem at_most_ten (solve : UpToTen) (w : List (Fin 2)) (even : ∀ d, Even (w.count d))
    (runs : ∃ rs : List (List (Fin 2)), rs.length ≤ 10 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) : CutSS w := by
  have norm {v : List (Fin 2)} (alt : slots 0 10 v)
      (ev : ∀ d, Even (v.count d)) : CutSS v := by
    obtain ⟨a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,rfl⟩ := slots_expand alt
    refine solve a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ?_ ?_
    · simpa [ten,List.count_replicate,Nat.add_assoc] using ev 0
    · simpa [ten,List.count_replicate,Nat.add_assoc] using ev 1
  obtain ⟨rs,le,rfl,mono⟩ := runs
  obtain ⟨d,h⟩ := slots_of_blocks rs 10 le mono
  fin_cases d
  · exact norm h even
  · apply cutSS_map_flip
    apply norm (slots_flip h)
    intro c
    rw [count_map_flip]
    exact even (1-c)

end ShufTen

namespace ShufTen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L112-L216
-- Credit: @justinehler for the two-run queue. The first trace can always
-- stay in front under the operations used in the schedules below.

def Pending (w : List (Fin 2)) (f g : Fin 2) (a b : ℕ) : Prop :=
  ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
    (z.filter Prod.snd).map Prod.fst =
      (z.filter (fun p => !p.2)).map Prod.fst ++ List.replicate a f ++ List.replicate b g

namespace Pending

variable {w : List (Fin 2)} {f g : Fin 2} {a b : ℕ}

lemma start (f g : Fin 2) (x y a : ℕ) (le : a ≤ x) (par : (x+a)%2 = 0) :
    Pending (List.replicate x f ++ List.replicate y g) f g a y := by
  let k := (x-a)/2
  have e : k + (k+a) = x := by omega
  refine ⟨List.replicate k (f,false) ++ List.replicate (k+a) (f,true) ++
    List.replicate y (g,true),?_,?_⟩
  · simp only [List.map_append,List.map_replicate,← List.replicate_add,e]
  · simp [List.filter_append,-List.replicate_append_replicate,List.replicate_add,List.append_assoc]

lemma pop (h : Pending w f g a b) (x u : ℕ) (e : x+u = a) :
    Pending (w ++ List.replicate x f) f g u b := by
  obtain ⟨z,hm,he⟩ := h
  refine ⟨z ++ List.replicate x (f,false), by simp [hm],?_⟩
  rw [← e] at he
  simp [List.filter_append,he,-List.replicate_append_replicate,List.replicate_add,List.append_assoc]

lemma push (h : Pending w f g a b) (x u : ℕ) (e : b+x = u) :
    Pending (w ++ List.replicate x g) f g a u := by
  obtain ⟨z,hm,he⟩ := h
  refine ⟨z ++ List.replicate x (g,true), by simp [hm],?_⟩
  rw [← e]
  simp [List.filter_append,he,-List.replicate_append_replicate,List.replicate_add,List.append_assoc]

lemma swap (h : Pending w f g a b) (x u : ℕ) (e : a+u = x) :
    Pending (w ++ List.replicate x f) g f b u := by
  obtain ⟨z,hm,he⟩ := h
  refine ⟨z ++ List.replicate a (f,false) ++ List.replicate u (f,true),?_,?_⟩
  · simp only [List.map_append,List.map_replicate,List.append_assoc,← List.replicate_add,e,hm]
  · simp [List.filter_append,he,List.append_assoc]

lemma finish (h : Pending w f g a b) (y : ℕ) (le : b ≤ y) (par : (b+y)%2 = 0) :
    TaggedSS (w ++ List.replicate a f ++ List.replicate y g) := by
  obtain ⟨z,hm,he⟩ := h
  let k := (y-b)/2
  have e : k + (b+k) = y := by omega
  refine ⟨z ++ List.replicate a (f,false) ++ List.replicate k (g,true) ++
    List.replicate (b+k) (g,false),?_,?_⟩
  · simp only [List.map_append,List.map_replicate,List.append_assoc,← List.replicate_add,e,hm]
  · simp [List.filter_append,he,-List.replicate_append_replicate,List.replicate_add,List.append_assoc]

end Pending
end ShufTen

namespace ShufTen

/-- A run presentation may be refined into consecutive pieces of the same
colour. The left side uses the run lengths seen by the schedule. -/
def Refines (xs ys : List (Fin 2 × ℕ)) : Prop := evalRuns xs = evalRuns ys

namespace Refines

variable {d : Fin 2} {x y z n : ℕ} {p q : List (Fin 2 × ℕ)}

lemma done {ps} : Refines ps ps := rfl

lemma one (h : Refines p q) : Refines ((d,n)::p) ((d,n)::q) :=
  congrArg (List.replicate n d ++ ·) h

lemma two (e : x+y=n) (h : Refines p q) :
    Refines ((d,n)::p) ((d,x)::(d,y)::q) := by
  change List.replicate n d ++ evalRuns p =
    List.replicate x d ++ (List.replicate y d ++ evalRuns q)
  rw [← e,List.replicate_add,List.append_assoc,show evalRuns p = evalRuns q from h]

lemma pad (h : Refines p q) : Refines ((d,0)::p) q := h

end Refines

/-- The counts are carried along the cut so each schedule gets both parity
proofs without rerunning arithmetic on the individual split lengths. -/
structure Route (ps qs : List (Fin 2 × ℕ)) : Prop where
  counts : ∀ d, (evalRuns ps).count d = (evalRuns qs).count d
  finish : TaggedSS (evalRuns qs) → CutSS (evalRuns ps)

namespace Route

variable {ps qs : List (Fin 2 × ℕ)}

private lemma parts (A B C : List (Fin 2 × ℕ)) (h : Refines ps (A ++ B ++ C)) :
    evalRuns ps = evalRuns A ++ evalRuns B ++ evalRuns C := by
  have e : evalRuns ps = evalRuns (A ++ B ++ C) := h
  rw [e,evalRuns_append,evalRuns_append]

lemma bac (A B C : List (Fin 2 × ℕ))
    (hw : Refines ps (A ++ B ++ C)) (hs : Refines qs (B ++ A ++ C)) : Route ps qs := by
  have e := parts A B C hw
  have f := parts B A C hs
  constructor
  · intro d
    simp only [e,f,List.count_append]
    omega
  · intro tag
    rw [f] at tag
    exact ⟨evalRuns A,evalRuns B,evalRuns C,e,Or.inl tag⟩

lemma acb (A B C : List (Fin 2 × ℕ))
    (hw : Refines ps (A ++ B ++ C)) (hs : Refines qs (A ++ C ++ B)) : Route ps qs := by
  have e := parts A B C hw
  have f := parts A C B hs
  constructor
  · intro d
    simp only [e,f,List.count_append]
    omega
  · intro tag
    rw [f] at tag
    exact ⟨evalRuns A,evalRuns B,evalRuns C,e,Or.inr (Or.inl tag)⟩

lemma cba (A B C : List (Fin 2 × ℕ))
    (hw : Refines ps (A ++ B ++ C)) (hs : Refines qs (C ++ B ++ A)) : Route ps qs := by
  have e := parts A B C hw
  have f := parts C B A hs
  constructor
  · intro d
    simp only [e,f,List.count_append]
    omega
  · intro tag
    rw [f] at tag
    exact ⟨evalRuns A,evalRuns B,evalRuns C,e,Or.inr (Or.inr tag)⟩

end Route

private lemma cutStart {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    {qs : List (Fin 2 × ℕ)}
    (h : Route [(0,a0),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] qs)
    (tag : (∀ d, Even ((evalRuns qs).count d)) → TaggedSS (evalRuns qs)) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  have e : ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =
      evalRuns [(0,a0),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] := by
    simp [ten,evalRuns,List.append_assoc]
  rw [e]
  apply h.finish
  apply tag
  intro d
  rw [← h.counts,← e]
  fin_cases d
  · simpa [ten,List.count_replicate,Nat.add_assoc] using ha
  · simpa [ten,List.count_replicate,Nat.add_assoc] using hb

lemma cut10 {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (d : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : ℕ)
    (h : Route [(0,a0),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)]
      [(d,x1),(1-d,y1),(d,x2),(1-d,y2),(d,x3),(1-d,y3),(d,x4),(1-d,y4),(d,x5),(1-d,y5)])
    (tag : Even (x1+x2+x3+x4+x5) → Even (y1+y2+y3+y4+y5) →
      TaggedSS (List.replicate x1 d ++ List.replicate y1 (1-d) ++
        List.replicate x2 d ++ List.replicate y2 (1-d) ++
        List.replicate x3 d ++ List.replicate y3 (1-d) ++
        List.replicate x4 d ++ List.replicate y4 (1-d) ++
        List.replicate x5 d ++ List.replicate y5 (1-d))) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  apply cutStart ha hb h
  intro even
  have x : Even (x1+x2+x3+x4+x5) := by
    simpa [evalRuns,List.count_replicate,Nat.add_assoc,fin2_other_ne d,(fin2_other_ne d).symm] using even d
  have y : Even (y1+y2+y3+y4+y5) := by
    simpa [evalRuns,List.count_replicate,Nat.add_assoc,fin2_other_ne d,(fin2_other_ne d).symm] using even (1-d)
  simpa [evalRuns,List.append_assoc] using tag x y

lemma cut12 {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ}
    (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (d : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 : ℕ)
    (h : Route [(0,a0),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)]
      [(d,x1),(1-d,y1),(d,x2),(1-d,y2),(d,x3),(1-d,y3),(d,x4),(1-d,y4),(d,x5),(1-d,y5),(d,x6),(1-d,y6)])
    (tag : Even (x1+x2+x3+x4+x5+x6) → Even (y1+y2+y3+y4+y5+y6) →
      TaggedSS (List.replicate x1 d ++ List.replicate y1 (1-d) ++
        List.replicate x2 d ++ List.replicate y2 (1-d) ++
        List.replicate x3 d ++ List.replicate y3 (1-d) ++
        List.replicate x4 d ++ List.replicate y4 (1-d) ++
        List.replicate x5 d ++ List.replicate y5 (1-d) ++
        List.replicate x6 d ++ List.replicate y6 (1-d))) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  apply cutStart ha hb h
  intro even
  have x : Even (x1+x2+x3+x4+x5+x6) := by
    simpa [evalRuns,List.count_replicate,Nat.add_assoc,fin2_other_ne d,(fin2_other_ne d).symm] using even d
  have y : Even (y1+y2+y3+y4+y5+y6) := by
    simpa [evalRuns,List.count_replicate,Nat.add_assoc,fin2_other_ne d,(fin2_other_ne d).symm] using even (1-d)
  simpa [evalRuns,List.append_assoc] using tag x y

end ShufTen

namespace ShufTen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L217-L705
-- Credit: @justinehler for the four, six and eight run schedules.
-- Each extended queue schedule uses pop-push pairs and swaps.
-- The two ends absorb the remaining pairs, using the even color counts.

abbrev queueLayout10 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : ℕ) : Prop :=
    TaggedSS (List.replicate x1 c0 ++ List.replicate y1 (1-c0) ++
      List.replicate x2 c0 ++ List.replicate y2 (1-c0) ++
      List.replicate x3 c0 ++ List.replicate y3 (1-c0) ++
      List.replicate x4 c0 ++ List.replicate y4 (1-c0) ++
      List.replicate x5 c0 ++ List.replicate y5 (1-c0))

section
variable (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : ℕ)

lemma e10_s2 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x4 ≤ x5)
    (_h1 : x5 ≤ x3+x4)
    (_h2 : x2+x3+x4 ≤ x1+x5)
    (_h3 : y3 ≤ y1+y2)
    (_h4 : y1+y2 ≤ y3+y4)
    (_h5 : y3+y4 ≤ y1+y2+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4-(x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4-(x5)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x5-(x4)) (by omega)
  have p6 := p5.pop y3 (y1+y2-(y3)) (by omega)
  have p7 := p6.push x4 x5 (by omega)
  have p8 := p7.swap y4 (y3+y4-(y1+y2)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s4 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x5 ≤ x4)
    (_h1 : x4 ≤ x3+x5)
    (_h2 : x2+x3+x5 ≤ x1+x4)
    (_h3 : y1+y2 ≤ y3)
    (_h4 : y3 ≤ y1+y2+y4)
    (_h5 : y1+y2+y4 ≤ y3+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x5-(x4))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x5-(x4)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x4-(x5)) (by omega)
  have p6 := p5.swap y3 (y3-(y1+y2)) (by omega)
  have p7 := p6.swap x4 x5 (by omega)
  have p8 := p7.swap y4 (y1+y2+y4-(y3)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s5 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x3+x4 ≤ x5)
    (_h1 : x5 ≤ x2+x3+x4)
    (_h2 : x2+x3+x4 ≤ x1+x5)
    (_h3 : y2+y3 ≤ y1)
    (_h4 : y1 ≤ y2+y3+y4)
    (_h5 : y2+y3+y4 ≤ y1+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4-(x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x5-(x3+x4)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x5-(x4)) (by omega)
  have p6 := p5.pop y3 (y1-(y2+y3)) (by omega)
  have p7 := p6.push x4 x5 (by omega)
  have p8 := p7.swap y4 (y2+y3+y4-(y1)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s6 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x3 ≤ x4+x5)
    (_h1 : x4+x5 ≤ x2+x3)
    (_h2 : x2+x3 ≤ x1+x4+x5)
    (_h3 : y2 ≤ y1)
    (_h4 : y1 ≤ y2+y3)
    (_h5 : y2+y3+y4 ≤ y1+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3-(x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x4+x5-(x3)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x4+x5) (by omega)
  have p6 := p5.swap y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.pop x4 x5 (by omega)
  have p8 := p7.push y4 (y2+y3+y4-(y1)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s10 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x4 ≤ x5)
    (_h1 : x5 ≤ x3+x4)
    (_h2 : x3+x4 ≤ x2+x5)
    (_h3 : x2+x5 ≤ x1+x3+x4)
    (_h4 : y1+y3 ≤ y2)
    (_h5 : y2 ≤ y1+y3+y4)
    (_h6 : y1+y3+y4 ≤ y2+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x5-(x3+x4))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4-(x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x5-(x4)) (by omega)
  have p6 := p5.pop y3 (y2-(y1+y3)) (by omega)
  have p7 := p6.push x4 x5 (by omega)
  have p8 := p7.swap y4 (y1+y3+y4-(y2)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s11 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x4+x5 ≤ x3)
    (_h1 : x3 ≤ x2+x4+x5)
    (_h2 : x2+x4+x5 ≤ x1+x3)
    (_h3 : y1 ≤ y2)
    (_h4 : y2 ≤ y1+y3)
    (_h5 : y1+y3+y4 ≤ y2+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4+x5-(x3))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3-(x4+x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4+x5) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.pop x4 x5 (by omega)
  have p8 := p7.push y4 (y1+y3+y4-(y2)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e10_s12 (he0 : Even (x1+x2+x3+x4+x5)) (he1 : Even (y1+y2+y3+y4+y5))
    (_h0 : x5 ≤ x4)
    (_h1 : x4 ≤ x3+x5)
    (_h2 : x3+x5 ≤ x2+x4)
    (_h3 : x2+x4 ≤ x1+x3+x5)
    (_h4 : y1 ≤ y2)
    (_h5 : y2 ≤ y1+y3)
    (_h6 : y1+y3 ≤ y2+y4)
    (_h7 : y2+y4 ≤ y1+y3+y5) :
    queueLayout10 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4-(x3+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x5-(x4)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4-(x5)) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.swap x4 x5 (by omega)
  have p8 := p7.swap y4 (y2+y4-(y1+y3)) (by omega)
  exact p8.finish y5 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

end

abbrev queueLayout12 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 : ℕ) : Prop :=
    TaggedSS (List.replicate x1 c0 ++ List.replicate y1 (1-c0) ++
      List.replicate x2 c0 ++ List.replicate y2 (1-c0) ++
      List.replicate x3 c0 ++ List.replicate y3 (1-c0) ++
      List.replicate x4 c0 ++ List.replicate y4 (1-c0) ++
      List.replicate x5 c0 ++ List.replicate y5 (1-c0) ++
      List.replicate x6 c0 ++ List.replicate y6 (1-c0))

section
variable (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 : ℕ)

lemma e12_s1 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x2+x3+x4+x5 ≤ x1+x6)
    (_h2 : y1+y2+y3+y4 ≤ y5)
    (_h3 : y5 ≤ y1+y2+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x5-(x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.pop x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.push y3 (y1+y2+y3) (by omega)
  have p7 := p6.pop x4 (x5-(x6)) (by omega)
  have p8 := p7.push y4 (y1+y2+y3+y4) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y5-(y1+y2+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s2 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5 ≤ x6)
    (_h1 : x6 ≤ x4+x5)
    (_h2 : x2+x3+x4+x5 ≤ x1+x6)
    (_h3 : y4 ≤ y1+y2+y3)
    (_h4 : y1+y2+y3 ≤ y4+y5)
    (_h5 : y4+y5 ≤ y1+y2+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x5-(x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.pop x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.push y3 (y1+y2+y3) (by omega)
  have p7 := p6.swap x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y1+y2+y3-(y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y4+y5-(y1+y2+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s3 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5+x6 ≤ x4)
    (_h1 : x2+x3+x4 ≤ x1+x5+x6)
    (_h2 : y1+y2+y3 ≤ y4)
    (_h3 : y4+y5 ≤ y1+y2+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4-(x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4-(x5+x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.pop x3 (x4-(x5+x6)) (by omega)
  have p6 := p5.push y3 (y1+y2+y3) (by omega)
  have p7 := p6.swap x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y4-(y1+y2+y3)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y4+y5-(y1+y2+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s4 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x5 ≤ x4+x6)
    (_h2 : x2+x3+x4+x6 ≤ x1+x5)
    (_h3 : y1+y2+y3 ≤ y4)
    (_h4 : y4 ≤ y1+y2+y3+y5)
    (_h5 : y1+y2+y3+y5 ≤ y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x6-(x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4+x6-(x5)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.pop x3 (x4+x6-(x5)) (by omega)
  have p6 := p5.push y3 (y1+y2+y3) (by omega)
  have p7 := p6.swap x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y4-(y1+y2+y3)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y2+y3+y5-(y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s5 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4+x5 ≤ x6)
    (_h1 : x6 ≤ x3+x4+x5)
    (_h2 : x2+x3+x4+x5 ≤ x1+x6)
    (_h3 : y3+y4 ≤ y1+y2)
    (_h4 : y1+y2 ≤ y3+y4+y5)
    (_h5 : y3+y4+y5 ≤ y1+y2+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x5-(x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x6-(x4+x5)) (by omega)
  have p6 := p5.pop y3 (y1+y2-(y3)) (by omega)
  have p7 := p6.push x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y1+y2-(y3+y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y3+y4+y5-(y1+y2)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s6 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4 ≤ x5+x6)
    (_h1 : x5+x6 ≤ x3+x4)
    (_h2 : x2+x3+x4 ≤ x1+x5+x6)
    (_h3 : y3 ≤ y1+y2)
    (_h4 : y1+y2 ≤ y3+y4)
    (_h5 : y3+y4+y5 ≤ y1+y2+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4-(x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4-(x5+x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x5+x6-(x4)) (by omega)
  have p6 := p5.pop y3 (y1+y2-(y3)) (by omega)
  have p7 := p6.push x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y3+y4-(y1+y2)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y3+y4+y5-(y1+y2)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s7 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4+x6 ≤ x5)
    (_h1 : x5 ≤ x3+x4+x6)
    (_h2 : x2+x3+x4+x6 ≤ x1+x5)
    (_h3 : y3 ≤ y1+y2)
    (_h4 : y1+y2 ≤ y3+y4)
    (_h5 : y3+y4 ≤ y1+y2+y5)
    (_h6 : y1+y2+y5 ≤ y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x6-(x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x4+x6-(x5)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x5-(x4+x6)) (by omega)
  have p6 := p5.pop y3 (y1+y2-(y3)) (by omega)
  have p7 := p6.push x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y3+y4-(y1+y2)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y2+y5-(y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s9 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x4+x5 ≤ x3+x6)
    (_h2 : x2+x3+x6 ≤ x1+x4+x5)
    (_h3 : y1+y2 ≤ y3)
    (_h4 : y3+y4 ≤ y1+y2+y5)
    (_h5 : y1+y2+y5 ≤ y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x6-(x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x6-(x4+x5)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.swap y3 (y3-(y1+y2)) (by omega)
  have p7 := p6.pop x4 (x5-(x6)) (by omega)
  have p8 := p7.push y4 (y3+y4-(y1+y2)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y2+y5-(y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s11 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5+x6 ≤ x4)
    (_h1 : x4 ≤ x3+x5+x6)
    (_h2 : x2+x3+x5+x6 ≤ x1+x4)
    (_h3 : y1+y2 ≤ y3)
    (_h4 : y3 ≤ y1+y2+y4)
    (_h5 : y1+y2+y4+y5 ≤ y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x5+x6-(x4))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x5+x6-(x4)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x4-(x5+x6)) (by omega)
  have p6 := p5.swap y3 (y3-(y1+y2)) (by omega)
  have p7 := p6.swap x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y1+y2+y4-(y3)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y1+y2+y4+y5-(y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s12 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x5 ≤ x4+x6)
    (_h2 : x4+x6 ≤ x3+x5)
    (_h3 : x2+x3+x5 ≤ x1+x4+x6)
    (_h4 : y1+y2 ≤ y3)
    (_h5 : y3 ≤ y1+y2+y4)
    (_h6 : y1+y2+y4 ≤ y3+y5)
    (_h7 : y3+y5 ≤ y1+y2+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x5-(x4+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.pop x2 (x3+x5-(x4+x6)) (by omega)
  have p4 := p3.push y2 (y1+y2) (by omega)
  have p5 := p4.swap x3 (x4+x6-(x5)) (by omega)
  have p6 := p5.swap y3 (y3-(y1+y2)) (by omega)
  have p7 := p6.swap x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y1+y2+y4-(y3)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y3+y5-(y1+y2+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s14 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x3+x4 ≤ x5+x6)
    (_h1 : x5+x6 ≤ x2+x3+x4)
    (_h2 : x2+x3+x4 ≤ x1+x5+x6)
    (_h3 : y2+y3 ≤ y1)
    (_h4 : y1 ≤ y2+y3+y4)
    (_h5 : y2+y3+y4+y5 ≤ y1+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4-(x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x5+x6-(x3+x4)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x5+x6-(x4)) (by omega)
  have p6 := p5.pop y3 (y1-(y2+y3)) (by omega)
  have p7 := p6.push x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y2+y3+y4+y5-(y1)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s15 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x3+x4+x6 ≤ x5)
    (_h1 : x5 ≤ x2+x3+x4+x6)
    (_h2 : x2+x3+x4+x6 ≤ x1+x5)
    (_h3 : y2+y3 ≤ y1)
    (_h4 : y1 ≤ y2+y3+y4)
    (_h5 : y2+y3+y4 ≤ y1+y5)
    (_h6 : y1+y5 ≤ y2+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x4+x6-(x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x5-(x3+x4+x6)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x5-(x4+x6)) (by omega)
  have p6 := p5.pop y3 (y1-(y2+y3)) (by omega)
  have p7 := p6.push x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y5-(y2+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s16 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x3 ≤ x4+x5+x6)
    (_h1 : x4+x5+x6 ≤ x2+x3)
    (_h2 : x2+x3 ≤ x1+x4+x5+x6)
    (_h3 : y2 ≤ y1)
    (_h4 : y1 ≤ y2+y3)
    (_h5 : y2+y3+y4+y5 ≤ y1+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3-(x4+x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x4+x5+x6-(x3)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x4+x5+x6) (by omega)
  have p6 := p5.swap y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.pop x4 (x5+x6) (by omega)
  have p8 := p7.push y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y2+y3+y4+y5-(y1)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s17 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x3+x6 ≤ x4+x5)
    (_h2 : x4+x5 ≤ x2+x3+x6)
    (_h3 : x2+x3+x6 ≤ x1+x4+x5)
    (_h4 : y2 ≤ y1)
    (_h5 : y1 ≤ y2+y3)
    (_h6 : y2+y3+y4 ≤ y1+y5)
    (_h7 : y1+y5 ≤ y2+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x6-(x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x4+x5-(x3+x6)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.swap y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.pop x4 (x5-(x6)) (by omega)
  have p8 := p7.push y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y5-(y2+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s18 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5 ≤ x6)
    (_h1 : x3+x6 ≤ x4+x5)
    (_h2 : x4+x5 ≤ x2+x3+x6)
    (_h3 : x2+x3+x6 ≤ x1+x4+x5)
    (_h4 : y2 ≤ y1)
    (_h5 : y1+y4 ≤ y2+y3)
    (_h6 : y2+y3 ≤ y1+y4+y5)
    (_h7 : y1+y4+y5 ≤ y2+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x6-(x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x4+x5-(x3+x6)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.swap y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.swap x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y2+y3-(y1+y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y4+y5-(y2+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s20 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x3+x5 ≤ x4+x6)
    (_h2 : x4+x6 ≤ x2+x3+x5)
    (_h3 : x2+x3+x5 ≤ x1+x4+x6)
    (_h4 : y2 ≤ y1)
    (_h5 : y1 ≤ y2+y3)
    (_h6 : y2+y3 ≤ y1+y4)
    (_h7 : y1+y4 ≤ y2+y3+y5)
    (_h8 : y2+y3+y5 ≤ y1+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x3+x5-(x4+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x4+x6-(x3+x5)) (by omega)
  have p4 := p3.pop y2 (y1-(y2)) (by omega)
  have p5 := p4.push x3 (x4+x6-(x5)) (by omega)
  have p6 := p5.swap y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.swap x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y1+y4-(y2+y3)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y2+y3+y5-(y1+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s21 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x3+x4+x5+x6 ≤ x2)
    (_h1 : x2 ≤ x1+x3+x4+x5+x6)
    (_h2 : y1 ≤ y2)
    (_h3 : y2+y3+y4+y5 ≤ y1+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2-(x3+x4+x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x5+x6) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.pop x3 (x4+x5+x6) (by omega)
  have p6 := p5.push y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.pop x4 (x5+x6) (by omega)
  have p8 := p7.push y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y2+y3+y4+y5-(y1)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s22 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x3+x4+x5 ≤ x2+x6)
    (_h2 : x2+x6 ≤ x1+x3+x4+x5)
    (_h3 : y1 ≤ y2)
    (_h4 : y2+y3+y4 ≤ y1+y5)
    (_h5 : y1+y5 ≤ y2+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x6-(x3+x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.pop x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.push y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.pop x4 (x5-(x6)) (by omega)
  have p8 := p7.push y4 (y2+y3+y4-(y1)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y5-(y2+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s23 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5 ≤ x6)
    (_h1 : x6 ≤ x4+x5)
    (_h2 : x3+x4+x5 ≤ x2+x6)
    (_h3 : x2+x6 ≤ x1+x3+x4+x5)
    (_h4 : y1 ≤ y2)
    (_h5 : y1+y4 ≤ y2+y3)
    (_h6 : y2+y3 ≤ y1+y4+y5)
    (_h7 : y1+y4+y5 ≤ y2+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x6-(x3+x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.pop x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.push y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.swap x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y2+y3-(y1+y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y4+y5-(y2+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s24 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5+x6 ≤ x4)
    (_h1 : x3+x4 ≤ x2+x5+x6)
    (_h2 : x2+x5+x6 ≤ x1+x3+x4)
    (_h3 : y1 ≤ y2)
    (_h4 : y2+y3 ≤ y1+y4)
    (_h5 : y1+y4+y5 ≤ y2+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x5+x6-(x3+x4))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4-(x5+x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.pop x3 (x4-(x5+x6)) (by omega)
  have p6 := p5.push y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.swap x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y1+y4-(y2+y3)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y1+y4+y5-(y2+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s25 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x5 ≤ x4+x6)
    (_h2 : x3+x4+x6 ≤ x2+x5)
    (_h3 : x2+x5 ≤ x1+x3+x4+x6)
    (_h4 : y1 ≤ y2)
    (_h5 : y2+y3 ≤ y1+y4)
    (_h6 : y1+y4 ≤ y2+y3+y5)
    (_h7 : y2+y3+y5 ≤ y1+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x5-(x3+x4+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x6-(x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.pop x3 (x4+x6-(x5)) (by omega)
  have p6 := p5.push y3 (y2+y3-(y1)) (by omega)
  have p7 := p6.swap x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y1+y4-(y2+y3)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y2+y3+y5-(y1+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s26 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4+x5 ≤ x6)
    (_h1 : x6 ≤ x3+x4+x5)
    (_h2 : x3+x4+x5 ≤ x2+x6)
    (_h3 : x2+x6 ≤ x1+x3+x4+x5)
    (_h4 : y1+y3+y4 ≤ y2)
    (_h5 : y2 ≤ y1+y3+y4+y5)
    (_h6 : y1+y3+y4+y5 ≤ y2+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x6-(x3+x4+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x5-(x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x6-(x4+x5)) (by omega)
  have p6 := p5.pop y3 (y2-(y1+y3)) (by omega)
  have p7 := p6.push x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y2-(y1+y3+y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y3+y4+y5-(y2)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s27 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4 ≤ x5+x6)
    (_h1 : x5+x6 ≤ x3+x4)
    (_h2 : x3+x4 ≤ x2+x5+x6)
    (_h3 : x2+x5+x6 ≤ x1+x3+x4)
    (_h4 : y1+y3 ≤ y2)
    (_h5 : y2 ≤ y1+y3+y4)
    (_h6 : y1+y3+y4+y5 ≤ y2+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x5+x6-(x3+x4))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4-(x5+x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x5+x6-(x4)) (by omega)
  have p6 := p5.pop y3 (y2-(y1+y3)) (by omega)
  have p7 := p6.push x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y1+y3+y4-(y2)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y1+y3+y4+y5-(y2)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s28 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4+x6 ≤ x5)
    (_h1 : x5 ≤ x3+x4+x6)
    (_h2 : x3+x4+x6 ≤ x2+x5)
    (_h3 : x2+x5 ≤ x1+x3+x4+x6)
    (_h4 : y1+y3 ≤ y2)
    (_h5 : y2 ≤ y1+y3+y4)
    (_h6 : y1+y3+y4 ≤ y2+y5)
    (_h7 : y2+y5 ≤ y1+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x5-(x3+x4+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x4+x6-(x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x5-(x4+x6)) (by omega)
  have p6 := p5.pop y3 (y2-(y1+y3)) (by omega)
  have p7 := p6.push x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y1+y3+y4-(y2)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y2+y5-(y1+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s29 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x4+x5+x6 ≤ x3)
    (_h1 : x3 ≤ x2+x4+x5+x6)
    (_h2 : x2+x4+x5+x6 ≤ x1+x3)
    (_h3 : y1 ≤ y2)
    (_h4 : y2 ≤ y1+y3)
    (_h5 : y1+y3+y4+y5 ≤ y2+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4+x5+x6-(x3))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3-(x4+x5+x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4+x5+x6) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.pop x4 (x5+x6) (by omega)
  have p8 := p7.push y4 (y1+y3+y4-(y2)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y1+y3+y4+y5-(y2)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s30 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x4+x5 ≤ x3+x6)
    (_h2 : x3+x6 ≤ x2+x4+x5)
    (_h3 : x2+x4+x5 ≤ x1+x3+x6)
    (_h4 : y1 ≤ y2)
    (_h5 : y2 ≤ y1+y3)
    (_h6 : y1+y3+y4 ≤ y2+y5)
    (_h7 : y2+y5 ≤ y1+y3+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4+x5-(x3+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x6-(x4+x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.pop x4 (x5-(x6)) (by omega)
  have p8 := p7.push y4 (y1+y3+y4-(y2)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y2+y5-(y1+y3+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s31 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5 ≤ x6)
    (_h1 : x6 ≤ x4+x5)
    (_h2 : x4+x5 ≤ x3+x6)
    (_h3 : x3+x6 ≤ x2+x4+x5)
    (_h4 : x2+x4+x5 ≤ x1+x3+x6)
    (_h5 : y1 ≤ y2)
    (_h6 : y2+y4 ≤ y1+y3)
    (_h7 : y1+y3 ≤ y2+y4+y5)
    (_h8 : y2+y4+y5 ≤ y1+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4+x5-(x3+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x6-(x4+x5)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4+x5-(x6)) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.swap x4 (x6-(x5)) (by omega)
  have p8 := p7.pop y4 (y1+y3-(y2+y4)) (by omega)
  have p9 := p8.push x5 x6 (by omega)
  have p10 := p9.swap y5 (y2+y4+y5-(y1+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s32 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x5+x6 ≤ x4)
    (_h1 : x4 ≤ x3+x5+x6)
    (_h2 : x3+x5+x6 ≤ x2+x4)
    (_h3 : x2+x4 ≤ x1+x3+x5+x6)
    (_h4 : y1 ≤ y2)
    (_h5 : y2 ≤ y1+y3)
    (_h6 : y1+y3 ≤ y2+y4)
    (_h7 : y2+y4+y5 ≤ y1+y3+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4-(x3+x5+x6))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x5+x6-(x4)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4-(x5+x6)) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.swap x4 (x5+x6) (by omega)
  have p8 := p7.swap y4 (y2+y4-(y1+y3)) (by omega)
  have p9 := p8.pop x5 x6 (by omega)
  have p10 := p9.push y5 (y2+y4+y5-(y1+y3)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

lemma e12_s33 (he0 : Even (x1+x2+x3+x4+x5+x6)) (he1 : Even (y1+y2+y3+y4+y5+y6))
    (_h0 : x6 ≤ x5)
    (_h1 : x5 ≤ x4+x6)
    (_h2 : x4+x6 ≤ x3+x5)
    (_h3 : x3+x5 ≤ x2+x4+x6)
    (_h4 : x2+x4+x6 ≤ x1+x3+x5)
    (_h5 : y1 ≤ y2)
    (_h6 : y2 ≤ y1+y3)
    (_h7 : y1+y3 ≤ y2+y4)
    (_h8 : y2+y4 ≤ y1+y3+y5)
    (_h9 : y1+y3+y5 ≤ y2+y4+y6) :
    queueLayout12 c0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 := by
  have p2 := Pending.start c0 (1-c0) x1 y1 (x2+x4+x6-(x3+x5))
    (by omega) (by obtain ⟨k,hk⟩ := he0; omega)
  have p3 := p2.swap x2 (x3+x5-(x4+x6)) (by omega)
  have p4 := p3.swap y2 (y2-(y1)) (by omega)
  have p5 := p4.swap x3 (x4+x6-(x5)) (by omega)
  have p6 := p5.swap y3 (y1+y3-(y2)) (by omega)
  have p7 := p6.swap x4 (x5-(x6)) (by omega)
  have p8 := p7.swap y4 (y2+y4-(y1+y3)) (by omega)
  have p9 := p8.swap x5 x6 (by omega)
  have p10 := p9.swap y5 (y1+y3+y5-(y2+y4)) (by omega)
  exact p10.finish y6 (by omega) (by obtain ⟨k,hk⟩ := he1; omega)

end


section
variable (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ)

/- Each of the following lemmas starts with sufficient inequalities on
the ten original lengths. It constructs two splits p+q and u+v and then
applies a tagging schedule to the three permuted pieces. -/

lemma coneTest0 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a1+a2 ≤ a3+a4)
    (_h1 : a1+a2+a4 ≤ a0+a3)
    (_h2 : b3 ≤ b0+b1+b2+b4)
    (_h3 : b1+b2+b4 ≤ b0+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b1+b2+b4)-(b3))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a4)
  let u := a3-v
  refine cut12 ha hb 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.one (.one (.two rfl .done)))))))) (fun hx hy => e12_s16 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest1 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b1)
    (_h1 : a0+a2 ≤ a1+a3+a4)
    (_h2 : a1 ≤ a2)
    (_h3 : a1+a4 ≤ a0+a2)
    (_h4 : a0 ≤ a3+a4)
    (_h5 : b2+b3 ≤ b0+b1+b4)
    (_h6 : b1+b4 ≤ b0+b2+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b1+b4)-(b2+b3))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a4)
  let u := a3-v
  refine cut12 ha hb 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.one (.one (.two rfl .done)))))))) (fun hx hy => e12_s17 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest2 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b1)
    (_h1 : a4 ≤ a1)
    (_h2 : a0+a2+a4 ≤ a1+a3)
    (_h3 : a0+a1 ≤ a2+a3+a4)
    (_h4 : a0 ≤ a3)
    (_h5 : b1+b3 ≤ b0+b2+b4)
    (_h6 : b2+b3+b4 ≤ b0+b1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b2+b3+b4)-(b1))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := max ((a0+a1)-(a2+a4)) (a0)
  let u := a3-v
  refine cut12 ha hb 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.one (.one (.two rfl .done)))))))) (fun hx hy => e12_s25 1 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest3 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a2 ≤ a3)
    (_h1 : a3 ≤ a0+a1+a2+a4)
    (_h2 : a1+a2+a4 ≤ a0+a3)
    (_h3 : b1+b2+b4 ≤ b0+b3)
    (_h4 : b3 ≤ b0+b1+b2+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (((b0+b3)-(b1+b2+b4))+1)/2
  let p := b0-q
  obtain ⟨mq,eq⟩ := id hb
  let v : ℕ := (a3)-(a1+a2+a4)
  let u := a3-v
  refine cut12 ha hb 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u 0 (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s5 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest4 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a3+a4 ≤ a0+a1+a2)
    (_h1 : a1 ≤ a4)
    (_h2 : a1+a2 ≤ a3+a4)
    (_h3 : b1 ≤ b2)
    (_h4 : b1+b4 ≤ b0+b2+b3)
    (_h5 : b3 ≤ b0+b4)
    (_h6 : b2+b3 ≤ b0+b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b1+b4)-(b2+b3))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a3)-(a2)
  let u := a3-v
  refine cut12 ha hb 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u 0 (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s9 0 a0 p v b3 a4 (b4+q) a1 b1 a2 b2 u 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest5 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a2+a3 ≤ a0+a4)
    (_h1 : b2+b3 ≤ b0+b1+b4)
    (_h2 : a0 ≤ a2+a3)
    (_h3 : b1+b4 ≤ b2+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b2)-(b1+b4)
  let p := b0-q
  let u : ℕ := (a3)-(a0)
  let v := a4-u
  refine cut10 ha hb 0 v (b4+q) a1 b1 a2 b2 a3 b3 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,u)] [(0,v),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done))))))))) (.one (.two rfl (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s2 0 v (b4+q) a1 b1 a2 b2 a3 b3 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest6 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2+b3+b4 ≤ b0)
    (_h1 : a1+a2+a3 ≤ a0+a4)
    (_h2 : a0 ≤ a1+a2+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := b4
  let q := b0-p
  let v : ℕ := (((a0+a4)-(a1+a2+a3))+1)/2
  let u := a4-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,u)] [(0,v),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done))))))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s4 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest7 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1 ≤ b2+b3)
    (_h1 : b2+b4 ≤ b0+b1+b3)
    (_h2 : b2+b3 ≤ b0+b1+b4)
    (_h3 : b1+b4 ≤ b0+b2+b3)
    (_h4 : b2 ≤ b0+b1)
    (_h5 : a3 ≤ a4)
    (_h6 : a1+a4 ≤ a0+a2+a3)
    (_h7 : a1+a2+a3 ≤ a0+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a4)-(a2+a3)
  let p := a0-q
  let v : ℕ := max ((b2+b3)-(b1+b4)) ((b2)-(b1))
  let u := b0-v
  refine cut12 ha hb 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u (.acb [(0,p)] [(0,q),(1,u)] [(1,v),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.two ?_ .done)) .done) (fun hx hy => e12_s7 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest8 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2 ≤ a1)
    (_h1 : a1 ≤ a2+a3)
    (_h2 : a2+a3 ≤ a0+a1+a4)
    (_h3 : a0+a1 ≤ a2+a3+a4)
    (_h4 : b2 ≤ b3)
    (_h5 : b1+b2+b4 ≤ b0+b3)
    (_h6 : b4 ≤ b0)
    (_h7 : b3+b4 ≤ b0+b1+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max (b4) ((b3+b4)-(b1+b2))
  let q := b0-p
  let v : ℕ := (((a0+a1+a4)-(a2+a3))+1)/2
  let u := a4-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,u)] [(0,v),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done))))))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s20 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest9 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b3 ≤ b4)
    (_h1 : b1+b4 ≤ b0+b2+b3)
    (_h2 : b1+b2+b3 ≤ b0+b4)
    (_h3 : b1 ≤ b0)
    (_h4 : a3 ≤ a1+a2)
    (_h5 : a2 ≤ a3+a4)
    (_h6 : a3+a4 ≤ a0+a1+a2)
    (_h7 : a1+a2 ≤ a0+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a3+a4)-(a1+a2)
  let p := a0-q
  let v : ℕ := max ((b1+b2+b3)-(b4)) (b1)
  let u := b0-v
  refine cut12 ha hb 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u (.acb [(0,p)] [(0,q),(1,u)] [(1,v),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.two ?_ .done)) .done) (fun hx hy => e12_s17 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest10 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a3 ≤ a2)
    (_h1 : a2 ≤ a0+a1+a3+a4)
    (_h2 : a0+a1+a3 ≤ a2+a4)
    (_h3 : b1+b3+b4 ≤ b0+b2)
    (_h4 : b3+b4 ≤ b0)
    (_h5 : b2+b3+b4 ≤ b0+b1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max (b3+b4) ((b2+b3+b4)-(b1))
  let q := b0-p
  let v : ℕ := (((a0+a1+a3+a4)-(a2))+1)/2
  let u := a4-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,u)] [(0,v),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done))))))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s28 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest11 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b3+b4 ≤ b0+b2)
    (_h1 : a1 ≤ a2)
    (_h2 : a2 ≤ a1+a3)
    (_h3 : a1+a3 ≤ a0+a2+a4)
    (_h4 : a0+a2 ≤ a1+a3+a4)
    (_h5 : b2 ≤ b1+b3)
    (_h6 : b4 ≤ b0) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max (b4) ((b3+b4)-(b2))
  let q := b0-p
  let v : ℕ := (((a0+a2+a4)-(a1+a3))+1)/2
  let u := a4-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,u)] [(0,v),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done))))))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s33 1 q a1 b1 a2 b2 a3 b3 (u+a0) p v b4 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest12 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b3)
    (_h1 : b1+b2+b4 ≤ b0+b3)
    (_h2 : b3+b4 ≤ b0+b1+b2)
    (_h3 : a2 ≤ a1)
    (_h4 : a4 ≤ a3)
    (_h5 : a2+a3 ≤ a0+a1+a4)
    (_h6 : a1+a4 ≤ a0+a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a2+a3)-(a1+a4)
  let p := a0-q
  let v : ℕ := (b1+b2)-(b3)
  let u := b0-v
  refine cut12 ha hb 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u (.acb [(0,p)] [(0,q),(1,u)] [(1,v),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.two ?_ .done)) .done) (fun hx hy => e12_s24 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest13 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b2 ≤ b1+b3+b4)
    (_h1 : b4 ≤ b0)
    (_h2 : b2+b3+b4 ≤ b0+b1)
    (_h3 : a4 ≤ a2+a3)
    (_h4 : a2+a3 ≤ a0+a1+a4)
    (_h5 : a0+a4 ≤ a1+a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a2+a3)-(a0+a4)
  let p := a1-q
  let u : ℕ := (b0)-(b3+b4)
  let v := b1-u
  refine cut12 ha hb 1 v a2 b2 a3 b3 a4 b4 q u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.two ?_ .done)))) .done) (fun hx hy => e12_s5 1 v a2 b2 a3 b3 a4 b4 q u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest14 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b3 ≤ b2+b4)
    (_h1 : b2 ≤ b1+b3)
    (_h2 : b1+b4 ≤ b0+b2+b3)
    (_h3 : b1+b3 ≤ b0+b2+b4)
    (_h4 : b2+b4 ≤ b0+b1+b3)
    (_h5 : b1 ≤ b0+b2)
    (_h6 : a2 ≤ a1+a3)
    (_h7 : a3 ≤ a2+a4)
    (_h8 : a1+a4 ≤ a0+a2+a3)
    (_h9 : a2+a4 ≤ a0+a1+a3)
    (_h10 : a1+a3 ≤ a0+a2+a4)
    (_h11 : a4 ≤ a0+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a4)-(a3)) ((a2+a4)-(a1+a3))
  let p := a0-q
  let v : ℕ := max ((b1+b3)-(b2+b4)) ((b1)-(b2))
  let u := b0-v
  refine cut12 ha hb 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u (.acb [(0,p)] [(0,q),(1,u)] [(1,v),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.two ?_ .done)) .done) (fun hx hy => e12_s33 0 p v a1 b1 a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest15 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2 ≤ a3)
    (_h1 : a3 ≤ a2+a4)
    (_h2 : b3 ≤ b0+b1+b2+b4)
    (_h3 : b0+b4 ≤ b3)
    (_h4 : b0+b2+b4 ≤ b1+b3)
    (_h5 : a0+a2+a4 ≤ a1+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := 0
  let p := a1-q
  let u : ℕ := (b3)-(b0+b2+b4)
  let v := b1-u
  refine cut12 ha hb 1 v a2 b2 a3 b3 a4 b4 q u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.two ?_ .done)))) .done) (fun hx hy => e12_s29 1 v a2 b2 a3 b3 a4 b4 q u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest16 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0 ≤ b1)
    (_h1 : b2+b3 ≤ b4)
    (_h2 : b0+b2+b3 ≤ b1+b4)
    (_h3 : a2+a3+a4 ≤ a0+a1)
    (_h4 : a0 ≤ a1+a2+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a2+a3+a4)-(a0)
  let q := a1-p
  let v : ℕ := (((b1)-(b0))+1)/2
  let u := b1-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q u a0 b0 p v a2 b2 a3 b3 a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.two ?_ .done)))) .done) (fun hx hy => e12_s16 0 q u a0 b0 p v a2 b2 a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest17 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b0)
    (_h1 : b0+b4 ≤ b1+b2+b3)
    (_h2 : b2+b3+b4 ≤ b0+b1)
    (_h3 : a2+a3 ≤ a1+a4)
    (_h4 : a4 ≤ a1+a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((a1+a4)-(a2+a3))+1)/2
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0)-(b2+b3)
  let u := b1-v
  refine cut12 ha hb 0 a0 b0 p v a2 b2 a3 b3 a4 b4 q u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.two ?_ .done)))) .done) (fun hx hy => e12_s14 0 a0 b0 p v a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest18 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b3)
    (_h1 : b0+b3 ≤ b1+b2+b4)
    (_h2 : b0+b2+b4 ≤ b1+b3)
    (_h3 : a1 ≤ a4)
    (_h4 : a2+a4 ≤ a0+a1+a3)
    (_h5 : a1+a2+a3 ≤ a0+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a4)-(a1+a3)
  let p := a0-q
  let v : ℕ := (b3)-(b2+b4)
  let u := b1-v
  refine cut12 ha hb 0 p v a2 b2 a3 b3 a4 b4 q b0 a1 u (.acb [(0,p)] [(0,q),(1,b0),(0,a1),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.one (.one (.two ?_ .done)))) .done) (fun hx hy => e12_s11 0 p v a2 b2 a3 b3 a4 b4 q b0 a1 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest19 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b3+b4 ≤ b1+b2)
    (_h1 : b2+b3+b4 ≤ b0+b1)
    (_h2 : a2 ≤ a1+a3+a4)
    (_h3 : a3+a4 ≤ a1+a2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((a1+a3+a4)-(a2))+1)/2
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0)-(b2)
  let u := b1-v
  refine cut12 ha hb 0 a0 b0 p v a2 b2 a3 b3 a4 b4 q u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.two ?_ .done)))) .done) (fun hx hy => e12_s16 0 a0 b0 p v a2 b2 a3 b3 a4 b4 q u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest20 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a4 ≤ a0+a1+a3)
    (_h1 : b0+b2+b4 ≤ b1+b3)
    (_h2 : b3 ≤ b2+b4)
    (_h3 : a1 ≤ a4)
    (_h4 : a1+a3 ≤ a2+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a4)-(a1+a3)
  let p := a0-q
  let v : ℕ := (b2)-(b3)
  let u := b1-v
  refine cut12 ha hb 0 p v a2 b2 a3 b3 a4 b4 q b0 a1 u (.acb [(0,p)] [(0,q),(1,b0),(0,a1),(1,u)] [(1,v),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.one (.one (.two ?_ .done)))) .done) (fun hx hy => e12_s32 0 p v a2 b2 a3 b3 a4 b4 q b0 a1 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest21 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b3+b4 ≤ b1+b2)
    (_h1 : b0 ≤ b2)
    (_h2 : b0+b1+b3 ≤ b2+b4)
    (_h3 : a0+a3+a4 ≤ a1+a2)
    (_h4 : a2+a3+a4 ≤ a0+a1)
    (_h5 : a3+a4 ≤ a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max (a3+a4) ((a2+a3+a4)-(a0))
  let p := a1-q
  let u : ℕ := max ((b0+b1)-(b4)) (b0)
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s12 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest22 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b3+b4 ≤ b0+b1+b2)
    (_h1 : a4 ≤ a3)
    (_h2 : b0+b1 ≤ b3+b4)
    (_h3 : a0+a2+a3 ≤ a1+a4)
    (_h4 : a0+a2+a4 ≤ a1+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a3)-(a4)
  let p := a1-q
  let u : ℕ := (b4)-(b0+b1)
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s16 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest23 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a4 ≤ a3)
    (_h1 : b4 ≤ b1)
    (_h2 : b0+b3+b4 ≤ b1+b2)
    (_h3 : b0 ≤ b2)
    (_h4 : b0+b1 ≤ b2+b3+b4)
    (_h5 : a0+a3 ≤ a1+a2+a4)
    (_h6 : a2+a3 ≤ a0+a1+a4)
    (_h7 : a0+a4 ≤ a1+a2+a3)
    (_h8 : a3 ≤ a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a3)-(a4)) ((a2+a3)-(a0+a4))
  let p := a1-q
  let u : ℕ := max ((b0+b1)-(b3+b4)) (b0)
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s20 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest24 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b3 ≤ b0+b2+b4)
    (_h1 : b1 ≤ b0+b2)
    (_h2 : b1+b4 ≤ b0+b2+b3)
    (_h3 : b0 ≤ b1+b4)
    (_h4 : b0+b3 ≤ b1+b2+b4)
    (_h5 : a3 ≤ a4)
    (_h6 : a0+a4 ≤ a1+a2+a3)
    (_h7 : a0+a2+a3 ≤ a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a4)-(a2+a3)
  let p := a1-q
  let u : ℕ := max ((b1)-(b0)) ((b1+b4)-(b0+b3))
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s27 1 v a3 b3 a4 b4 q b1 a2 u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest25 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0 ≤ b1+b2)
    (_h1 : b3 ≤ b4)
    (_h2 : b0+b3 ≤ b1+b2+b4)
    (_h3 : b1 ≤ b0+b2)
    (_h4 : a2+a3+a4 ≤ a0+a1)
    (_h5 : a0+a2 ≤ a1+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a3+a4)-(a0)
  let q := a1-p
  let v : ℕ := (((b1+b2)-(b0))+1)/2
  let u := b2-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 u a0 b0 p v a3 b3 a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s6 0 q b1 a2 u a0 b0 p v a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest26 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a4 ≤ a3)
    (_h1 : b1+b3 ≤ b0+b2+b4)
    (_h2 : b1 ≤ b2)
    (_h3 : b2 ≤ b0+b1+b3)
    (_h4 : b0+b1 ≤ b2+b3)
    (_h5 : a0+a4 ≤ a1+a2+a3)
    (_h6 : a3 ≤ a0+a4)
    (_h7 : a2+a3 ≤ a0+a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a0+a4)-(a2+a3)
  let q := a1-p
  let u : ℕ := max (b1) ((((b0+b1+b2)-(b3))+1)/2)
  let v := b2-u
  obtain ⟨mu,eu⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 u a0 b0 p v a3 b3 a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s30 0 q b1 a2 u a0 b0 p v a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest27 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a3+a4 ≤ a0+a2)
    (_h1 : b1+b4 ≤ b0+b2+b3)
    (_h2 : b0+b3 ≤ b1+b4)
    (_h3 : a2 ≤ a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a1)-(a2)
  let q := a1-p
  let v : ℕ := (b4)-(b0+b3)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s2 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest28 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b4 ≤ b1)
    (_h1 : b0 ≤ b3)
    (_h2 : b3+b4 ≤ b0+b1+b2)
    (_h3 : b0+b1 ≤ b2+b3+b4)
    (_h4 : a4 ≤ a3)
    (_h5 : a1+a4 ≤ a0+a2+a3)
    (_h6 : a2 ≤ a1)
    (_h7 : a2+a3 ≤ a0+a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a1+a4)-(a2+a3)
  let q := a1-p
  let v : ℕ := (b3+b4)-(b0+b1)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s9 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest29 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b3 ≤ b0)
    (_h1 : b0+b1 ≤ b2+b3+b4)
    (_h2 : b1+b3+b4 ≤ b0+b2)
    (_h3 : a3+a4 ≤ a1+a2)
    (_h4 : a2 ≤ a1+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((a1+a2)-(a3+a4))+1)/2
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0)-(b3+b4)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s14 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest30 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b1+b4 ≤ b2+b3)
    (_h1 : b1+b3+b4 ≤ b0+b2)
    (_h2 : a3 ≤ a1+a2+a4)
    (_h3 : a2+a4 ≤ a1+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((a1+a2+a4)-(a3))+1)/2
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0)-(b3)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s16 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest31 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b1 ≤ b2+b3+b4)
    (_h1 : b4 ≤ b1)
    (_h2 : b3+b4 ≤ b0+b1)
    (_h3 : b0 ≤ b2+b3)
    (_h4 : a2+a4 ≤ a1+a3)
    (_h5 : a2+a3 ≤ a1+a4)
    (_h6 : a2 ≤ a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((a1+a4)-(a2+a3))+1)/2
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0)-(b3)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s17 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest32 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b1+b4 ≤ b2+b3)
    (_h1 : b4 ≤ b3)
    (_h2 : b3 ≤ b0+b1+b4)
    (_h3 : a3 ≤ a4)
    (_h4 : a1+a3 ≤ a0+a2+a4)
    (_h5 : a2+a3 ≤ a1+a4)
    (_h6 : a4 ≤ a1+a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max ((a1)-(a2)) ((((a1+a4)-(a2+a3))+1)/2)
  let q := a1-p
  obtain ⟨mp,ep⟩ := id ha
  let v : ℕ := (b0+b4)-(b3)
  let u := b2-v
  refine cut12 ha hb 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u (.acb [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s18 0 a0 b0 p v a3 b3 a4 b4 q b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest33 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a3 ≤ a0+a1+a4)
    (_h1 : b0+b4 ≤ b3)
    (_h2 : b3 ≤ b0+b1+b2+b4)
    (_h3 : b0+b1+b4 ≤ b2+b3)
    (_h4 : a1 ≤ a2)
    (_h5 : a1+a4 ≤ a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a2)-(a1+a4)
  let p := a0-q
  let v : ℕ := (b3)-(b0+b1+b4)
  let u := b2-v
  refine cut12 ha hb 0 p v a3 b3 a4 b4 q b0 a1 b1 a2 u (.acb [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))) .done) (fun hx hy => e12_s26 0 p v a3 b3 a4 b4 q b0 a1 b1 a2 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest34 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1 ≤ b0)
    (_h1 : b1+b2+b4 ≤ b0+b3)
    (_h2 : b0+b4 ≤ b1+b2+b3)
    (_h3 : a2 ≤ a3)
    (_h4 : a4 ≤ a1)
    (_h5 : a1+a2 ≤ a0+a3+a4)
    (_h6 : a3+a4 ≤ a0+a1+a2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a1+a2)-(a3+a4)
  let p := a0-q
  let u : ℕ := (b1+b2)-(b0)
  let v := b3-u
  refine cut12 ha hb 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s9 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest35 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b2+b4 ≤ b1+b3)
    (_h1 : b0 ≤ b1)
    (_h2 : b1 ≤ b0+b2+b4)
    (_h3 : a2 ≤ a1+a3)
    (_h4 : a1 ≤ a2+a4)
    (_h5 : a3+a4 ≤ a0+a1+a2)
    (_h6 : a2+a4 ≤ a0+a1+a3)
    (_h7 : a1+a3 ≤ a0+a2+a4)
    (_h8 : a4 ≤ a0+a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a2+a4)-(a1+a3)) ((a4)-(a1))
  let p := a0-q
  let u : ℕ := (b0+b2)-(b1)
  let v := b3-u
  refine cut12 ha hb 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s20 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest36 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b2+b4 ≤ b1+b3)
    (_h1 : a0+a2+a4 ≤ a1+a3)
    (_h2 : b1 ≤ b2+b4)
    (_h3 : b0 ≤ b3)
    (_h4 : a3 ≤ a0+a2)
    (_h5 : a4 ≤ a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a2+a4)-(a3)) (a4)
  let p := a1-q
  let u : ℕ := max (b0) ((b0+b2)-(b1))
  let v := b3-u
  refine cut12 ha hb 1 v a4 b4 q b1 a2 b2 a3 u a0 b0 p (.cba [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s33 1 v a4 b4 q b1 a2 b2 a3 u a0 b0 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest37 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0 ≤ b1+b2+b3)
    (_h1 : b1+b2 ≤ b0+b3)
    (_h2 : a2+a3+a4 ≤ a0+a1)
    (_h3 : a0+a2+a3 ≤ a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a4)-(a0)
  let q := a1-p
  let v : ℕ := (((b1+b2+b3)-(b0))+1)/2
  let u := b3-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s2 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest38 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a2+a3 ≤ a1+a4)
    (_h1 : b1+b2+b3 ≤ b0+b4)
    (_h2 : b0 ≤ b1+b2+b3+b4)
    (_h3 : b1+b2 ≤ b0)
    (_h4 : a4 ≤ a0) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := 0
  let q := a1-p
  let v : ℕ := (b1+b2+b3)-(b0)
  let u := b3-v
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s3 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_) <;> omega

lemma coneTest39 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2+b4 ≤ b0+b3)
    (_h1 : b0 ≤ b1+b4)
    (_h2 : b2 ≤ b3)
    (_h3 : a2 ≤ a1)
    (_h4 : a2+a3+a4 ≤ a0+a1)
    (_h5 : a1+a4 ≤ a0+a2+a3)
    (_h6 : a4 ≤ a0) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a1+a4)-(a2+a3)) (a4)
  let p := a0-q
  let u : ℕ := max (b2) ((b1+b2)-(b0))
  let v := b3-u
  refine cut12 ha hb 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.two ?_ (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s31 1 v a4 b4 q b0 a1 b1 a2 b2 a3 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest40 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a3+a4 ≤ a0+a1)
    (_h1 : b2 ≤ b1)
    (_h2 : b0+b1 ≤ b2+b3)
    (_h3 : b0+b2 ≤ b1+b3)
    (_h4 : a0 ≤ a2+a3)
    (_h5 : a4 ≤ a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a0+a1)-(a2+a3+a4)
  let p := a1-q
  let v : ℕ := (((b0+b2+b3)-(b1))+1)/2
  let u := b3-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s17 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest41 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a4 ≤ a0+a1+a3)
    (_h1 : b1 ≤ b2)
    (_h2 : b0+b1 ≤ b2+b3)
    (_h3 : b2 ≤ b0+b1+b3)
    (_h4 : a3 ≤ a2)
    (_h5 : a4 ≤ a0+a1)
    (_h6 : a0+a3 ≤ a2+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a4)-(a0)
  let q := a1-p
  let v : ℕ := (((b2+b3)-(b0+b1))+1)/2
  let u := b3-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s23 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest42 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b0+b1+b3)
    (_h1 : b1+b3 ≤ b0+b2+b4)
    (_h2 : b1 ≤ b2)
    (_h3 : b0+b1 ≤ b2+b3)
    (_h4 : a0+a2+a4 ≤ a1+a3)
    (_h5 : a0+a4 ≤ a1)
    (_h6 : a0+a3+a4 ≤ a1+a2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max (a0+a4) ((a0+a3+a4)-(a2))
  let q := a1-p
  let v : ℕ := max ((b1+b3)-(b2)) ((((b0+b1+b3)-(b2))+1)/2)
  let u := b3-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s28 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest43 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1 ≤ b2)
    (_h1 : b0+b2 ≤ b1+b3)
    (_h2 : b0+b1 ≤ b2+b3)
    (_h3 : a0 ≤ a3)
    (_h4 : a0+a2+a4 ≤ a1+a3)
    (_h5 : a4 ≤ a1)
    (_h6 : a3+a4 ≤ a0+a1+a2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max (a4) ((a3+a4)-(a0+a2))
  let q := a1-p
  let v : ℕ := (((b0+b1+b3)-(b2))+1)/2
  let u := b3-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 (.bac [(0,a0),(1,b0),(0,p)] [(0,q),(1,b1),(0,a2),(1,b2),(0,a3),(1,u)] [(1,v),(0,a4),(1,b4)] (.one (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done)))))))) .done) (fun hx hy => e12_s30 0 q b1 a2 b2 a3 u a0 b0 p v a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest44 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a3 ≤ a0+a2+a4)
    (_h1 : a0 ≤ a1)
    (_h2 : a0+a3+a4 ≤ a1+a2)
    (_h3 : b4 ≤ b2+b3)
    (_h4 : b2+b3 ≤ b0+b1+b4)
    (_h5 : b0+b4 ≤ b1+b2+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b2+b3)-(b0+b4)
  let p := b1-q
  let u : ℕ := (a1)-(a0+a4)
  let v := a2-u
  refine cut10 ha hb 0 v b2 a3 b3 a4 (b4+q) (u+a0) b0 a1 p (.cba [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.two ?_ .done))))) (.one (.one (.one (.one (.one (.two rfl (.two rfl .done)))))))) (fun hx hy => e10_s2 0 v b2 a3 b3 a4 (b4+q) (u+a0) b0 a1 p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest45 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a3+a4 ≤ a0+a1+a2)
    (_h1 : a0+a1 ≤ a2+a3+a4)
    (_h2 : b0 ≤ b1)
    (_h3 : b2+b3 ≤ b4)
    (_h4 : b0+b2+b3 ≤ b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b1)-(b0))+1)/2
  let q := b1-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (((a2+a3+a4)-(a0+a1))+1)/2
  let v := a2-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q (u+a0) b0 a1 p v b2 a3 b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.two ?_ .done))))) (.pad (.one (.two rfl .done)))) (fun hx hy => e12_s16 0 0 q (u+a0) b0 a1 p v b2 a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest46 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b3 ≤ b1+b2+b4)
    (_h1 : b2 ≤ b3)
    (_h2 : b0+b1+b2 ≤ b3+b4)
    (_h3 : a1 ≤ a2+a3)
    (_h4 : a2+a4 ≤ a0+a1+a3)
    (_h5 : a2+a3 ≤ a0+a1+a4)
    (_h6 : a1+a4 ≤ a0+a2+a3)
    (_h7 : a2 ≤ a0+a1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a2+a3)-(a1+a4)) ((a2)-(a1))
  let p := a0-q
  let u : ℕ := (b3)-(b1+b2)
  let v := b4-u
  refine cut12 ha hb 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,u)] [(1,v)] (.two ?_ (.one (.one (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))))) .done) (fun hx hy => e12_s7 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest47 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1 ≤ a0)
    (_h1 : a0+a4 ≤ a1+a2+a3)
    (_h2 : a1+a3+a4 ≤ a0+a2)
    (_h3 : b3+b4 ≤ b0+b1+b2)
    (_h4 : b0+b2 ≤ b1+b3+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b1+b3+b4)-(b0+b2))+1)/2
  let q := b1-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a1+a3)
  let u := a2-v
  refine cut12 ha hb 1 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u (.acb [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.two ?_ .done))))) (.pad (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))))) (fun hx hy => e12_s14 1 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest48 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b2 ≤ b1+b3+b4)
    (_h1 : b3 ≤ b2)
    (_h2 : b0+b1+b3 ≤ b2+b4)
    (_h3 : a1 ≤ a2)
    (_h4 : a2+a4 ≤ a0+a1+a3)
    (_h5 : a1+a3+a4 ≤ a0+a2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a2)-(a1+a3)
  let p := a0-q
  let u : ℕ := (b2)-(b1+b3)
  let v := b4-u
  refine cut12 ha hb 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,u)] [(1,v)] (.two ?_ (.one (.one (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))))) .done) (fun hx hy => e12_s11 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest49 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b3 ≤ b0+b1+b2+b4)
    (_h1 : b1+b2 ≤ b3)
    (_h2 : b0+b1+b2 ≤ b3+b4)
    (_h3 : a1+a2+a4 ≤ a0+a3)
    (_h4 : a1+a2+a3 ≤ a0+a4)
    (_h5 : a1+a2 ≤ a0) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((a1+a2+a3)-(a4)) (a1+a2)
  let p := a0-q
  let u : ℕ := (b3)-(b0+b1+b2)
  let v := b4-u
  refine cut12 ha hb 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,u)] [(1,v)] (.two ?_ (.one (.one (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))))) .done) (fun hx hy => e12_s15 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest50 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0 ≤ a1)
    (_h1 : a1+a4 ≤ a0+a2+a3)
    (_h2 : a0+a3+a4 ≤ a1+a2)
    (_h3 : b0+b2 ≤ b1+b3+b4)
    (_h4 : b0+b3+b4 ≤ b1+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((b2)-(b3+b4)) ((((b1+b2)-(b0+b3+b4))+1)/2)
  let p := b1-q
  obtain ⟨mq,eq⟩ := id hb
  let v : ℕ := (a1)-(a0+a3)
  let u := a2-v
  refine cut12 ha hb 1 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u (.acb [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.two ?_ .done))))) (.pad (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))))) (fun hx hy => e12_s27 1 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest51 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2 ≤ b0)
    (_h1 : b1+b2+b3 ≤ b0+b4)
    (_h2 : b0 ≤ b1+b2+b3+b4)
    (_h3 : a2+a3 ≤ a4)
    (_h4 : a1+a2+a3 ≤ a0+a4)
    (_h5 : a4 ≤ a0+a1+a2+a3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a1+a2+a3)-(a4)
  let p := a0-q
  let u : ℕ := (b1+b2+b3)-(b0)
  let v := b4-u
  refine cut12 ha hb 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p (.cba [(0,p)] [(0,q),(1,b0),(0,a1),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,u)] [(1,v)] (.two ?_ (.one (.one (.one (.one (.one (.one (.one (.one (.two ?_ .done)))))))))) .done) (fun hx hy => e12_s22 1 v q b0 a1 b1 a2 b2 a3 b3 a4 u p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest52 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a3+a4 ≤ a2)
    (_h1 : a1 ≤ a0)
    (_h2 : a1+a3+a4 ≤ a0+a2)
    (_h3 : b2+b3+b4 ≤ b0+b1)
    (_h4 : b0 ≤ b1+b2+b3+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (((b0+b1)-(b2+b3+b4))+1)/2
  let p := b1-q
  obtain ⟨mq,eq⟩ := id hb
  let v : ℕ := (((a2)-(a3+a4))+1)/2
  let u := a2-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u 0 (.acb [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.two ?_ .done))))) (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.pad .done))))))))))))) (fun hx hy => e12_s5 0 a0 b0 a1 p v b2 a3 b3 a4 (b4+q) u 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest53 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a3+a4 ≤ a0+a1)
    (_h1 : b3 ≤ b1+b2)
    (_h2 : a0 ≤ a3+a4)
    (_h3 : b1+b2 ≤ b0+b3+b4)
    (_h4 : b3+b4 ≤ b0+b1+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b1+b2)-(b3+b4)
  let p := b0-q
  let u : ℕ := (a4)-(a0)
  let v := a1-u
  refine cut10 ha hb 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.two rfl .done)))))))))) (fun hx hy => e10_s2 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest54 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2 ≤ b3)
    (_h1 : a2+a4 ≤ a0+a1+a3)
    (_h2 : a0 ≤ a4)
    (_h3 : a0+a2+a3 ≤ a1+a4)
    (_h4 : b3 ≤ b0+b1+b2+b4)
    (_h5 : b1+b2+b4 ≤ b0+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b3)-(b1+b2+b4)
  let p := b0-q
  let u : ℕ := (a4)-(a0+a3)
  let v := a1-u
  refine cut10 ha hb 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.two rfl .done)))))))))) (fun hx hy => e10_s4 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest55 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a4 ≤ a0+a2+a3)
    (_h1 : a1 ≤ a0+a3)
    (_h2 : a1+a2 ≤ a0+a3+a4)
    (_h3 : a0 ≤ a1+a2)
    (_h4 : a0+a4 ≤ a1+a2+a3)
    (_h5 : b4 ≤ b2+b3)
    (_h6 : b0+b3 ≤ b1+b2+b4)
    (_h7 : b2+b3 ≤ b0+b1+b4)
    (_h8 : b0+b4 ≤ b1+b2+b3)
    (_h9 : b3 ≤ b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((b3)-(b4)) ((b2+b3)-(b0+b4))
  let p := b1-q
  let u : ℕ := max ((a1+a2)-(a0+a4)) ((a1)-(a0))
  let v := a3-u
  refine cut10 ha hb 0 v b3 a4 (b4+q) a2 b2 (u+a0) b0 a1 p (.cba [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.two rfl (.one (.one (.two rfl .done)))))))) (fun hx hy => e10_s12 0 v b3 a4 (b4+q) a2 b2 (u+a0) b0 a1 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest56 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1 ≤ b2)
    (_h1 : b2 ≤ b1+b3)
    (_h2 : a3 ≤ a0+a1+a2+a4)
    (_h3 : a0+a4 ≤ a3)
    (_h4 : a0+a2+a4 ≤ a1+a3)
    (_h5 : b1+b3+b4 ≤ b0+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := 0
  let p := b0-q
  let u : ℕ := (a3)-(a0+a2+a4)
  let v := a1-u
  refine cut10 ha hb 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.two rfl .done)))))))))) (fun hx hy => e10_s11 0 v b1 a2 b2 a3 b3 a4 (b4+q) (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest57 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a4 ≤ a0+a1+a2+a3)
    (_h1 : a0+a1+a2 ≤ a3+a4)
    (_h2 : b0+b2 ≤ b1)
    (_h3 : b3 ≤ b4)
    (_h4 : b0+b2+b3 ≤ b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b1)-(b0+b2))+1)/2
  let q := b1-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (((a3+a4)-(a0+a1+a2))+1)/2
  let v := a3-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.two rfl .done)))))) (fun hx hy => e12_s14 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest58 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a4 ≤ a0+a2+a3)
    (_h1 : a0+a2 ≤ a1+a3+a4)
    (_h2 : b1+b3 ≤ b0+b2+b4)
    (_h3 : b2 ≤ b1)
    (_h4 : b0+b2+b3 ≤ b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (b1)-(b0+b2)
  let q := b1-p
  let u : ℕ := (((a1+a3+a4)-(a0+a2))+1)/2
  let v := a3-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.two rfl .done)))))) (fun hx hy => e12_s16 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest59 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a4 ≤ a0+a2+a3)
    (_h1 : a4 ≤ a3)
    (_h2 : a0+a2+a4 ≤ a1+a3)
    (_h3 : b1 ≤ b0+b2+b3)
    (_h4 : b2+b3 ≤ b0+b1+b4)
    (_h5 : b2 ≤ b1)
    (_h6 : b0+b2 ≤ b1+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max (b2) ((((b0+b1+b2)-(b3))+1)/2)
  let p := b1-q
  obtain ⟨mq,eq⟩ := id hb
  let u : ℕ := (((a1+a3)-(a0+a2+a4))+1)/2
  let v := a3-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.two rfl .done)))))) (fun hx hy => e12_s17 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest60 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b1+b3 ≤ b2+b4)
    (_h1 : a1+a2+a4 ≤ a0+a3)
    (_h2 : a0 ≤ a1+a2+a3+a4)
    (_h3 : b2 ≤ b0+b1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (b1)-(b2)
  let q := b1-p
  let v : ℕ := (((a0+a3)-(a1+a2+a4))+1)/2
  let u := a3-v
  obtain ⟨mv,ev⟩ := id ha
  refine cut12 ha hb 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,p)] [(1,q),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.two ?_ (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.two rfl .done)))))) (fun hx hy => e12_s29 0 0 q a2 b2 (u+a0) b0 a1 p v b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest61 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a3+a4 ≤ a0+a1)
    (_h1 : a0 ≤ a1+a2+a3+a4)
    (_h2 : b1+b2+b3 ≤ b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := ((b0)+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (((a1+a2+a3+a4)-(a0))+1)/2
  let v := a1-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q (u+a0) p v b1 a2 b2 a3 b3 a4 b4 (.bac [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.pad (.one (.two rfl .done)))) (fun hx hy => e12_s21 0 0 q (u+a0) p v b1 a2 b2 a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_) <;> omega

lemma coneTest62 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b4 ≤ b3)
    (_h1 : a2+a3 ≤ a4)
    (_h2 : a0 ≤ a1)
    (_h3 : a0+a4 ≤ a1+a2+a3)
    (_h4 : b1+b2+b3 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (b1+b2+b3)-(b4)
  let q := b0-p
  let u : ℕ := (((a1+a2+a3)-(a0+a4))+1)/2
  let v := a1-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 1 q (u+a0) p v b1 a2 b2 a3 b3 a4 b4 0 (.bac [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.one (.two rfl (.one (.one (.one (.one (.one (.one (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s22 1 q (u+a0) p v b1 a2 b2 a3 b3 a4 b4 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest63 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2 ≤ a0)
    (_h1 : a0+a4 ≤ a1+a2+a3)
    (_h2 : a2+a3+a4 ≤ a0+a1)
    (_h3 : b1+b2 ≤ b0+b3+b4)
    (_h4 : b3+b4 ≤ b0+b1+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b3+b4)-(b1+b2))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a2+a3)
  let u := a1-v
  refine cut12 ha hb 1 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u (.acb [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.pad (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))))) (fun hx hy => e12_s14 1 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest64 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a3+a4 ≤ a1+a2)
    (_h1 : a2+a3+a4 ≤ a0+a1)
    (_h2 : b1 ≤ b0+b2+b3+b4)
    (_h3 : b2+b3+b4 ≤ b0+b1) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b2+b3+b4)-(b1))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a2)
  let u := a1-v
  refine cut12 ha hb 1 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u (.acb [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.pad (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))))) (fun hx hy => e12_s16 1 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest65 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a1 ≤ a2+a3+a4)
    (_h1 : b0+b1+b3+b4 ≤ b2)
    (_h2 : a3+a4 ≤ a0) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := 0
  let p := a2-q
  let u : ℕ := b0+b1
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p (.cba [(0,a0),(1,b0),(0,a1),(1,b1),(0,p)] [(0,q),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.one (.two ?_ (.two ?_ .done)))))) .done) (fun hx hy => e12_s3 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p hx hy ?_ ?_ ?_ ?_) <;> omega

lemma coneTest66 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a2+a3 ≤ a0+a4)
    (_h1 : a2+a3+a4 ≤ a0+a1)
    (_h2 : b4 ≤ b0+b1+b2+b3)
    (_h3 : b1+b2+b3 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b4)-(b1+b2+b3))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a1)-(a4)
  let u := a1-v
  refine cut12 ha hb 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u 0 (.acb [(0,a0),(1,p)] [(1,q),(0,u)] [(0,v),(1,b1),(0,a2),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.two ?_ .done))) (.one (.one (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.pad .done))))))))))))) (fun hx hy => e12_s1 0 a0 p v b1 a2 b2 a3 b3 a4 (b4+q) u 0 hx hy ?_ ?_ ?_ ?_) <;> omega

lemma coneTest67 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b3 ≤ b0+b2+b4)
    (_h1 : b0 ≤ b1)
    (_h2 : b0+b3+b4 ≤ b1+b2)
    (_h3 : a0 ≤ a3+a4)
    (_h4 : a3+a4 ≤ a0+a1+a2)
    (_h5 : a0+a1 ≤ a2+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a3+a4)-(a0+a1)
  let p := a2-q
  let u : ℕ := (b1)-(b0+b4)
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p (.cba [(0,a0),(1,b0),(0,a1),(1,b1),(0,p)] [(0,q),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.one (.two ?_ (.two ?_ .done)))))) .done) (fun hx hy => e12_s5 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest68 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b0+b3 ≤ b1+b2+b4)
    (_h1 : a1+a4 ≤ a0+a2+a3)
    (_h2 : b1 ≤ b0)
    (_h3 : b1+b4 ≤ b0+b3)
    (_h4 : a3 ≤ a4)
    (_h5 : a0+a3 ≤ a1+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (a4)-(a0+a3)
  let p := a2-q
  let u : ℕ := (b0)-(b1+b4)
  let v := b2-u
  refine cut12 ha hb 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p (.cba [(0,a0),(1,b0),(0,a1),(1,b1),(0,p)] [(0,q),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.one (.two ?_ (.two ?_ .done)))))) .done) (fun hx hy => e12_s28 1 v a3 b3 a4 b4 q u a0 b0 a1 b1 p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest69 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1 ≤ b0+b2)
    (_h1 : b3 ≤ b4)
    (_h2 : b1+b3 ≤ b0+b2+b4)
    (_h3 : b0 ≤ b1+b2)
    (_h4 : a0+a3+a4 ≤ a1+a2)
    (_h5 : a0+a1 ≤ a2+a3+a4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (a3+a4)-(a1)
  let q := a2-p
  let v : ℕ := (((b0+b2)-(b1))+1)/2
  let u := b2-v
  obtain ⟨mv,ev⟩ := id hb
  refine cut12 ha hb 0 q u a0 b0 a1 b1 p v a3 b3 a4 b4 (.bac [(0,a0),(1,b0),(0,a1),(1,b1),(0,p)] [(0,q),(1,u)] [(1,v),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.one (.one (.one (.two ?_ (.two ?_ .done)))))) .done) (fun hx hy => e12_s6 0 q u a0 b0 a1 b1 p v a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest70 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2+b3 ≤ b0+b4)
    (_h1 : a1+a3 ≤ a0+a2+a4)
    (_h2 : a0 ≤ a1)
    (_h3 : a0+a3+a4 ≤ a1+a2)
    (_h4 : b4 ≤ b1+b2+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b2+b3)-(b4)
  let p := b0-q
  let u : ℕ := (a1)-(a0+a4)
  let v := a2-u
  refine cut10 ha hb 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s4 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest71 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a3+a4 ≤ a0+a2)
    (_h1 : a0 ≤ a1+a3+a4)
    (_h2 : b3+b4 ≤ b2)
    (_h3 : b2 ≤ b0+b1+b3+b4)
    (_h4 : b1+b3+b4 ≤ b0+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b2)-(b1+b3+b4)
  let p := b0-q
  let u : ℕ := (a1+a4)-(a0)
  let v := a2-u
  refine cut10 ha hb 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s5 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest72 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a3+a4 ≤ a0+a1+a2)
    (_h1 : b3 ≤ b2)
    (_h2 : a0+a1 ≤ a3+a4)
    (_h3 : b1+b2 ≤ b0+b3+b4)
    (_h4 : b1+b3+b4 ≤ b0+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b2)-(b3+b4)
  let p := b0-q
  let u : ℕ := (a4)-(a0+a1)
  let v := a2-u
  refine cut10 ha hb 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s6 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest73 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b2 ≤ b3)
    (_h1 : a4 ≤ a0+a1+a2+a3)
    (_h2 : a0+a1 ≤ a4)
    (_h3 : a0+a1+a3 ≤ a2+a4)
    (_h4 : b1+b3 ≤ b0+b2+b4)
    (_h5 : b1+b2+b4 ≤ b0+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b3)-(b2+b4)
  let p := b0-q
  let u : ℕ := (a4)-(a0+a1+a3)
  let v := a2-u
  refine cut10 ha hb 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.two rfl (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s11 0 v b2 a3 b3 a4 (b4+q) a1 b1 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest74 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a3+a4 ≤ a0+a1+a2)
    (_h1 : a0+a1 ≤ a2+a3+a4)
    (_h2 : b1 ≤ b0)
    (_h3 : b2+b3 ≤ b4)
    (_h4 : b1+b2+b3 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0)-(b1))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (((a2+a3+a4)-(a0+a1))+1)/2
  let v := a2-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q a1 b1 (u+a0) p v b2 a3 b3 a4 b4 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.pad (.one (.one (.one (.two rfl .done)))))) (fun hx hy => e12_s16 0 0 q a1 b1 (u+a0) p v b2 a3 b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest75 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a1+a4 ≤ a2+a3)
    (_h1 : a1+a3+a4 ≤ a0+a2)
    (_h2 : b2 ≤ b0+b1+b3+b4)
    (_h3 : b1+b3+b4 ≤ b0+b2) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b1+b3+b4)-(b2))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a3)
  let u := a2-v
  refine cut12 ha hb 1 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.pad (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e12_s16 1 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest76 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a0+a1 ≤ a2+a3+a4)
    (_h1 : a4 ≤ a1)
    (_h2 : a3+a4 ≤ a0+a1)
    (_h3 : a0 ≤ a2+a3)
    (_h4 : b1+b3 ≤ b0+b2+b4)
    (_h5 : b1+b2 ≤ b0+b3+b4)
    (_h6 : b3+b4 ≤ b0+b1+b2)
    (_h7 : b1 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0+b3+b4)-(b1+b2))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let v : ℕ := (a0)-(a3)
  let u := a2-v
  refine cut12 ha hb 1 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.pad (.one (.one (.one (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e12_s17 1 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest77 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1 ≤ a2)
    (_h1 : a2+a3 ≤ a0+a1+a4)
    (_h2 : a1+a3+a4 ≤ a0+a2)
    (_h3 : b1+b4 ≤ b0+b2+b3)
    (_h4 : b2+b3 ≤ b0+b1+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (((b0+b2+b3)-(b1+b4))+1)/2
  let p := b0-q
  obtain ⟨mq,eq⟩ := id hb
  let v : ℕ := (a2)-(a1+a4)
  let u := a2-v
  refine cut12 ha hb 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u 0 (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s2 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest78 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a3+a4 ≤ a0+a1)
    (_h1 : a1 ≤ a2+a3+a4)
    (_h2 : a4 ≤ a1)
    (_h3 : b1+b3 ≤ b0+b2+b4)
    (_h4 : b3 ≤ b0+b2)
    (_h5 : b3+b4 ≤ b0+b1+b2)
    (_h6 : b1+b2 ≤ b0+b3+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := max ((b3)-(b2)) ((((b0+b3+b4)-(b1+b2))+1)/2)
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (a1)-(a3+a4)
  let v := a2-u
  refine cut12 ha hb 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u 0 (.acb [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,u)] [(0,v),(1,b2),(0,a3),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.two ?_ .done))))) (.one (.one (.one (.one (.one (.one (.one (.two rfl (.one (.one (.one (.pad .done))))))))))))) (fun hx hy => e12_s7 0 a0 p v b2 a3 b3 a4 (b4+q) a1 b1 u 0 hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest79 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a1+a4 ≤ a0+a2+a3)
    (_h1 : a0+a2 ≤ a1+a4)
    (_h2 : b4 ≤ b3)
    (_h3 : b2+b3 ≤ b0+b1+b4)
    (_h4 : b1+b2+b4 ≤ b0+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b3)-(b1+b4)
  let p := b0-q
  let u : ℕ := (a1)-(a0+a2)
  let v := a3-u
  refine cut10 ha hb 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.two rfl (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s6 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest80 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : b1+b2+b3 ≤ b0+b4)
    (_h1 : a2+a4 ≤ a0+a1+a3)
    (_h2 : a2 ≤ a0+a3)
    (_h3 : a1+a2 ≤ a0+a3+a4)
    (_h4 : a0 ≤ a1+a2)
    (_h5 : a0+a4 ≤ a1+a2+a3)
    (_h6 : b4 ≤ b1+b2+b3) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := (b1+b3)-(b4)
  let p := b0-q
  let u : ℕ := max ((a1+a2)-(a0+a4)) ((a2)-(a0))
  let v := a3-u
  refine cut10 ha hb 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.two rfl (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s10 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest81 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a2+a4 ≤ a0+a1+a3)
    (_h1 : a0 ≤ a2)
    (_h2 : a0+a1 ≤ a2+a4)
    (_h3 : b4 ≤ b1+b3)
    (_h4 : b2+b3 ≤ b0+b1+b4)
    (_h5 : b1+b3 ≤ b0+b2+b4)
    (_h6 : b2+b4 ≤ b0+b1+b3)
    (_h7 : b3 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let q : ℕ := max ((b1+b3)-(b2+b4)) ((b3)-(b4))
  let p := b0-q
  let u : ℕ := (a2)-(a0+a1)
  let v := a3-u
  refine cut10 ha hb 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p (.cba [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.one (.one (.one (.two rfl (.one (.one (.one (.one (.two rfl .done)))))))))) (fun hx hy => e10_s12 0 v b3 a4 (b4+q) a1 b1 a2 b2 (u+a0) p hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

lemma coneTest82 (ha : Even (a0+a1+a2+a3+a4)) (hb : Even (b0+b1+b2+b3+b4))
    (_h0 : a4 ≤ a0+a1+a2+a3)
    (_h1 : a0+a1+a2 ≤ a3+a4)
    (_h2 : b1+b2 ≤ b0)
    (_h3 : b3 ≤ b4)
    (_h4 : b1+b2+b3 ≤ b0+b4) :
    CutSS (ten a0 b0 a1 b1 a2 b2 a3 b3 a4 b4) := by
  let p : ℕ := (((b0)-(b1+b2))+1)/2
  let q := b0-p
  obtain ⟨mp,ep⟩ := id hb
  let u : ℕ := (((a3+a4)-(a0+a1+a2))+1)/2
  let v := a3-u
  obtain ⟨mu,eu⟩ := id ha
  refine cut12 ha hb 0 0 q a1 b1 a2 b2 (u+a0) p v b3 a4 b4 (.bac [(0,a0),(1,p)] [(1,q),(0,a1),(1,b1),(0,a2),(1,b2),(0,u)] [(0,v),(1,b3),(0,a4),(1,b4)] (.one (.two ?_ (.one (.one (.one (.one (.two ?_ .done))))))) (.pad (.one (.one (.one (.one (.one (.two rfl .done)))))))) (fun hx hy => e12_s14 0 0 q a1 b1 a2 b2 (u+a0) p v b3 a4 b4 hx hy ?_ ?_ ?_ ?_ ?_ ?_) <;> omega

end

end ShufTen

namespace ShufTen
namespace Cover

/- The first implications apply cones to successive lengths or to their
reversal. Arithmetic implications are proved independently. The subsequent
lemmas propagate comparisons following from earlier results until a
contradiction. Each comparison is paired with its strict opposite. -/

variable {a b c d e f g h i j : ℕ}

def Gap (a b c d e f g h i j : ℕ) : Prop :=
  Even (a+c+e+g+i) ∧ Even (b+d+f+h+j) ∧ ¬ CutSS (ten a b c d e f g h i j)

lemma rev_even {l m n p q : ℕ} (h : Even (l+m+n+p+q)) : Even (q+p+n+m+l) := by
  rw [show q+p+n+m+l = l+m+n+p+q by omega]
  exact h

lemma flip_le {x y : ℕ} (h : ¬ x ≤ y) : y ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge h)
lemma Y {p : Prop} (h : ¬p → False) : p := Classical.byContradiction h

lemma k1 (z : Gap a b c d e f g h i j) : h<=b+d+f+j → c+e+i<=a+g → ¬g+i<=a+c+e → d+f+j<=b+h → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest0 a b c d e f g h i j z.1 z.2.1 (flip_le x2) x1 x0 x3)

lemma k2 (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → c+i<=a+e → f+h<=b+d+j → d+j<=b+f+h → f<=d → ¬e<=c → ¬g+i<=a → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest1 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x0) (flip_le x5) x1 (flip_le x6) x2 x3)

lemma k3 (z : Gap a b c d e f g h i j) : i<=c → ¬c+g<=a+e+i → ¬e+g+i<=a+c → ¬g<=a → d+h<=b+f+j → f+h+j<=b+d → f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest2 a b c d e f g h i j z.1 z.2.1 x6 x0 (flip_le x1) (flip_le x2) (flip_le x3) x4 x5)

lemma k4 (z : Gap a b c d e f g h i j) : g<=a+c+e+i → c+e+i<=a+g → d+f+j<=b+h → h<=b+d+f+j → ¬g<=c+e → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest3 a b c d e f g h i j z.1 z.2.1 (flip_le x4) x0 x1 x2 x3)

lemma k5 (z : Gap a b c d e f g h i j) : d+j<=b+f+h → h<=b+j → f+h<=b+d+j → g+i<=a+c+e → ¬i<=c → ¬g+i<=c+e → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest4 a b c d e f g h i j z.1 z.2.1 x3 (flip_le x4) (flip_le x5) (flip_le x6) x0 x1 x2)

lemma k6 (z : Gap a b c d e f g h i j) : c+e+g<=a+i → f+h<=b+d+j → ¬e+g<=a → ¬f+h<=d+j → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest5 a b c d e f g h i j z.1 z.2.1 x0 x1 (flip_le x2) (flip_le x3))

lemma k7 (z : Gap a b c d e f g h i j) : c+e+g<=a+i → ¬c+e+g+i<=a → d+f+h+j<=b → False := fun x0 x1 x2 =>
  z.2.2 (coneTest6 a b c d e f g h i j z.1 z.2.1 x2 x0 (flip_le x1))

lemma k8 (z : Gap a b c d e f g h i j) : f+j<=b+d+h → f+h<=b+d+j → d+j<=b+f+h → c+i<=a+e+g → c+e+g<=a+i → f<=b+d → ¬i<=g → ¬f+h<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest7 a b c d e f g h i j z.1 z.2.1 (flip_le x7) x0 x1 x2 x5 (flip_le x6) x3 x4)

lemma k9 (z : Gap a b c d e f g h i j) : e+g<=a+c+i → ¬e+g+i<=a+c → ¬h<=f → d+f+j<=b+h → h+j<=b+d+f → e<=c → j<=b → ¬e+g<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest8 a b c d e f g h i j z.1 z.2.1 x5 (flip_le x7) x0 (flip_le x1) (flip_le x2) x3 x6 x4)

lemma ka (z : Gap a b c d e f g h i j) : d+j<=b+f+h → d+f+h<=b+j → d<=b → ¬g+i<=e → g+i<=a+c+e → c+e<=a+g+i → g<=c+e → ¬j<=h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest9 a b c d e f g h i j z.1 z.2.1 (flip_le x7) x0 x1 x2 x6 (flip_le x3) x4 x5)

lemma kb (z : Gap a b c d e f g h i j) : e<=a+c+g+i → ¬e+i<=a+c+g → d+h+j<=b+f → f+h+j<=b+d → ¬e<=c+g → h+j<=b → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest10 a b c d e f g h i j z.1 z.2.1 (flip_le x4) x0 (flip_le x1) x2 x5 x3)

lemma kc (z : Gap a b c d e f g h i j) : d+h+j<=b+f → c+g<=a+e+i → j<=b → ¬e<=c → f<=d+h → ¬c+g+i<=a+e → e<=c+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest11 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x3) x6 x1 (flip_le x5) x4 x2)

lemma kd (z : Gap a b c d e f g h i j) : h+j<=b+d+f → e<=c → c+i<=a+e+g → ¬h<=f → d+f+j<=b+h → i<=g → e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest12 a b c d e f g h i j z.1 z.2.1 (flip_le x3) x4 x0 x1 x5 x6 x2)

lemma ke (z : Gap a b c d e f g h i j) : j<=b → i<=e+g → e+g<=a+c+i → ¬c+e+g<=a+i → ¬d+h+j<=b+f → f+h+j<=b+d → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest13 a b c d e f g h i j z.1 z.2.1 (flip_le x4) x0 x5 x1 x2 (flip_le x3))

lemma kf (z : Gap a b c d e f g h i j) : d+j<=b+f+h → d+h<=b+f+j → f+j<=b+d+h → d<=b+f → g<=e+i → c+i<=a+e+g → e+i<=a+c+g → c+g<=a+e+i → i<=a+g → e<=c+g → f<=d+h → h<=f+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  z.2.2 (coneTest14 a b c d e f g h i j z.1 z.2.1 x11 x10 x0 x1 x2 x3 x9 x4 x5 x6 x7 x8)

lemma kg (z : Gap a b c d e f g h i j) : ¬g<=e → h<=b+d+f+j → ¬h<=b+j → ¬d+h<=b+f+j → ¬c+g<=a+e+i → g<=e+i → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest15 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x5 x1 (flip_le x2) (flip_le x3) (flip_le x4))

lemma kh (z : Gap a b c d e f g h i j) : ¬d<=b → ¬c+e+g+i<=a → ¬d+j<=b+f+h → e+g+i<=a+c → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest16 a b c d e f g h i j z.1 z.2.1 (flip_le x0) (flip_le x4) (flip_le x2) x3 (flip_le x1))

lemma ki (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → i<=c+e+g → e+g<=c+i → f+h+j<=b+d → f<=b → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest17 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x0) x3 x2 x1)

lemma kj (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬i<=c → e+i<=a+c+g → ¬h<=f → ¬d+f+j<=b+h → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest18 a b c d e f g h i j z.1 z.2.1 (flip_le x3) (flip_le x4) (flip_le x0) (flip_le x1) x2 x5)

lemma kk (z : Gap a b c d e f g h i j) : e<=c+g+i → f+h+j<=b+d → ¬d+f<=b+h+j → g+i<=c+e → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest19 a b c d e f g h i j z.1 z.2.1 (flip_le x2) x1 x0 x3)

lemma kl (z : Gap a b c d e f g h i j) : e+i<=a+c+g → ¬d+h<=b+f+j → ¬i<=c → ¬e+i<=c+g → h<=f+j → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest20 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x1) x4 (flip_le x2) (flip_le x3))

lemma km (z : Gap a b c d e f g h i j) : ¬d+f<=b+h+j → ¬f<=b → ¬f+j<=b+d+h → e+g+i<=a+c → ¬c+e<=a+g+i → g+i<=c → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest21 a b c d e f g h i j z.1 z.2.1 (flip_le x0) (flip_le x1) (flip_le x2) (flip_le x4) x3 x5)

lemma kn (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → ¬c+g<=a+e+i → h+j<=b+d+f → i<=g → ¬h+j<=b+d → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest22 a b c d e f g h i j z.1 z.2.1 x2 x3 (flip_le x4) (flip_le x0) (flip_le x1))

lemma ko (z : Gap a b c d e f g h i j) : ¬d+f<=b+h+j → ¬f<=b → ¬f+h+j<=b+d → ¬c+e+i<=a+g → e+g<=a+c+i → ¬c+e+g<=a+i → g<=c+i → i<=g → j<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  z.2.2 (coneTest23 a b c d e f g h i j z.1 z.2.1 x7 x8 (flip_le x0) (flip_le x1) (flip_le x2) (flip_le x3) x4 (flip_le x5) x6)

lemma kp (z : Gap a b c d e f g h i j) : d+h<=b+f+j → d<=b+f → ¬d+f+j<=b+h → d+j<=b+f+h → ¬c+i<=a+e+g → ¬c+e+g<=a+i → ¬i<=g → ¬d+j<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest24 a b c d e f g h i j z.1 z.2.1 x0 x1 x3 (flip_le x7) (flip_le x2) (flip_le x6) (flip_le x5) (flip_le x4))

lemma kq (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → ¬d+f<=b → e+g+i<=a+c → ¬j<=h → d<=b+f → ¬c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest25 a b c d e f g h i j z.1 z.2.1 (flip_le x1) (flip_le x3) (flip_le x0) x4 x2 (flip_le x5))

lemma kr (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬f<=d → ¬f+h<=b+d → e+g<=a+c+i → f<=b+d+h → g<=a+i → ¬c+e+g<=a+i → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest26 a b c d e f g h i j z.1 z.2.1 x7 x0 (flip_le x1) x4 (flip_le x2) (flip_le x6) x5 x3)

lemma ks (z : Gap a b c d e f g h i j) : c+g+i<=a+e → d+j<=b+f+h → e<=c+i → ¬d+j<=b+h → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest27 a b c d e f g h i j z.1 z.2.1 x0 x1 (flip_le x3) x2)

lemma kt (z : Gap a b c d e f g h i j) : ¬h<=b → h+j<=b+d+f → ¬f+h+j<=b+d → i<=g → c+i<=a+e+g → e+g<=a+c+i → j<=d → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest28 a b c d e f g h i j z.1 z.2.1 x6 (flip_le x0) x1 (flip_le x2) x3 x4 x7 x5)

lemma ku (z : Gap a b c d e f g h i j) : d+h+j<=b+f → e<=c+g+i → g+i<=c+e → ¬f+h+j<=b+d → h<=b → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest29 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x3) x0 x2 x1)

lemma kv (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → d+h+j<=b+f → g<=c+e+i → e+i<=c+g → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest30 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x1 x2 x3)

lemma kw (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → h+j<=b+d → e+i<=c+g → e+g<=c+i → e<=c → j<=d → ¬f+h<=b → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest31 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x5 x1 (flip_le x6) x2 x3 x4)

lemma kx (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → j<=h → ¬i<=g → c+g<=a+e+i → e+g<=c+i → i<=c+e+g → h<=b+d+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest32 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x1 x6 (flip_le x2) x3 x4 x5)

lemma ky (z : Gap a b c d e f g h i j) : ¬h<=b+j → h<=b+d+f+j → ¬f+h<=b+d+j → ¬e<=c → e+g<=a+c+i → ¬e+g<=c+i → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest33 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x0) x1 (flip_le x2) (flip_le x3) (flip_le x5))

lemma kz (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+e<=a+g+i → ¬d+f+h<=b+j → ¬g<=e → g+i<=a+c+e → d<=b → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest34 a b c d e f g h i j z.1 z.2.1 x5 x0 (flip_le x2) (flip_le x3) x6 x1 x4)

lemma kA (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬d<=b → e<=c+g → g+i<=a+c+e → e+i<=a+c+g → c+g<=a+e+i → i<=a+c → ¬e+i<=c → d<=b+f+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  z.2.2 (coneTest35 a b c d e f g h i j z.1 z.2.1 (flip_le x0) (flip_le x1) x8 x2 (flip_le x7) x3 x4 x5 x6)

lemma kB (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬h<=b → i<=c → ¬d+h<=b+f+j → ¬f+j<=d → g<=a+e → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest36 a b c d e f g h i j z.1 z.2.1 (flip_le x3) (flip_le x0) (flip_le x4) (flip_le x1) x5 x2)

lemma kC (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬c+i<=a+e+g → ¬d+f+h<=b → d+f<=b+h → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest37 a b c d e f g h i j z.1 z.2.1 (flip_le x2) x3 x0 (flip_le x1))

lemma kD (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → d+f+h<=b+j → ¬d+f+h+j<=b → d+f<=b → i<=a → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest38 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x1 (flip_le x2) x3 x4)

lemma kE (z : Gap a b c d e f g h i j) : d+f+j<=b+h → ¬h<=f → e+g+i<=a+c → c+i<=a+e+g → ¬d+j<=b → i<=a → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest39 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x4) (flip_le x1) x6 x2 x3 x5)

lemma kF (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬f+h<=b+d → ¬d+h<=b+f → i<=c → f<=d → ¬e+g<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest40 a b c d e f g h i j z.1 z.2.1 x0 x4 (flip_le x1) (flip_le x2) (flip_le x5) x3)

lemma kG (z : Gap a b c d e f g h i j) : e+i<=a+c+g → ¬f<=d → ¬f+h<=b+d → f<=b+d+h → g<=e → i<=a+c → ¬e+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest41 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x1) (flip_le x2) x3 x4 x5 (flip_le x6))

lemma kH (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬c+g<=a+e+i → ¬c+e<=a+g+i → ¬f<=d → ¬f+h<=b+d → ¬c<=a+i → f<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest42 a b c d e f g h i j z.1 z.2.1 x6 x0 (flip_le x3) (flip_le x4) (flip_le x1) (flip_le x5) (flip_le x2))

lemma kI (z : Gap a b c d e f g h i j) : ¬d+h<=b+f → ¬f+h<=b+d → i<=c → g+i<=a+c+e → ¬g<=a → ¬c+g<=a+e+i → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest43 a b c d e f g h i j z.1 z.2.1 (flip_le x6) (flip_le x0) (flip_le x1) (flip_le x4) (flip_le x5) x2 x3)

lemma kJ (z : Gap a b c d e f g h i j) : j<=f+h → f+h<=b+d+j → ¬d+f+h<=b+j → ¬c+e<=a+g+i → c+g<=a+e+i → ¬c<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest44 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x5) (flip_le x3) x0 x1 (flip_le x2))

lemma kK (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬d<=b → ¬j<=f+h → g+i<=a+c+e → ¬d+j<=b+f+h → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest45 a b c d e f g h i j z.1 z.2.1 x3 (flip_le x0) (flip_le x1) (flip_le x2) (flip_le x4))

lemma kL (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → e+i<=a+c+g → e+g<=a+c+i → c+i<=a+e+g → ¬d+f+j<=b+h → e<=a+c → ¬h<=f → ¬e+g<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest46 a b c d e f g h i j z.1 z.2.1 (flip_le x4) (flip_le x6) (flip_le x0) (flip_le x7) x1 x2 x3 x5)

lemma kM (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+h+j<=b+f → ¬c+e+g<=a+i → c<=a → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest47 a b c d e f g h i j z.1 z.2.1 x3 (flip_le x2) x4 x0 (flip_le x1))

lemma kN (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → h<=f → ¬f+j<=b+d+h → ¬e<=c → e+i<=a+c+g → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest48 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x1 (flip_le x2) (flip_le x3) x4 x5)

lemma kO (z : Gap a b c d e f g h i j) : h<=b+d+f+j → ¬h+j<=b+d+f → c+e+g<=a+i → c+e<=a → ¬h<=d+f → c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest49 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x4) (flip_le x1) x5 x2 x3)

lemma kP (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬d+f<=b+h+j → ¬c<=a → ¬c+e<=a+g+i → c+i<=a+e+g → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest50 a b c d e f g h i j z.1 z.2.1 (flip_le x2) x4 (flip_le x3) (flip_le x0) (flip_le x1))

lemma kQ (z : Gap a b c d e f g h i j) : d+f<=b → d+f+h<=b+j → ¬d+f+h+j<=b → c+e+g<=a+i → i<=a+c+e+g → ¬i<=e+g → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest51 a b c d e f g h i j z.1 z.2.1 x0 x1 (flip_le x2) (flip_le x5) x3 x4)

lemma kR (z : Gap a b c d e f g h i j) : c+g+i<=a+e → ¬d+f+h+j<=b → c<=a → g+i<=e → f+h+j<=b+d → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest52 a b c d e f g h i j z.1 z.2.1 x3 x2 x0 x4 (flip_le x1))

lemma kS (z : Gap a b c d e f g h i j) : e+g+i<=a+c → h<=d+f → d+f<=b+h+j → h+j<=b+d+f → ¬g+i<=a → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest53 a b c d e f g h i j z.1 z.2.1 x0 x1 (flip_le x4) x2 x3)

lemma kT (z : Gap a b c d e f g h i j) : e+i<=a+c+g → ¬i<=a → ¬c+i<=a+e+g → h<=b+d+f+j → d+f+j<=b+h → ¬h<=d+f → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest54 a b c d e f g h i j z.1 z.2.1 (flip_le x5) x0 (flip_le x1) (flip_le x2) x3 x4)

lemma kU (z : Gap a b c d e f g h i j) : c+i<=a+e+g → c+e<=a+g+i → j<=f+h → ¬d+f+j<=b+h → f+h<=b+d+j → ¬d+f+h<=b+j → c<=a+g → ¬c+e<=a → ¬c+e+g<=a+i → h<=d+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  z.2.2 (coneTest55 a b c d e f g h i j z.1 z.2.1 x0 x6 x1 (flip_le x7) (flip_le x8) x2 (flip_le x3) x4 (flip_le x5) x9)

lemma kV (z : Gap a b c d e f g h i j) : ¬f<=d → g<=a+c+e+i → ¬c+g<=a+e+i → d+h+j<=b+f → f<=d+h → ¬g<=a+i → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest56 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x4 x1 (flip_le x5) (flip_le x2) x3)

lemma kW (z : Gap a b c d e f g h i j) : i<=a+c+e+g → ¬g+i<=a+c+e → ¬j<=h → ¬d+j<=b+f+h → ¬d<=b+f → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest57 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x1) (flip_le x4) (flip_le x2) (flip_le x3))

lemma kX (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d+h<=b+f+j → ¬c+g+i<=a+e → f<=d → ¬d+j<=b+f+h → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest58 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x2) x1 x3 (flip_le x4))

lemma kY (z : Gap a b c d e f g h i j) : c+i<=a+e+g → f+h<=b+d+j → ¬c+g<=a+e+i → i<=g → f<=d → d<=b+f+h → ¬d+h<=b+f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest59 a b c d e f g h i j z.1 z.2.1 x0 x3 (flip_le x2) x5 x1 x4 (flip_le x6))

lemma kZ (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → c+e+i<=a+g → ¬c+e+g+i<=a → f<=b+d → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest60 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x1 (flip_le x2) x3)

lemma k10 (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → e+g+i<=a+c → ¬j<=d+f+h → False := fun x0 x1 x2 =>
  z.2.2 (coneTest61 a b c d e f g h i j z.1 z.2.1 x1 (flip_le x0) (flip_le x2))

lemma k11 (z : Gap a b c d e f g h i j) : j<=h → ¬c<=a → ¬c+e+g<=a+i → d+f+h<=b+j → ¬i<=e+g → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest62 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x4) (flip_le x1) (flip_le x2) x3)

lemma k12 (z : Gap a b c d e f g h i j) : e+g+i<=a+c → h+j<=b+d+f → ¬c+e+g<=a+i → d+f<=b+h+j → e<=a → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest63 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x2) x0 x3 x1)

lemma k13 (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → d<=b+f+h+j → e+g+i<=a+c → f+h+j<=b+d → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest64 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x2 x1 x3)

lemma k14 (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬f<=b+d+h+j → g+i<=a → False := fun x0 x1 x2 =>
  z.2.2 (coneTest65 a b c d e f g h i j z.1 z.2.1 (flip_le x0) (flip_le x1) x2)

lemma k15 (z : Gap a b c d e f g h i j) : c+e+g<=a+i → j<=b+d+f+h → d+f+h<=b+j → e+g+i<=a+c → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest66 a b c d e f g h i j z.1 z.2.1 x0 x3 x1 x2)

lemma k16 (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬d+f<=b+h+j → ¬e+g+i<=a+c → ¬d<=b → g+i<=a+c+e → ¬g+i<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest67 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x3) (flip_le x1) (flip_le x5) x4 (flip_le x2))

lemma k17 (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → d<=b → d+j<=b+h → c+i<=a+e+g → ¬i<=g → ¬c+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest68 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x3 x1 x2 (flip_le x4) (flip_le x5))

lemma k18 (z : Gap a b c d e f g h i j) : d+h<=b+f+j → d<=b+f → ¬e+g+i<=a+c → ¬d+f<=b → ¬c+e<=a+g+i → ¬j<=h → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest69 a b c d e f g h i j z.1 z.2.1 x1 (flip_le x5) x0 (flip_le x3) (flip_le x4) (flip_le x2))

lemma k19 (z : Gap a b c d e f g h i j) : d+f+h<=b+j → ¬c+e<=a+g+i → j<=d+f+h → ¬c<=a → c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest70 a b c d e f g h i j z.1 z.2.1 x0 x4 (flip_le x3) (flip_le x1) x2)

lemma k1a (z : Gap a b c d e f g h i j) : ¬c+g+i<=a → h+j<=f → f<=b+d+h+j → d+h+j<=b+f → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest71 a b c d e f g h i j z.1 z.2.1 x4 (flip_le x0) x1 x2 x3)

lemma k1b (z : Gap a b c d e f g h i j) : g+i<=a+c+e → d+f<=b+h+j → d+h+j<=b+f → h<=f → ¬g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest72 a b c d e f g h i j z.1 z.2.1 x0 x3 (flip_le x4) x1 x2)

lemma k1c (z : Gap a b c d e f g h i j) : i<=a+c+e+g → ¬e+i<=a+c+g → d+h<=b+f+j → ¬h<=f → d+f+j<=b+h → ¬i<=a+c → False := fun x0 x1 x2 x3 x4 x5 =>
  z.2.2 (coneTest73 a b c d e f g h i j z.1 z.2.1 (flip_le x3) x0 (flip_le x5) (flip_le x1) x2 x4)

lemma k1d (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → d+f+h<=b+j → g+i<=a+c+e → d<=b → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest74 a b c d e f g h i j z.1 z.2.1 x2 (flip_le x0) x3 (flip_le x4) x1)

lemma k1e (z : Gap a b c d e f g h i j) : f<=b+d+h+j → d+h+j<=b+f → c+g+i<=a+e → ¬e+g<=a+c+i → False := fun x0 x1 x2 x3 =>
  z.2.2 (coneTest75 a b c d e f g h i j z.1 z.2.1 (flip_le x3) x2 x0 x1)

lemma k1f (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → d+h<=b+f+j → d+f<=b+h+j → h+j<=b+d+f → d<=b+j → i<=c → ¬e+g<=a → g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest76 a b c d e f g h i j z.1 z.2.1 (flip_le x0) x5 x7 (flip_le x6) x1 x2 x3 x4)

lemma k1g (z : Gap a b c d e f g h i j) : f+h<=b+d+j → e+g<=a+c+i → d+j<=b+f+h → c+g+i<=a+e → ¬e<=c → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest77 a b c d e f g h i j z.1 z.2.1 (flip_le x4) x1 x3 x2 x0)

lemma k1h (z : Gap a b c d e f g h i j) : e+g+i<=a+c → d+h<=b+f+j → h<=b+f → h+j<=b+d+f → d+f<=b+h+j → i<=c → ¬e+g+i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest78 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x6) x5 x1 x2 x3 x4)

lemma k1i (z : Gap a b c d e f g h i j) : c+i<=a+e+g → f+h<=b+d+j → d+f+j<=b+h → j<=h → ¬c+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest79 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x4) x3 x1 x2)

lemma k1j (z : Gap a b c d e f g h i j) : d+f+h<=b+j → e+i<=a+c+g → c+e<=a+g+i → ¬c+e<=a → ¬c+e+g<=a+i → e<=a+g → j<=d+f+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  z.2.2 (coneTest80 a b c d e f g h i j z.1 z.2.1 x0 x1 x5 x2 (flip_le x3) (flip_le x4) x6)

lemma k1k (z : Gap a b c d e f g h i j) : ¬e<=a → ¬e+i<=a+c → j<=d+h → f+h<=b+d+j → d+h<=b+f+j → f+j<=b+d+h → h<=b+j → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  z.2.2 (coneTest81 a b c d e f g h i j z.1 z.2.1 x7 (flip_le x0) (flip_le x1) x2 x3 x4 x5 x6)

lemma k1l (z : Gap a b c d e f g h i j) : i<=a+c+e+g → ¬g+i<=a+c+e → ¬j<=h → d+f+h<=b+j → d+f<=b → False := fun x0 x1 x2 x3 x4 =>
  z.2.2 (coneTest82 a b c d e f g h i j z.1 z.2.1 x0 (flip_le x1) x4 (flip_le x2) x3)

lemma k1m (z : Gap a b c d e f g h i j) : c<=a+e+g+i → ¬c+i<=a+e+g → ¬d+j<=b+f+h → f+h+j<=b+d → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest0 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1n (z : Gap a b c d e f g h i j) : f+j<=b+d+h → h<=f → c+e<=a+g+i → j<=b+d → ¬c+e+i<=a+g → ¬g<=e → ¬f+j<=b+h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest1 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1o (z : Gap a b c d e f g h i j) : ¬h<=b → ¬d+h<=b+f+j → h+j<=b+d+f → j<=d → c+g<=a+e+i → ¬g+i<=a+c+e → ¬g<=e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest2 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1p (z : Gap a b c d e f g h i j) : ¬d+j<=b+f+h → ¬c+i<=a+e+g → c<=a+e+g+i → d<=b+f+h+j → f+h<=d → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest3 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1q (z : Gap a b c d e f g h i j) : c<=a+i → c+e<=a+g+i → ¬c+e+i<=a+g → h<=b → ¬f+h+j<=b+d → g<=e → f+h<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest4 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1r (z : Gap a b c d e f g h i j) : d+f+h<=b+j → c+e<=a+g+i → j<=d+f → ¬c+e<=a+g → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest5 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1s (z : Gap a b c d e f g h i j) : d+f+h<=b+j → j<=b+d+f+h → ¬i<=a+c+e+g → False := fun _x0 _x1 _x2 =>
  z.2.2 (ten_reverse_flip (coneTest6 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega)))

lemma k1t (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → c+e<=a+g+i → ¬c+e+i<=a+g → ¬g+i<=e → d<=b → d+f+h<=b+j → ¬d+f+j<=b+h → g<=c+e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest7 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1u (z : Gap a b c d e f g h i j) : d+f<=b+h+j → h+j<=b+d+f → ¬c+i<=a+e+g → ¬i<=a → ¬e+g+i<=a+c → ¬h<=f → h<=d+f → e<=c → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest8 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1v (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → c+e+g<=a+i → ¬i<=g → f<=b+d → ¬f+h+j<=b+d → f+h<=b+d+j → c<=a → ¬f+h<=d → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest9 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1w (z : Gap a b c d e f g h i j) : f<=b+d+h+j → d+h+j<=b+f → ¬e+i<=a+c+g → ¬g+i<=a+c+e → ¬i<=a+c → ¬f<=d+h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest10 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1x (z : Gap a b c d e f g h i j) : d+h<=b+f+j → f+j<=b+d+h → ¬i<=a → ¬e+i<=a+c+g → h<=f → e<=c+g → f<=d+h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest11 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1y (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → ¬e+g+i<=a+c → ¬h<=f → ¬d<=b → d+f<=b+h+j → ¬d+f+j<=b+h → e<=c → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest12 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1z (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → ¬d+f<=b → d+f<=b+h+j → ¬d+f+h<=b+j → e+i<=a+c+g → ¬i<=a → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest13 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1A (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → c+g<=a+e+i → ¬c+g+i<=a+e → g<=e+i → f<=d+h → ¬d+f+j<=b+h → ¬d+h+j<=b+f → d+h<=b+f+j → d<=b+f → ¬d+j<=b → e<=c+g → c<=a+e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 _x9 _x10 _x11 =>
  z.2.2 (ten_reverse_flip (coneTest14 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1B (z : Gap a b c d e f g h i j) : f<=d → c<=a+e+g+i → ¬c<=a+i → ¬c+g<=a+e+i → ¬d+h<=b+f+j → d<=b+f → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest15 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1C (z : Gap a b c d e f g h i j) : i<=g → c+e<=a → ¬h+j<=b+d+f → j<=b+d+f+h → c+e+i<=a+g → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest16 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1D (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬g+i<=a+c+e → ¬d+f+h<=b → d+f<=b+h → ¬i<=e → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest17 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1E (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → d+f+h<=b+j → ¬c+g<=a+e+i → h<=b → e<=c → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest18 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1F (z : Gap a b c d e f g h i j) : f<=b+d+h → ¬f+h<=b+d → ¬e+g<=a+c+i → ¬g+i<=a+c+e → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest19 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1G (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬c+g<=a+e+i → c<=a+e → h<=b → d+h<=b+f → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest20 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1H (z : Gap a b c d e f g h i j) : ¬e+g<=a+c+i → c+g+i<=a+e → ¬f+h<=b+d+j → ¬h+j<=b+d+f → ¬h<=b+d → i<=e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest21 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1I (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬d<=b → d+f+j<=b+h → ¬d+h<=b+f+j → g+i<=a+c → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest22 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1J (z : Gap a b c d e f g h i j) : ¬d<=b → ¬g<=a → i<=e → g+i<=a+c+e → d+j<=b+f+h → d+f<=b+h+j → ¬d+f+h<=b+j → d<=b+h → ¬e+g<=a+c+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 =>
  z.2.2 (ten_reverse_flip (coneTest23 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1K (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬c+e+i<=a+g → c+i<=a+e+g → d+f+j<=b+h → g<=e+i → ¬d+f+h<=b+j → i<=a+g → d<=b → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest24 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1L (z : Gap a b c d e f g h i j) : i<=e+g → ¬h+j<=b+d+f → c+i<=a+e+g → f+j<=b+d+h → c<=a → g<=e+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest25 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1M (z : Gap a b c d e f g h i j) : g<=e → g+i<=c+e → ¬d+f+h<=b+j → d+f<=b+h+j → c+g<=a+e+i → d<=b+j → ¬d<=b → e<=c+g+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest26 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1N (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬c+e+i<=a+g → f<=b+h → c+i<=a+g → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest27 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1O (z : Gap a b c d e f g h i j) : i<=c → ¬e+g+i<=a+c → g+i<=a+c+e → ¬d<=b → ¬h<=f → d+f<=b+h+j → ¬d+f+j<=b+h → ¬g<=a → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest28 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1P (z : Gap a b c d e f g h i j) : g+i<=a+c+e → f<=b+d+h → ¬i<=c → ¬f+h<=b+d → ¬e+i<=a+c+g → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest29 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1Q (z : Gap a b c d e f g h i j) : d<=b+f+h → ¬c+e<=a+g+i → ¬e+i<=a+c+g → ¬d+h<=b+f → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest30 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1R (z : Gap a b c d e f g h i j) : ¬g<=a → ¬g+i<=a+c → i<=c+e → ¬d+h<=b+f → g+i<=a+c+e → d+f<=b+h → ¬h<=f → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest31 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1S (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬c<=a → d<=b → d+h<=b+f+j → d+f<=b+h → ¬d+f+h<=b → c<=a+g+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest32 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1T (z : Gap a b c d e f g h i j) : c<=a+e+g+i → ¬c+e<=a+g+i → ¬c<=a+i → h<=f → d+f<=b+h+j → ¬d+f<=b+h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest33 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1U (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → ¬c+e+g<=a+i → f+h<=b+d+j → ¬f+h+j<=b+d → ¬i<=g → ¬h<=b → f<=d → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest34 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1V (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → f<=d+h → h<=b+f → ¬f+h+j<=b+d → ¬d+h+j<=b+f → d+h<=b+f+j → ¬h+j<=b → i<=g → g<=a+e+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 =>
  z.2.2 (ten_reverse_flip (coneTest35 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1W (z : Gap a b c d e f g h i j) : i<=c+e+g → e+g<=c+i → ¬h+j<=b+d+f → d+f+j<=b+h → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest37 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k1X (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+e+g<=a+i → i<=a+c+e+g → ¬i<=e+g → ¬j<=b → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest38 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1Y (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → e<=c → ¬h+j<=b+d+f → ¬d+f+j<=b+h → i<=a+g → ¬h<=f → ¬j<=b → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest39 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k1Z (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → ¬g<=e → e+i<=c+g → j<=d+f → ¬h<=b → g+i<=c+e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest40 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k20 (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬f<=d → ¬h+j<=b → g<=e → g+i<=c+e → e<=c+g+i → d+j<=b+f → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest41 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k21 (z : Gap a b c d e f g h i j) : c+g<=a+e+i → g<=e → ¬d+h<=b+f+j → ¬f+h<=b+d+j → e<=c+g+i → g+i<=c+e → ¬h<=b+j → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest42 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k22 (z : Gap a b c d e f g h i j) : g<=e → e+i<=c+g → ¬d+h<=b+f+j → ¬h<=b → ¬f+h+j<=b+d → j<=d → g+i<=c+e → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest43 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k23 (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬f+h<=b+d+j → ¬c+e+g<=a+i → ¬c+e<=a → c+e<=a+g+i → j<=h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest44 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k24 (z : Gap a b c d e f g h i j) : h+j<=b+d+f → i<=g → c+e+i<=a+g → c+e<=a → ¬f+h+j<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest45 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k25 (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → d+f<=b+h+j → ¬d+f+j<=b+h → e+g+i<=a+c → e<=c → ¬h+j<=f → h<=d+f → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest46 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k26 (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬f+j<=b+d+h → ¬e+g+i<=a+c → ¬j<=h → e+i<=a+c+g → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest47 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k27 (z : Gap a b c d e f g h i j) : c<=a+e+g+i → e+g<=c → e+g+i<=a+c → d+f+h<=b+j → ¬j<=f+h → ¬d+j<=b+f+h → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest49 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k28 (z : Gap a b c d e f g h i j) : j<=h → ¬f+h<=b+d+j → e+i<=a+c+g → ¬e+g<=a+c+i → ¬d+f+j<=b+h → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest50 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k29 (z : Gap a b c d e f g h i j) : ¬j<=h → ¬f+j<=b+d+h → i<=a+c+e+g → ¬g+i<=a+c+e → ¬f<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest52 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2a (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → e+g<=a+c+i → ¬e+g<=c → ¬e+g+i<=a+c → j<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest53 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2b (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → j<=b → d+f+j<=b+h → c<=a+e+g+i → e+g<=c → ¬c+i<=a+e+g → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest54 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2c (z : Gap a b c d e f g h i j) : g<=e → e<=c+g → d<=b+f+h+j → ¬d+h<=b+f+j → ¬e+i<=a+c+g → ¬d<=b+j → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest56 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2d (z : Gap a b c d e f g h i j) : ¬d+f+h+j<=b → f+h+j<=b+d → c<=a → c+e+i<=a+g → ¬g<=e+i → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest57 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2e (z : Gap a b c d e f g h i j) : f+j<=b+d+h → c+g<=a+e+i → c+e+i<=a+g → ¬d+f+j<=b+h → ¬g<=e → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest58 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2f (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → ¬d<=b → ¬d+h<=b+f+j → c+e<=a+g+i → ¬g<=e → e+i<=c+g → g<=c+e+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest59 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2g (z : Gap a b c d e f g h i j) : c+g+i<=a+e → j<=b+d+f+h → ¬d+j<=b+f+h → ¬g+i<=e → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest60 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k2h (z : Gap a b c d e f g h i j) : j<=b+d+f+h → ¬h+j<=b+d+f → c+e+g<=a → False := fun _x0 _x1 _x2 =>
  z.2.2 (ten_reverse_flip (coneTest61 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega)))

lemma k2i (z : Gap a b c d e f g h i j) : ¬c<=a → j<=h → ¬d+f+h<=b+j → c+e+g<=a+i → d+f<=b → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest62 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2j (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬h+j<=b+d+f → ¬e+g+i<=a+c → ¬j<=f → e+g<=a+c+i → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest63 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2k (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬h+j<=b+d+f → g<=a+c+e+i → ¬g+i<=a+c+e → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest64 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k2l (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬e<=a+c+g+i → ¬j<=b+d → False := fun _x0 _x1 _x2 =>
  z.2.2 (ten_reverse_flip (coneTest65 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega)))

lemma k2m (z : Gap a b c d e f g h i j) : d+f+h<=b+j → ¬c+e+g+i<=a → ¬h+j<=b+d+f → c+e+g<=a+i → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest66 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k2n (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h+j<=b+d → h+j<=b+d+f → i<=g → j<=b+d → ¬e+g<=a+c+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest67 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2o (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → h+j<=b+d+f → c+g<=a+e+i → g<=e+i → c<=a → i<=e+g → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest69 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2p (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬f+h<=b+d+j → j<=h → ¬c+e+g<=a → c+e+g<=a+i → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest70 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2q (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → j<=b+d+h → ¬e+i<=a+c+g → ¬e<=a+c → e<=a+c+g+i → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest71 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2r (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → e+g<=a+c+i → h+j<=b+d → ¬e+i<=a+c+g → ¬e<=c → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest72 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2s (z : Gap a b c d e f g h i j) : ¬d+f+h+j<=b → d+h+j<=b+f → c+g<=a+e+i → ¬c+i<=a+e+g → e<=c → h+j<=b → False := fun _x0 _x1 _x2 _x3 _x4 _x5 =>
  z.2.2 (ten_reverse_flip (coneTest73 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2t (z : Gap a b c d e f g h i j) : h+j<=b+d+f → c+e+g<=a+i → ¬i<=g → c+e<=a → ¬f+h+j<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest74 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2u (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → e<=a+c+g+i → ¬d+f<=b+h+j → ¬e+i<=a+c+g → False := fun _x0 _x1 _x2 _x3 =>
  z.2.2 (ten_reverse_flip (coneTest75 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega)))

lemma k2v (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬h<=b → j<=d+f → c+g<=a+e+i → e+g<=a+c+i → ¬e+g+i<=a+c → g<=a+i → ¬h+j<=b+d → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest76 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2w (z : Gap a b c d e f g h i j) : d+f<=b+h+j → ¬c+e+i<=a+g → c+e<=a+g+i → ¬f+j<=b+d+h → h<=f → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest77 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2x (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → c+g<=a+e+i → ¬e+g+i<=a+c → e+g<=a+c+i → h<=b+d+f → ¬h<=b → ¬e+i<=c → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest78 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2y (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → c+e<=a+g+i → ¬c+i<=a+e+g → ¬c<=a → f+j<=b+h → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest79 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2z (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → f+h<=b+d+j → ¬d+f+h<=b+j → f<=d+j → j<=f+h → ¬c+e+g<=a → c+e+g<=a+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 =>
  z.2.2 (ten_reverse_flip (coneTest80 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2A (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → j<=f → h+j<=b+f → ¬c+g<=a → c+e<=a+g+i → c+g<=a+e+i → ¬c+g+i<=a+e → c<=a+i → False := fun _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 =>
  z.2.2 (ten_reverse_flip (coneTest81 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2B (z : Gap a b c d e f g h i j) : ¬d+f+h+j<=b → c<=a → c+e+g<=a+i → f+h+j<=b+d → ¬i<=e+g → False := fun _x0 _x1 _x2 _x3 _x4 =>
  z.2.2 (ten_reverse_flip (coneTest82 j i h g f e d c b a (rev_even z.2.1) (rev_even z.1) (by omega) (by omega) (by omega) (by omega) (by omega)))

lemma k2C : g<=e → i<=g → ¬i<=e → False := by omega

lemma k2D : ¬i<=g → ¬g<=e+i → False := by omega

lemma k2E : i<=g → e+g<=c+i → ¬e<=c → False := by omega

lemma k2F : i<=g → e<=c → ¬e+i<=c+g → False := by omega

lemma k2G : i<=g → g<=c → ¬i<=c → False := by omega

lemma k2H : ¬i<=g → ¬g<=c+i → False := by omega

lemma k2I : ¬i<=g → ¬g<=c+e+i → False := by omega

lemma k2J : c+e+g<=a → ¬c+e+i<=a → i<=g → False := by omega

lemma k2K : ¬c+e<=a → c+e+g<=a+i → i<=g → False := by omega

lemma k2L : c+e<=a → i<=g → ¬c+e+i<=a+g → False := by omega

lemma k2M : ¬c<=a → i<=g → c+g<=a+i → False := by omega

lemma k2N : ¬c+i<=a+g → i<=g → c<=a → False := by omega

lemma k2O : c+g<=a+e+i → i<=g → ¬c<=a+e → False := by omega

lemma k2P : i<=g → ¬c+i<=a+e+g → c<=a+e → False := by omega

lemma k2Q : i<=g → ¬e+i<=a → e+g<=a → False := by omega

lemma k2R : ¬i<=g → ¬g<=a+i → False := by omega

lemma k2S : i<=g → e+g<=a+c+i → ¬e<=a+c → False := by omega

lemma k2T : i<=g → ¬e+i<=a+c+g → e<=a+c → False := by omega

lemma k2U : ¬i<=g → i<=e → ¬g<=e → False := by omega

lemma k2V : i<=g → ¬i<=e+g → False := by omega

lemma k2W : ¬i<=g → ¬e+g<=c+i → e<=c → False := by omega

lemma k2X : i<=g → ¬i<=c+e+g → False := by omega

lemma k2Y : c+e<=a → ¬i<=g → ¬c+e+g<=a+i → False := by omega

lemma k2Z : ¬c+e<=a → ¬i<=g → c+e+i<=a+g → False := by omega

lemma k30 : ¬i<=g → ¬c<=a → c+i<=a+g → False := by omega

lemma k31 : ¬i<=g → c<=a+g → ¬c<=a+i → False := by omega

lemma k32 : c<=a+e → ¬i<=g → ¬c+g<=a+e+i → False := by omega

lemma k33 : ¬i<=g → c+i<=a+e+g → ¬c<=a+e → False := by omega

lemma k34 : ¬i<=g → ¬e+g<=a+i → e<=a → False := by omega

lemma k35 : ¬i<=g → ¬e<=a → e+i<=a+g → False := by omega

lemma k36 : i<=g → ¬i<=a+g → False := by omega

lemma k37 : ¬i<=g → ¬e+g<=a+c+i → e<=a+c → False := by omega

lemma k38 : ¬i<=g → ¬e<=a+c → e+i<=a+c+g → False := by omega

lemma k39 : i<=g → ¬i<=a+c+e+g → False := by omega

lemma k3a : c+e<=a+g+i → ¬c<=a → g+i<=e → False := by omega

lemma k3b : c<=a → g+i<=e → ¬c+g+i<=a+e → False := by omega

lemma k3c : e<=a+c → ¬g+i<=a+c → g+i<=e → False := by omega

lemma k3d : ¬g<=e → g+i<=e → False := by omega

lemma k3e : ¬g<=e+i → g+i<=e → False := by omega

lemma k3f : ¬i<=e+g → g+i<=e → False := by omega

lemma k3g : ¬c+e<=a+g+i → c<=a → ¬g+i<=e → False := by omega

lemma k3h : ¬c<=a → ¬g+i<=e → c+g+i<=a+e → False := by omega

lemma k3i : ¬g+i<=e → ¬e<=a → g+i<=a → False := by omega

lemma k3j : ¬g+i<=a+c+e → g+i<=e → False := by omega

lemma k3k : g<=e → e<=c → ¬g<=c → False := by omega

lemma k3l : g<=e → e+i<=c+g → ¬i<=c → False := by omega

lemma k3m : ¬g<=e → ¬e<=c+g → False := by omega

lemma k3n : ¬g<=e → ¬e<=c+g+i → False := by omega

lemma k3o : g<=e → i<=c → ¬g+i<=c+e → False := by omega

lemma k3p : g<=e → c+e<=a → ¬c+g<=a → False := by omega

lemma k3q : g<=e → c+e+i<=a+g → ¬c+i<=a → False := by omega

lemma k3r : ¬c<=a → g<=e → c+e<=a+g → False := by omega

lemma k3s : g<=e → c+e<=a+g+i → ¬c<=a+i → False := by omega

lemma k3t : c+i<=a → ¬c+g+i<=a+e → g<=e → False := by omega

lemma k3u : g<=e → ¬c+g<=a+e → c<=a → False := by omega

lemma k3v : g<=e → c<=a+i → ¬c+g<=a+e+i → False := by omega

lemma k3w : g<=e → ¬g<=a → e<=a → False := by omega

lemma k3x : g<=e → e+i<=a+g → ¬i<=a → False := by omega

lemma k3y : ¬g<=e → ¬e<=a+g → False := by omega

lemma k3z : g<=e → i<=a → ¬g+i<=a+e → False := by omega

lemma k3A : g<=e → e+i<=a+c+g → ¬i<=a+c → False := by omega

lemma k3B : g<=e → i<=a+c → ¬g+i<=a+c+e → False := by omega

lemma k3C : g<=e → ¬g<=e+i → False := by omega

lemma k3D : ¬g<=e → i<=c → ¬e+i<=c+g → False := by omega

lemma k3E : ¬g<=e → ¬i<=c → g+i<=c+e → False := by omega

lemma k3F : ¬g<=c+e → g<=e → False := by omega

lemma k3G : ¬g<=e → ¬c+e+i<=a+g → c+i<=a → False := by omega

lemma k3H : ¬g<=e → ¬c+e<=a+g+i → c<=a+i → False := by omega

lemma k3I : ¬c+i<=a → ¬g<=e → c+g+i<=a+e → False := by omega

lemma k3J : ¬c<=a+i → ¬g<=e → c+g<=a+e+i → False := by omega

lemma k3K : ¬c+i<=a+g → c+i<=a+e → ¬g<=e → False := by omega

lemma k3L : ¬g<=e → ¬e<=a → g<=a → False := by omega

lemma k3M : ¬i<=a+g → i<=a+e → ¬g<=e → False := by omega

lemma k3N : g<=e → ¬g<=a+e → False := by omega

lemma k3O : ¬e+i<=a+c → g+i<=a+c → ¬g<=e → False := by omega

lemma k3P : i<=a+c → ¬g<=e → ¬e+i<=a+c+g → False := by omega

lemma k3Q : ¬g<=e → g+i<=a+c+e → ¬i<=a+c → False := by omega

lemma k3R : g<=e → ¬g<=a+c+e+i → False := by omega

lemma k3S : ¬g<=e+i → ¬e+i<=c+g → False := by omega

lemma k3T : ¬e<=c+g+i → ¬g<=e+i → False := by omega

lemma k3U : c+e<=a → ¬c+g<=a+i → g<=e+i → False := by omega

lemma k3V : ¬c<=a → g<=e+i → c+e+i<=a+g → False := by omega

lemma k3W : c<=a → g<=e+i → ¬c+g<=a+e+i → False := by omega

lemma k3X : ¬g<=e+i → ¬i<=a+g → False := by omega

lemma k3Y : ¬e+i<=a+c+g → ¬g<=e+i → False := by omega

lemma k3Z : ¬e<=a+c+g → ¬g<=e+i → False := by omega

lemma k40 : ¬e<=c → g<=c+i → ¬g<=e+i → False := by omega

lemma k41 : g<=c+e → ¬g<=e+i → ¬i<=c → False := by omega

lemma k42 : g<=e+i → ¬g<=c+e+i → False := by omega

lemma k43 : c+g<=a+i → ¬g<=e+i → ¬c+e<=a → False := by omega

lemma k44 : c<=a → ¬g<=e+i → ¬c+e+i<=a+g → False := by omega

lemma k45 : c<=a+i → ¬g<=e+i → ¬c+e<=a+g → False := by omega

lemma k46 : c+g<=a+e+i → ¬c<=a → ¬g<=e+i → False := by omega

lemma k47 : ¬e<=a → g<=a+i → ¬g<=e+i → False := by omega

lemma k48 : i<=e → e<=c → ¬i<=c → False := by omega

lemma k49 : ¬e<=c+g+i → ¬i<=e → False := by omega

lemma k4a : i<=e → g<=c → ¬g+i<=c+e → False := by omega

lemma k4b : g<=c+i → ¬g<=c+e → i<=e → False := by omega

lemma k4c : c+e+g<=a+i → ¬c+g<=a → i<=e → False := by omega

lemma k4d : i<=e → c+e<=a+g → ¬c+i<=a+g → False := by omega

lemma k4e : c+e<=a+g+i → ¬c<=a+g → i<=e → False := by omega

lemma k4f : i<=e → ¬i<=a → e<=a → False := by omega

lemma k4g : ¬i<=e → ¬e<=a+i → False := by omega

lemma k4h : i<=e → ¬g<=a+c → e+g<=a+c+i → False := by omega

lemma k4i : i<=e → ¬g+i<=a+c+e → g<=a+c → False := by omega

lemma k4j : ¬c+e+g<=a+i → ¬i<=e → c+g<=a → False := by omega

lemma k4k : ¬i<=e → ¬c+g<=a → c+g+i<=a+e → False := by omega

lemma k4l : ¬c<=a → c+i<=a+e → ¬i<=e → False := by omega

lemma k4m : ¬i<=e → ¬c<=a+g → c+i<=a+e+g → False := by omega

lemma k4n : i<=e → ¬i<=a+e → False := by omega

lemma k4o : i<=e+g → e+g<=c → ¬i<=c → False := by omega

lemma k4p : ¬e+g<=c+i → ¬i<=e+g → False := by omega

lemma k4q : ¬i<=e+g → ¬e<=c+i → False := by omega

lemma k4r : ¬i<=e+g → ¬e<=c+g+i → False := by omega

lemma k4s : ¬i<=e+g → ¬g<=c+e+i → False := by omega

lemma k4t : c+e+g<=a → i<=e+g → ¬c+i<=a → False := by omega

lemma k4u : i<=e+g → ¬c<=a → c+e+g<=a+i → False := by omega

lemma k4v : c+e<=a → ¬c+i<=a+g → i<=e+g → False := by omega

lemma k4w : i<=e+g → c+g<=a → ¬c+i<=a+e → False := by omega

lemma k4x : ¬c+i<=a+e+g → c<=a → i<=e+g → False := by omega

lemma k4y : i<=e+g → e<=a → ¬i<=a+g → False := by omega

lemma k4z : ¬i<=e+g → ¬g<=a+i → False := by omega

lemma k4A : ¬i<=e+g → ¬e+g<=a+c+i → False := by omega

lemma k4B : ¬e<=a+c+g+i → ¬i<=e+g → False := by omega

lemma k4C : i<=e+g → ¬i<=c+e+g → False := by omega

lemma k4D : c<=a → ¬c+e+g<=a+i → ¬i<=e+g → False := by omega

lemma k4E : ¬i<=e+g → ¬c+e<=a → c+i<=a+g → False := by omega

lemma k4F : ¬c<=a → c+i<=a+e+g → ¬i<=e+g → False := by omega

lemma k4G : e+g+i<=c → c<=a+i → ¬e+g<=a → False := by omega

lemma k4H : e+g+i<=c → ¬e+g<=c+i → False := by omega

lemma k4I : ¬e+i<=c+g → e+g+i<=c → False := by omega

lemma k4J : ¬e+g+i<=c → e+g<=a → ¬c<=a+i → False := by omega

lemma k4K : ¬e+g+i<=c → ¬c<=a+e → g+i<=a → False := by omega

lemma k4L : ¬e+g+i<=a+c → e+g+i<=c → False := by omega

lemma k4M : e+g<=c → ¬e+g<=a → c<=a → False := by omega

lemma k4N : c+i<=a+e → ¬g+i<=a → e+g<=c → False := by omega

lemma k4O : c+i<=a+e+g → e+g<=c → ¬i<=a → False := by omega

lemma k4P : ¬e+g+i<=a+c → i<=a → e+g<=c → False := by omega

lemma k4Q : ¬e+g<=c+i → e+g<=c → False := by omega

lemma k4R : ¬e<=c → e+g<=c → False := by omega

lemma k4S : e+g<=c → ¬e<=c+g → False := by omega

lemma k4T : ¬e<=c+g+i → e+g<=c → False := by omega

lemma k4U : e+g<=c → ¬g<=c+e → False := by omega

lemma k4V : ¬c<=a → ¬e+g<=c → e+g<=a → False := by omega

lemma k4W : ¬e+g<=c → ¬c+i<=a+e+g → i<=a → False := by omega

lemma k4X : ¬e+g<=c → e+g+i<=a+c → ¬i<=a → False := by omega

lemma k4Y : e+g<=c+i → c<=a+e → ¬g<=a+i → False := by omega

lemma k4Z : ¬c+i<=a+e+g → ¬e+g<=c+i → False := by omega

lemma k50 : ¬e+g<=c+i → ¬c<=a+e+g+i → False := by omega

lemma k51 : e+g<=c+i → i<=a+g → ¬e<=a+c → False := by omega

lemma k52 : e+g<=c+i → ¬e<=c+i → False := by omega

lemma k53 : e+g<=c+i → ¬e<=c+g+i → False := by omega

lemma k54 : e+g<=c+i → ¬g<=c+e+i → False := by omega

lemma k55 : e+g<=a+i → ¬e+g<=c+i → ¬c<=a → False := by omega

lemma k56 : ¬e+g<=c+i → g<=a → ¬c+i<=a+e → False := by omega

lemma k57 : ¬e+g<=c+i → e+g<=a+c → ¬i<=a → False := by omega

lemma k58 : e+g<=c+i → ¬e+g<=a+c+i → False := by omega

lemma k59 : e+g<=c+i → ¬g<=a+c+e+i → False := by omega

lemma k5a : e+i<=c → c+g<=a+e+i → ¬g<=a → False := by omega

lemma k5b : g<=a → ¬e+g+i<=a+c → e+i<=c → False := by omega

lemma k5c : ¬e<=c → e+i<=c → False := by omega

lemma k5d : e+i<=c → ¬e+i<=c+g → False := by omega

lemma k5e : ¬e<=c+g → e+i<=c → False := by omega

lemma k5f : ¬i<=c → e+i<=c → False := by omega

lemma k5g : ¬e+i<=c → g<=a → ¬c+g<=a+e+i → False := by omega

lemma k5h : ¬e+i<=a+c+g → e+i<=c → False := by omega

lemma k5i : e<=c → c+g+i<=a+e → ¬g+i<=a → False := by omega

lemma k5j : c+g<=a+e+i → e<=c → ¬g<=a+i → False := by omega

lemma k5k : e<=c → c+i<=a+e → ¬i<=a → False := by omega

lemma k5l : ¬e<=c → ¬c<=a+e → False := by omega

lemma k5m : c+i<=a+e+g → e<=c → ¬i<=a+g → False := by omega

lemma k5n : ¬c<=a+e+g+i → ¬e<=c → False := by omega

lemma k5o : e<=c → ¬e+g+i<=a+c → g+i<=a → False := by omega

lemma k5p : e<=c → g<=a+i → ¬e+g<=a+c+i → False := by omega

lemma k5q : e<=c → i<=a → ¬e+i<=a+c → False := by omega

lemma k5r : e<=c → i<=a+g → ¬e+i<=a+c+g → False := by omega

lemma k5s : e<=c → ¬g+i<=a+c → g+i<=a+e → False := by omega

lemma k5t : e<=c → ¬e<=c+i → False := by omega

lemma k5u : e<=c → ¬e<=c+g → False := by omega

lemma k5v : e<=c → ¬e<=c+g+i → False := by omega

lemma k5w : ¬c+g<=a → ¬e<=c → e+g<=a → False := by omega

lemma k5x : ¬c<=a → e<=a → ¬e<=c → False := by omega

lemma k5y : ¬e<=c → e<=a+i → ¬c<=a+i → False := by omega

lemma k5z : ¬e<=c → e+i<=a+g → ¬c+i<=a+g → False := by omega

lemma k5A : ¬e<=c → ¬c+g+i<=a+e → g+i<=a → False := by omega

lemma k5B : ¬e<=c → ¬c+g<=a+e+i → g<=a+i → False := by omega

lemma k5C : ¬e<=c → ¬c+i<=a+e → i<=a → False := by omega

lemma k5D : ¬c+i<=a+e+g → i<=a+g → ¬e<=c → False := by omega

lemma k5E : ¬e<=c → e+g+i<=a+c → ¬g+i<=a → False := by omega

lemma k5F : e+g<=a+c+i → ¬e<=c → ¬g<=a+i → False := by omega

lemma k5G : ¬e<=c → ¬i<=a → e+i<=a+c → False := by omega

lemma k5H : ¬e<=c → ¬i<=a+g → e+i<=a+c+g → False := by omega

lemma k5I : e<=c → ¬e<=a+c → False := by omega

lemma k5J : g<=a → ¬e+g<=a+c+i → e<=c+i → False := by omega

lemma k5K : ¬e<=c+g+i → e<=c+i → False := by omega

lemma k5L : ¬e<=c+i → ¬c+g+i<=a → e+g<=a → False := by omega

lemma k5M : ¬e<=c+i → ¬c+i<=a → e<=a → False := by omega

lemma k5N : ¬c+i<=a+g → ¬e<=c+i → e<=a+g → False := by omega

lemma k5O : ¬e<=c+i → ¬c+g+i<=a+e → g<=a → False := by omega

lemma k5P : ¬e<=c+i → ¬g<=a → e+g<=a+c+i → False := by omega

lemma k5Q : ¬c+g<=a+e+i → ¬e+i<=c+g → False := by omega

lemma k5R : ¬c<=a+e+g+i → ¬e+i<=c+g → False := by omega

lemma k5S : ¬e<=c+g+i → e+i<=c+g → False := by omega

lemma k5T : ¬i<=c+e+g → e+i<=c+g → False := by omega

lemma k5U : ¬e+i<=c+g → ¬c+g<=a → e+i<=a → False := by omega

lemma k5V : ¬e+i<=c+g → ¬c<=a → e+i<=a+g → False := by omega

lemma k5W : ¬c<=a+e → i<=a+g → ¬e+i<=c+g → False := by omega

lemma k5X : ¬g<=c+e → ¬e<=c+g → False := by omega

lemma k5Y : e<=c+g → ¬i<=a → c+g+i<=a+e → False := by omega

lemma k5Z : c+i<=a+e → ¬i<=a+g → e<=c+g → False := by omega

lemma k60 : e<=c+g → i<=a → ¬e+i<=a+c+g → False := by omega

lemma k61 : ¬c<=a → e<=a+g → ¬e<=c+g → False := by omega

lemma k62 : ¬c+g+i<=a+e → i<=a → ¬e<=c+g → False := by omega

lemma k63 : i<=a+g → ¬c+i<=a+e → ¬e<=c+g → False := by omega

lemma k64 : ¬i<=a → e+i<=a+c+g → ¬e<=c+g → False := by omega

lemma k65 : ¬c+g+i<=a+e → ¬e<=c+g+i → False := by omega

lemma k66 : ¬c+g<=a+e+i → ¬e<=c+g+i → False := by omega

lemma k67 : ¬c+i<=a+e+g → ¬e<=c+g+i → False := by omega

lemma k68 : ¬e<=c+g+i → ¬c+g<=a → e<=a+i → False := by omega

lemma k69 : ¬c+i<=a → ¬e<=c+g+i → e<=a+g → False := by omega

lemma k6a : ¬e<=c+g+i → ¬c<=a → e<=a+g+i → False := by omega

lemma k6b : ¬g+i<=a → e<=a+c → ¬e<=c+g+i → False := by omega

lemma k6c : c+e<=a+g+i → ¬e<=a → g+i<=c → False := by omega

lemma k6d : ¬g+i<=c → ¬c+e<=a+g+i → e<=a → False := by omega

lemma k6e : e+g+i<=a+c → ¬e<=a → ¬g+i<=c → False := by omega

lemma k6f : g<=c → c+e<=a+g+i → ¬e<=a+i → False := by omega

lemma k6g : g<=c → e<=a+i → ¬e+g<=a+c+i → False := by omega

lemma k6h : g<=c → ¬g+i<=a+c → i<=a → False := by omega

lemma k6i : g<=c → ¬g<=c+i → False := by omega

lemma k6j : ¬g<=c+e+i → g<=c → False := by omega

lemma k6k : ¬g<=c → ¬c+e<=a → e+g<=a → False := by omega

lemma k6l : ¬g<=c → ¬c+e<=a+g+i → e<=a+i → False := by omega

lemma k6m : ¬c<=a → g<=a → ¬g<=c → False := by omega

lemma k6n : ¬g<=c → e+g+i<=a+c → ¬e+i<=a → False := by omega

lemma k6o : ¬g<=c → ¬e<=a+i → e+g<=a+c+i → False := by omega

lemma k6p : ¬i<=a+g → i<=a+c → ¬g<=c → False := by omega

lemma k6q : ¬c+i<=a+g → ¬g<=c+i → False := by omega

lemma k6r : ¬c+i<=a+e+g → ¬g<=c+i → False := by omega

lemma k6s : g<=c+i → e<=a → ¬e+g<=a+c+i → False := by omega

lemma k6t : g<=c+i → e+i<=a+g → ¬e<=a+c → False := by omega

lemma k6u : g<=c+i → ¬g<=c+e+i → False := by omega

lemma k6v : ¬c+e+i<=a → e+g<=a → ¬g<=c+i → False := by omega

lemma k6w : ¬c<=a → g<=a+i → ¬g<=c+i → False := by omega

lemma k6x : c+e+g<=a → ¬e+g+i<=a → i<=c → False := by omega

lemma k6y : i<=c → ¬e+g<=a → c+e+g<=a+i → False := by omega

lemma k6z : i<=c → c+e<=a+g+i → ¬e<=a+g → False := by omega

lemma k6A : i<=c → c+g<=a → ¬g+i<=a → False := by omega

lemma k6B : i<=c → ¬i<=a → c<=a → False := by omega

lemma k6C : ¬i<=c → ¬c<=a+i → False := by omega

lemma k6D : c<=a+g → ¬i<=a+g → i<=c → False := by omega

lemma k6E : ¬c<=a+g+i → ¬i<=c → False := by omega

lemma k6F : i<=c → c+g<=a+e+i → ¬g<=a+e → False := by omega

lemma k6G : i<=c → ¬e+g+i<=a+c → e+g<=a → False := by omega

lemma k6H : i<=c → e<=a+g → ¬e+i<=a+c+g → False := by omega

lemma k6I : i<=c → ¬g+i<=a+c → g<=a → False := by omega

lemma k6J : i<=c → g<=a+e → ¬g+i<=a+c+e → False := by omega

lemma k6K : i<=c → ¬i<=c+e → False := by omega

lemma k6L : ¬i<=c+e+g → i<=c → False := by omega

lemma k6M : ¬i<=c → ¬c+e+g<=a+i → e+g<=a → False := by omega

lemma k6N : ¬c+e<=a → e+i<=a → ¬i<=c → False := by omega

lemma k6O : ¬c+e<=a+g+i → ¬i<=c → e<=a+g → False := by omega

lemma k6P : ¬i<=c → ¬c+g<=a → g+i<=a → False := by omega

lemma k6Q : ¬i<=c → g<=a → ¬c+g<=a+i → False := by omega

lemma k6R : ¬i<=c → ¬c<=a → i<=a → False := by omega

lemma k6S : ¬i<=c → ¬c+g<=a+e+i → g<=a+e → False := by omega

lemma k6T : ¬e+g<=a → e+g+i<=a+c → ¬i<=c → False := by omega

lemma k6U : ¬i<=c → ¬e<=a → e+i<=a+c → False := by omega

lemma k6V : ¬i<=c → ¬e<=a+i → e<=a+c → False := by omega

lemma k6W : ¬e<=a+g → e+i<=a+c+g → ¬i<=c → False := by omega

lemma k6X : ¬i<=c → ¬g<=a → g+i<=a+c → False := by omega

lemma k6Y : ¬i<=c → ¬g<=a+e → g+i<=a+c+e → False := by omega

lemma k6Z : i<=c → ¬i<=a+c → False := by omega

lemma k70 : g+i<=c+e → ¬i<=a → c+e<=a+g → False := by omega

lemma k71 : ¬c+e<=a+g+i → ¬g+i<=c+e → False := by omega

lemma k72 : ¬g+i<=c+e → ¬c<=a+e+g+i → False := by omega

lemma k73 : ¬g+i<=c+e → ¬e<=a+c+g+i → False := by omega

lemma k74 : g+i<=c+e → ¬i<=c+e+g → False := by omega

lemma k75 : ¬g+i<=c+e → ¬c+e<=a → g+i<=a → False := by omega

lemma k76 : ¬g+i<=c+e → ¬e<=a → g+i<=a+c → False := by omega

lemma k77 : g<=c+e → c+e<=a → ¬g<=a → False := by omega

lemma k78 : g<=c+e → c+e+i<=a+g → ¬i<=a → False := by omega

lemma k79 : ¬g<=c+e → ¬c+e<=a+g → False := by omega

lemma k7a : ¬g<=c+e → ¬e<=a+g → False := by omega

lemma k7b : i<=a → ¬g+i<=a+c+e → g<=c+e → False := by omega

lemma k7c : ¬g<=c+e+i → g<=c+e → False := by omega

lemma k7d : ¬g<=c+e → ¬c+e<=a → g<=a → False := by omega

lemma k7e : ¬g<=c+e → ¬c+e+i<=a+g → i<=a → False := by omega

lemma k7f : ¬e+i<=a → g+i<=a+c → ¬g<=c+e → False := by omega

lemma k7g : ¬e+i<=a+g → i<=a+c → ¬g<=c+e → False := by omega

lemma k7h : ¬g<=c+e → ¬i<=a → g+i<=a+c+e → False := by omega

lemma k7i : ¬g<=c+e+i → ¬c+e+i<=a+g → False := by omega

lemma k7j : ¬g<=c+e+i → ¬c+e<=a+g+i → False := by omega

lemma k7k : ¬c+i<=a+g → ¬g<=c+e+i → False := by omega

lemma k7l : ¬g<=c+e+i → ¬c<=a+g → False := by omega

lemma k7m : ¬g<=c+e+i → ¬c+i<=a+e+g → False := by omega

lemma k7n : ¬c+e<=a → g<=a+i → ¬g<=c+e+i → False := by omega

lemma k7o : ¬c<=a → g<=a+e+i → ¬g<=c+e+i → False := by omega

lemma k7p : ¬g<=a → g+i<=a+c+e → ¬i<=c+e → False := by omega

lemma k7q : ¬c+e+g<=a+i → ¬i<=c+e+g → False := by omega

lemma k7r : ¬c+e<=a+g+i → ¬i<=c+e+g → False := by omega

lemma k7s : ¬c+g<=a+e+i → ¬i<=c+e+g → False := by omega

lemma k7t : ¬c+e+g<=a → ¬i<=c+e+g → i<=a → False := by omega

lemma k7u : ¬c+e<=a → i<=a+g → ¬i<=c+e+g → False := by omega

lemma k7v : ¬c+e+g<=a → c+e+g+i<=a → False := by omega

lemma k7w : ¬c+e+g<=a+i → c+e+g+i<=a → False := by omega

lemma k7x : ¬c+e<=a → c+e+g+i<=a → False := by omega

lemma k7y : ¬c+e+i<=a+g → c+e+g+i<=a → False := by omega

lemma k7z : ¬c+e<=a+g+i → c+e+g+i<=a → False := by omega

lemma k7A : ¬c<=a → c+e+g+i<=a → False := by omega

lemma k7B : ¬c+g+i<=a+e → c+e+g+i<=a → False := by omega

lemma k7C : ¬c+g<=a+e+i → c+e+g+i<=a → False := by omega

lemma k7D : ¬c+i<=a+e+g → c+e+g+i<=a → False := by omega

lemma k7E : ¬e+g+i<=a+c → c+e+g+i<=a → False := by omega

lemma k7F : ¬e+i<=a+c → c+e+g+i<=a → False := by omega

lemma k7G : ¬e+i<=a+c+g → c+e+g+i<=a → False := by omega

lemma k7H : ¬g+i<=a+c+e → c+e+g+i<=a → False := by omega

lemma k7I : ¬c+e+g<=a+i → c+e+g<=a → False := by omega

lemma k7J : c+e+g<=a → ¬c+e<=a → False := by omega

lemma k7K : c+e+g<=a → ¬c+g<=a → False := by omega

lemma k7L : c+e+g<=a → ¬c<=a → False := by omega

lemma k7M : c+e+g<=a → ¬c+g<=a+e+i → False := by omega

lemma k7N : c+e+g<=a → ¬e+g<=a+c+i → False := by omega

lemma k7O : ¬c+e+g<=a+i → ¬i<=a+c+e+g → False := by omega

lemma k7P : ¬c+e<=a+g+i → c+e+g<=a+i → False := by omega

lemma k7Q : c+e+g<=a+i → ¬c+g<=a+i → False := by omega

lemma k7R : c+e+g<=a+i → ¬c<=a+i → False := by omega

lemma k7S : c+e+g<=a+i → ¬c+g<=a+e+i → False := by omega

lemma k7T : c+e+g<=a+i → ¬c<=a+e+g+i → False := by omega

lemma k7U : c+e+g<=a+i → ¬e+g<=a+i → False := by omega

lemma k7V : c+e+g<=a+i → ¬g<=a+i → False := by omega

lemma k7W : c+e+g<=a+i → ¬e+g<=a+c+i → False := by omega

lemma k7X : c+e+g<=a+i → ¬e<=a+c+g+i → False := by omega

lemma k7Y : ¬c+e<=a → c+e+i<=a → False := by omega

lemma k7Z : ¬c+i<=a+e+g → c+e+i<=a → False := by omega

lemma k80 : ¬e+i<=a+c+g → c+e+i<=a → False := by omega

lemma k81 : c+e<=a → ¬c+e<=a+g+i → False := by omega

lemma k82 : c+e<=a → ¬c<=a → False := by omega

lemma k83 : c+e<=a → ¬c<=a+i → False := by omega

lemma k84 : c+e<=a → ¬c<=a+e → False := by omega

lemma k85 : c+e<=a → ¬e<=a → False := by omega

lemma k86 : c+e<=a → ¬e<=a+c → False := by omega

lemma k87 : ¬c+e<=a+g+i → c+e+i<=a+g → False := by omega

lemma k88 : c+e+i<=a+g → ¬c+i<=a+g → False := by omega

lemma k89 : c+e+i<=a+g → ¬c<=a+g → False := by omega

lemma k8a : ¬c+i<=a+e+g → c+e+i<=a+g → False := by omega

lemma k8b : c+e+i<=a+g → ¬e<=a+g → False := by omega

lemma k8c : c+e+i<=a+g → ¬i<=a+g → False := by omega

lemma k8d : c+e+i<=a+g → ¬e+i<=a+c+g → False := by omega

lemma k8e : c+e+i<=a+g → ¬i<=a+c+e+g → False := by omega

lemma k8f : c+e<=a+g → ¬c+e<=a+g+i → False := by omega

lemma k8g : ¬c+e<=a+g+i → ¬g+i<=a+c+e → False := by omega

lemma k8h : ¬c+e<=a+g+i → ¬g<=a+c+e+i → False := by omega

lemma k8i : ¬c<=a+e+g+i → c+e<=a+g+i → False := by omega

lemma k8j : c+e<=a+g+i → ¬e<=a+g+i → False := by omega

lemma k8k : c+e<=a+g+i → ¬e<=a+c+g+i → False := by omega

lemma k8l : ¬c<=a → c+g+i<=a → False := by omega

lemma k8m : ¬c+i<=a+g → c+g+i<=a → False := by omega

lemma k8n : ¬c+g<=a+e+i → c+g+i<=a → False := by omega

lemma k8o : ¬c+g<=a+i → c+g<=a → False := by omega

lemma k8p : ¬c<=a → c+g<=a → False := by omega

lemma k8q : ¬c+g<=a+e+i → c+g<=a → False := by omega

lemma k8r : ¬c+g<=a+e+i → c+g<=a+i → False := by omega

lemma k8s : ¬c<=a → c+i<=a → False := by omega

lemma k8t : ¬c+i<=a+g → c+i<=a → False := by omega

lemma k8u : ¬c+i<=a+e+g → c+i<=a → False := by omega

lemma k8v : ¬c<=a+i → c<=a → False := by omega

lemma k8w : c<=a → ¬c<=a+e → False := by omega

lemma k8x : ¬i<=a+c → ¬c<=a+i → False := by omega

lemma k8y : ¬c<=a+g+i → c<=a+i → False := by omega

lemma k8z : ¬c+i<=a+e+g → c+i<=a+g → False := by omega

lemma k8A : ¬i<=a+g → c+i<=a+g → False := by omega

lemma k8B : ¬c<=a+g+i → ¬g+i<=a+c → False := by omega

lemma k8C : ¬c+g+i<=a+e → ¬e<=a+c+g+i → False := by omega

lemma k8D : c+g+i<=a+e → ¬c+g<=a+e+i → False := by omega

lemma k8E : c+g+i<=a+e → ¬c+i<=a+e → False := by omega

lemma k8F : c+g+i<=a+e → ¬c<=a+e → False := by omega

lemma k8G : ¬c+i<=a+e+g → c+g+i<=a+e → False := by omega

lemma k8H : c+g+i<=a+e → ¬c<=a+e+g+i → False := by omega

lemma k8I : ¬g+i<=a+c+e → c+g+i<=a+e → False := by omega

lemma k8J : c+g+i<=a+e → ¬g<=a+c+e+i → False := by omega

lemma k8K : ¬c+g<=a+e+i → c+g<=a+e → False := by omega

lemma k8L : ¬e+i<=a+c+g → ¬c+g<=a+e+i → False := by omega

lemma k8M : ¬e<=a+c+g → ¬c+g<=a+e+i → False := by omega

lemma k8N : ¬c+g<=a+e+i → ¬i<=a+c+e+g → False := by omega

lemma k8O : c+g<=a+e+i → ¬c<=a+e+g+i → False := by omega

lemma k8P : c+g<=a+e+i → ¬g<=a+e+i → False := by omega

lemma k8Q : c+g<=a+e+i → ¬g<=a+c+e+i → False := by omega

lemma k8R : c+i<=a+e → ¬c<=a+e → False := by omega

lemma k8S : c+i<=a+e → ¬c+i<=a+e+g → False := by omega

lemma k8T : c+i<=a+e → ¬i<=a+e → False := by omega

lemma k8U : ¬c+i<=a+e+g → ¬e+g<=a+c+i → False := by omega

lemma k8V : ¬e<=a+c+g+i → ¬c+i<=a+e+g → False := by omega

lemma k8W : c+i<=a+e+g → ¬c<=a+e+g+i → False := by omega

lemma k8X : c+i<=a+e+g → ¬i<=a+c+e+g → False := by omega

lemma k8Y : ¬e+g+i<=a+c → ¬c<=a+e+g+i → False := by omega

lemma k8Z : ¬e+i<=a+c+g → ¬c<=a+e+g+i → False := by omega

lemma k90 : ¬g+i<=a+c+e → ¬c<=a+e+g+i → False := by omega

lemma k91 : ¬e+g+i<=a+c → e+g+i<=a → False := by omega

lemma k92 : ¬e<=a → e+g<=a → False := by omega

lemma k93 : e+g<=a → ¬e<=a+g+i → False := by omega

lemma k94 : e+g<=a → ¬g<=a+e → False := by omega

lemma k95 : e+g<=a → ¬g<=a+e+i → False := by omega

lemma k96 : ¬e+i<=a+c → e+i<=a → False := by omega

lemma k97 : e<=a → ¬e<=a+g → False := by omega

lemma k98 : e+i<=a+g → ¬e<=a+g+i → False := by omega

lemma k99 : e+i<=a+g → ¬i<=a+g → False := by omega

lemma k9a : ¬e+i<=a+c+g → e+i<=a+g → False := by omega

lemma k9b : ¬i<=a → g+i<=a → False := by omega

lemma k9c : ¬i<=a+g → g+i<=a → False := by omega

lemma k9d : g+i<=a → ¬g<=a+e+i → False := by omega

lemma k9e : ¬g+i<=a+c → g+i<=a → False := by omega

lemma k9f : ¬g+i<=a+c+e → g+i<=a → False := by omega

lemma k9g : g<=a → ¬g<=a+e → False := by omega

lemma k9h : e+g+i<=a+c → ¬e+g<=a+c → False := by omega

lemma k9i : e+g+i<=a+c → ¬e+g<=a+c+i → False := by omega

lemma k9j : e+g+i<=a+c → ¬e+i<=a+c → False := by omega

lemma k9k : e+g+i<=a+c → ¬e<=a+c → False := by omega

lemma k9l : e+g+i<=a+c → ¬e+i<=a+c+g → False := by omega

lemma k9m : ¬e<=a+c+g → e+g+i<=a+c → False := by omega

lemma k9n : e+g+i<=a+c → ¬i<=a+c → False := by omega

lemma k9o : e+g+i<=a+c → ¬g+i<=a+c+e → False := by omega

lemma k9p : e+g<=a+c+i → ¬e<=a+c+g+i → False := by omega

lemma k9q : e+g<=a+c+i → ¬g<=a+c+e+i → False := by omega

lemma k9r : ¬e+i<=a+c+g → e+i<=a+c → False := by omega

lemma k9s : ¬e<=a+c+g → e+i<=a+c+g → False := by omega

lemma k9t : e+i<=a+c+g → ¬i<=a+c+e+g → False := by omega

lemma k9u : e<=a+c+g → ¬e<=a+c+g+i → False := by omega

lemma k9v : ¬g+i<=a+c+e → ¬e<=a+c+g+i → False := by omega

lemma k9w : g+i<=a+c+e → ¬g<=a+c+e+i → False := by omega

lemma k9x : g+i<=a+c+e → ¬i<=a+c+e+g → False := by omega

lemma k9y : h<=f → ¬j<=f → j<=h → False := by omega

lemma k9z : ¬h<=f+j → ¬j<=h → False := by omega

lemma k9A : ¬f<=d → j<=h → f+h<=d+j → False := by omega

lemma k9B : j<=h → f<=d+j → ¬f<=d+h → False := by omega

lemma k9C : ¬j<=h → ¬h<=d+j → False := by omega

lemma k9D : j<=h → h<=d+f → ¬j<=d+f → False := by omega

lemma k9E : d+f+h<=b+j → ¬d+f<=b → j<=h → False := by omega

lemma k9F : j<=h → d+f<=b → ¬d+f+j<=b+h → False := by omega

lemma k9G : j<=h → d+f<=b+j → ¬d+f<=b+h → False := by omega

lemma k9H : ¬d<=b → d+h<=b+j → j<=h → False := by omega

lemma k9I : d<=b → j<=h → ¬d+j<=b+h → False := by omega

lemma k9J : j<=h → d<=b+j → ¬d<=b+h → False := by omega

lemma k9K : j<=h → d+h<=b+f → ¬d+j<=b+f → False := by omega

lemma k9L : d+h<=b+f+j → j<=h → ¬d<=b+f → False := by omega

lemma k9M : d<=b+f → j<=h → ¬d+j<=b+f+h → False := by omega

lemma k9N : f<=b → ¬f+j<=b+h → j<=h → False := by omega

lemma k9O : j<=h → h<=b → ¬j<=b → False := by omega

lemma k9P : ¬h<=b+j → ¬j<=h → False := by omega

lemma k9Q : f+h<=b+d+j → j<=h → ¬f<=b+d → False := by omega

lemma k9R : j<=h → f<=b+d → ¬f+j<=b+d+h → False := by omega

lemma k9S : f<=b+d+j → ¬f<=b+d+h → j<=h → False := by omega

lemma k9T : ¬j<=h → ¬h<=b+d+j → False := by omega

lemma k9U : ¬j<=h → j<=f → ¬h<=f → False := by omega

lemma k9V : ¬j<=f+h → j<=h → False := by omega

lemma k9W : j<=h → ¬j<=d+h → False := by omega

lemma k9X : ¬j<=h → ¬h<=d+f → j<=d+f → False := by omega

lemma k9Y : ¬j<=d+f+h → j<=h → False := by omega

lemma k9Z : ¬j<=h → ¬d+f+h<=b+j → d+f<=b → False := by omega

lemma ka0 : ¬d+f<=b → ¬j<=h → d+f+j<=b+h → False := by omega

lemma ka1 : ¬j<=h → ¬d+h<=b → d+j<=b → False := by omega

lemma ka2 : ¬d<=b → d+j<=b+h → ¬j<=h → False := by omega

lemma ka3 : ¬j<=h → d<=b+f → ¬d+h<=b+f+j → False := by omega

lemma ka4 : ¬j<=h → ¬d<=b+f → d+j<=b+f+h → False := by omega

lemma ka5 : ¬h<=b → j<=b → ¬j<=h → False := by omega

lemma ka6 : j<=h → ¬j<=b+h → False := by omega

lemma ka7 : ¬j<=h → ¬f+h<=b+d+j → f<=b+d → False := by omega

lemma ka8 : ¬j<=h → ¬f<=b+d → f+j<=b+d+h → False := by omega

lemma ka9 : j<=h → ¬j<=b+d+h → False := by omega

lemma kaa : j<=h → ¬j<=b+d+f+h → False := by omega

lemma kab : h+j<=f → f<=d+j → ¬h<=d → False := by omega

lemma kac : d+f<=b+h+j → ¬d<=b → h+j<=f → False := by omega

lemma kad : d<=b → ¬d+h+j<=b+f → h+j<=f → False := by omega

lemma kae : h+j<=f → ¬j<=f+h → False := by omega

lemma kaf : d<=b → ¬h+j<=f → ¬d+f<=b+h+j → False := by omega

lemma kag : ¬d<=b → d+h+j<=b+f → ¬h+j<=f → False := by omega

lemma kah : ¬h+j<=f → ¬f<=b+d+h → j<=b+d → False := by omega

lemma kai : ¬h+j<=b+d+f → h+j<=f → False := by omega

lemma kaj : f<=d → ¬h<=d → h<=f → False := by omega

lemma kak : f+j<=d+h → ¬j<=d → h<=f → False := by omega

lemma kal : ¬h<=f → ¬f<=d+h → False := by omega

lemma kam : h<=f → j<=d → ¬h+j<=d+f → False := by omega

lemma kan : h<=f → j<=d+h → ¬j<=d+f → False := by omega

lemma kao : h<=f → ¬d+h<=b → d+f<=b → False := by omega

lemma kap : d+f+j<=b+h → ¬d+j<=b → h<=f → False := by omega

lemma kaq : ¬d<=b → d+f<=b+h → h<=f → False := by omega

lemma kar : d+f<=b+h+j → ¬d<=b+j → h<=f → False := by omega

lemma kas : h<=f → ¬d+h+j<=b+f → d+j<=b → False := by omega

lemma kat : d<=b → h<=f → ¬d+h<=b+f → False := by omega

lemma kau : d<=b+j → ¬d+h<=b+f+j → h<=f → False := by omega

lemma kav : d+j<=b+h → ¬d+j<=b+f → h<=f → False := by omega

lemma kaw : h<=f → ¬d<=b+f+j → d<=b+h+j → False := by omega

lemma kax : h<=f → ¬h<=b → f<=b → False := by omega

lemma kay : h<=f → f+j<=b+h → ¬j<=b → False := by omega

lemma kaz : ¬h<=f → ¬f<=b+h → False := by omega

lemma kaA : h<=f → j<=b → ¬h+j<=b+f → False := by omega

lemma kaB : f<=b+d → ¬h<=b+d → h<=f → False := by omega

lemma kaC : f<=b+d+j → ¬h<=b+d+j → h<=f → False := by omega

lemma kaD : h<=f → f+j<=b+d+h → ¬j<=b+d → False := by omega

lemma kaE : ¬f<=b+d+h → ¬h<=f → False := by omega

lemma kaF : h<=f → j<=b+d → ¬h+j<=b+d+f → False := by omega

lemma kaG : ¬h<=f+j → h<=f → False := by omega

lemma kaH : ¬h<=f → ¬j<=d → h+j<=d+f → False := by omega

lemma kaI : ¬h<=f → j<=d+f → ¬j<=d+h → False := by omega

lemma kaJ : h<=f → ¬h<=d+f → False := by omega

lemma kaK : ¬h<=f → ¬d+f+j<=b+h → d+j<=b → False := by omega

lemma kaL : d<=b → ¬d+f<=b+h → ¬h<=f → False := by omega

lemma kaM : d<=b+j → ¬h<=f → ¬d+f<=b+h+j → False := by omega

lemma kaN : ¬h<=f → d+h+j<=b+f → ¬d+j<=b → False := by omega

lemma kaO : ¬h<=f → ¬d<=b → d+h<=b+f → False := by omega

lemma kaP : ¬h<=f → d+h<=b+f+j → ¬d<=b+j → False := by omega

lemma kaQ : ¬h<=f → h<=b → ¬f<=b → False := by omega

lemma kaR : ¬f+j<=b+h → j<=b → ¬h<=f → False := by omega

lemma kaS : ¬h<=f → h+j<=b+f → ¬j<=b → False := by omega

lemma kaT : h<=f → ¬h<=b+f → False := by omega

lemma kaU : ¬h<=f → ¬f+j<=b+d+h → j<=b+d → False := by omega

lemma kaV : h+j<=b+d+f → ¬h<=f → ¬j<=b+d → False := by omega

lemma kaW : ¬h<=b+d+f → h<=f → False := by omega

lemma kaX : ¬j<=f+h → ¬h<=f+j → False := by omega

lemma kaY : h<=f+j → j<=d → ¬h<=d+f → False := by omega

lemma kaZ : ¬d<=b → h<=f+j → d+f+j<=b+h → False := by omega

lemma kb0 : d<=b → ¬d+h<=b+f+j → h<=f+j → False := by omega

lemma kb1 : h<=f+j → d+j<=b+h → ¬d<=b+f → False := by omega

lemma kb2 : ¬f+j<=b+d+h → ¬h<=f+j → False := by omega

lemma kb3 : d<=b → ¬h<=f+j → ¬d+f+j<=b+h → False := by omega

lemma kb4 : ¬h<=f+j → ¬d+j<=b → d+h<=b+f → False := by omega

lemma kb5 : ¬d<=b → d+h<=b+f+j → ¬h<=f+j → False := by omega

lemma kb6 : ¬h<=f+j → ¬f+j<=b → h<=b → False := by omega

lemma kb7 : ¬f<=b → h<=b+j → ¬h<=f+j → False := by omega

lemma kb8 : j<=f → ¬h<=d → f+h<=d+j → False := by omega

lemma kb9 : ¬j<=f → ¬f<=d+j → False := by omega

lemma kba : j<=f → d+f+h<=b+j → ¬d+h<=b → False := by omega

lemma kbb : j<=f → d+h<=b → ¬d+h+j<=b+f → False := by omega

lemma kbc : j<=f → ¬d+j<=b+f → d<=b → False := by omega

lemma kbd : j<=f → ¬h+j<=b → f+h<=b → False := by omega

lemma kbe : j<=f → f+h<=b+d+j → ¬h<=b+d → False := by omega

lemma kbf : j<=f → f<=b+d → ¬j<=b+d → False := by omega

lemma kbg : j<=f → h<=b+d → ¬h+j<=b+d+f → False := by omega

lemma kbh : j<=f → h<=b+d+j → ¬h<=b+d+f → False := by omega

lemma kbi : ¬j<=f+h → j<=f → False := by omega

lemma kbj : j<=f → ¬j<=d+f → False := by omega

lemma kbk : ¬d+f<=b → d+j<=b → ¬j<=f → False := by omega

lemma kbl : ¬d+h<=b → d+h+j<=b+f → ¬j<=f → False := by omega

lemma kbm : ¬f<=b → j<=b → ¬j<=f → False := by omega

lemma kbn : ¬h<=b → h+j<=b+f → ¬j<=f → False := by omega

lemma kbo : j<=f → ¬j<=b+f → False := by omega

lemma kbp : ¬f+h<=b+d → h+j<=b+d → ¬j<=f → False := by omega

lemma kbq : ¬f+h<=b+d+j → h<=b+d → ¬j<=f → False := by omega

lemma kbr : j<=f+h → f+h<=d → ¬j<=d → False := by omega

lemma kbs : j<=f+h → d+f+h<=b → ¬d+j<=b → False := by omega

lemma kbt : ¬d<=b → d+f+h<=b+j → j<=f+h → False := by omega

lemma kbu : j<=f+h → ¬d+j<=b+h → d+f<=b → False := by omega

lemma kbv : j<=f+h → ¬d<=b+f → d+h<=b+j → False := by omega

lemma kbw : j<=f+h → d<=b → ¬d+j<=b+f+h → False := by omega

lemma kbx : j<=f+h → d<=b+j → ¬d<=b+f+h → False := by omega

lemma kby : j<=f+h → h<=b → ¬j<=b+f → False := by omega

lemma kbz : j<=f+h → ¬j<=b+d → f+h<=b+d → False := by omega

lemma kbA : ¬j<=f+h → ¬f+h<=d → j<=d → False := by omega

lemma kbB : ¬j<=f+h → j<=d+h → ¬f<=d → False := by omega

lemma kbC : ¬j<=d+f+h → j<=f+h → False := by omega

lemma kbD : ¬d+f+h<=b+j → ¬j<=f+h → d<=b → False := by omega

lemma kbE : ¬j<=f+h → ¬d+h<=b+j → d<=b+f → False := by omega

lemma kbF : ¬j<=f+h → ¬d<=b → d+j<=b+f+h → False := by omega

lemma kbG : ¬j<=f+h → ¬f+h<=b → j<=b → False := by omega

lemma kbH : ¬j<=f+h → j<=b+d → ¬f+h<=b+d → False := by omega

lemma kbI : j<=f+h → ¬j<=b+d+f+h → False := by omega

lemma kbJ : f+h<=d → d<=b+h → ¬f<=b → False := by omega

lemma kbK : d<=b+h+j → ¬f<=b+j → f+h<=d → False := by omega

lemma kbL : f+h<=d → d+j<=b+f → ¬h+j<=b → False := by omega

lemma kbM : d+j<=b+f+h → f+h<=d → ¬j<=b → False := by omega

lemma kbN : f+h<=d → j<=b → ¬f+h+j<=b+d → False := by omega

lemma kbO : f+h<=d → j<=b+f → ¬h+j<=b+d → False := by omega

lemma kbP : f+h<=d → ¬f+h<=d+j → False := by omega

lemma kbQ : f+h<=d → ¬f<=d → False := by omega

lemma kbR : f+h<=d → ¬f<=d+h → False := by omega

lemma kbS : f+h<=d → ¬h<=d → False := by omega

lemma kbT : f+h<=d → ¬h<=d+j → False := by omega

lemma kbU : f+h<=d → ¬h<=d+f → False := by omega

lemma kbV : ¬f+h<=d → ¬d<=b → f+h<=b → False := by omega

lemma kbW : ¬d<=b+f → h<=b → ¬f+h<=d → False := by omega

lemma kbX : ¬f+h<=d → ¬d+j<=b+f+h → j<=b → False := by omega

lemma kbY : ¬f+h<=d → ¬j<=b → f+h+j<=b+d → False := by omega

lemma kbZ : f+h<=d+j → ¬f<=b → d+j<=b+h → False := by omega

lemma kc0 : ¬f+h<=d+j → ¬d+j<=b+f+h → False := by omega

lemma kc1 : j<=b → ¬f+h<=b+d → f+h<=d+j → False := by omega

lemma kc2 : f+h<=d+j → ¬f<=d+j → False := by omega

lemma kc3 : ¬f+h<=d+j → h<=b → ¬d+j<=b+f → False := by omega

lemma kc4 : ¬f+h<=d+j → h<=b+j → ¬d<=b+f → False := by omega

lemma kc5 : ¬f+h<=b+d+j → f+h<=d+j → False := by omega

lemma kc6 : d+h<=b+f+j → ¬h<=b → f+j<=d → False := by omega

lemma kc7 : h<=b → ¬f+h+j<=b+d → f+j<=d → False := by omega

lemma kc8 : ¬f<=d → f+j<=d → False := by omega

lemma kc9 : f+j<=d → ¬j<=d → False := by omega

lemma kca : ¬j<=d+f → f+j<=d → False := by omega

lemma kcb : ¬f+j<=d → ¬d+h<=b+j → f+h<=b → False := by omega

lemma kcc : ¬f+j<=d → ¬d+h<=b+f+j → h<=b → False := by omega

lemma kcd : ¬f+j<=d → ¬h<=b → f+h+j<=b+d → False := by omega

lemma kce : f<=d → d<=b → ¬f<=b → False := by omega

lemma kcf : d+j<=b+h → ¬f+j<=b+h → f<=d → False := by omega

lemma kcg : d+h+j<=b+f → f<=d → ¬h+j<=b → False := by omega

lemma kch : ¬h<=b → f<=d → d+h<=b+f → False := by omega

lemma kci : f<=d → d+h<=b+f+j → ¬h<=b+j → False := by omega

lemma kcj : ¬f<=d → ¬d<=b+f → False := by omega

lemma kck : ¬f<=d → ¬d<=b+f+j → False := by omega

lemma kcl : f<=d → d+j<=b+f+h → ¬j<=b+h → False := by omega

lemma kcm : ¬f<=d → ¬d<=b+f+h → False := by omega

lemma kcn : h+j<=b → f<=d → ¬f+h+j<=b+d → False := by omega

lemma kco : h<=b → f<=d → ¬f+h<=b+d → False := by omega

lemma kcp : ¬f+h<=b+d+j → f<=d → h<=b+j → False := by omega

lemma kcq : j<=b+h → f<=d → ¬f+j<=b+d+h → False := by omega

lemma kcr : j<=b+f → ¬j<=b+d → f<=d → False := by omega

lemma kcs : f<=d → ¬f<=d+j → False := by omega

lemma kct : f<=d → ¬f<=d+h → False := by omega

lemma kcu : ¬f<=d → f<=b → ¬d<=b → False := by omega

lemma kcv : ¬f<=d → ¬d+h+j<=b+f → h+j<=b → False := by omega

lemma kcw : ¬f<=d → ¬d+h<=b+f → h<=b → False := by omega

lemma kcx : ¬f<=d → ¬d+h<=b+f+j → h<=b+j → False := by omega

lemma kcy : ¬f<=d → j<=b → ¬d+j<=b+f → False := by omega

lemma kcz : ¬f<=d → ¬d+j<=b+f+h → j<=b+h → False := by omega

lemma kcA : ¬f<=d → ¬h+j<=b → f+h+j<=b+d → False := by omega

lemma kcB : ¬h<=b → ¬f<=d → f+h<=b+d → False := by omega

lemma kcC : ¬f<=d → ¬h<=b+j → f+h<=b+d+j → False := by omega

lemma kcD : ¬f<=d → ¬j<=b+h → f+j<=b+d+h → False := by omega

lemma kcE : ¬f<=d → h+j<=b+d → ¬h+j<=b+f → False := by omega

lemma kcF : f<=d → ¬f<=b+d → False := by omega

lemma kcG : f<=d → ¬f<=b+d+h → False := by omega

lemma kcH : ¬f<=d+j → ¬j<=d+f → False := by omega

lemma kcI : f<=d+j → d+j<=b+h → ¬f<=b+h → False := by omega

lemma kcJ : d+h+j<=b+f → ¬h<=b → f<=d+j → False := by omega

lemma kcK : f<=d+j → ¬h<=b+j → d+h<=b+f → False := by omega

lemma kcL : ¬f<=d+j → ¬d+j<=b+f → False := by omega

lemma kcM : j<=b+h → ¬f<=b+d+h → f<=d+j → False := by omega

lemma kcN : ¬d+h+j<=b+f → h<=b → ¬f<=d+j → False := by omega

lemma kcO : ¬h<=b → f+h<=b+d+j → ¬f<=d+j → False := by omega

lemma kcP : ¬d+h<=b+f+j → ¬f+j<=d+h → False := by omega

lemma kcQ : ¬h<=d+f → ¬f<=d+h → False := by omega

lemma kcR : f<=d+h → ¬f+j<=b+h → d+j<=b → False := by omega

lemma kcS : d+h+j<=b+f → ¬j<=b → f<=d+h → False := by omega

lemma kcT : ¬d<=b+f → ¬f<=d+h → False := by omega

lemma kcU : f<=d+h → h<=b → ¬f<=b+d → False := by omega

lemma kcV : j<=b → f<=d+h → ¬f+j<=b+d+h → False := by omega

lemma kcW : h+j<=b+f → ¬j<=b+d → f<=d+h → False := by omega

lemma kcX : ¬f<=d+h → ¬d+h<=b+j → f<=b+j → False := by omega

lemma kcY : ¬d+j<=b → f+j<=b+h → ¬f<=d+h → False := by omega

lemma kcZ : ¬f<=d+h → ¬d+h+j<=b+f → j<=b → False := by omega

lemma kd0 : ¬d+j<=b+f → j<=b+h → ¬f<=d+h → False := by omega

lemma kd1 : ¬h<=b → f<=b+d → ¬f<=d+h → False := by omega

lemma kd2 : ¬j<=b → ¬f<=d+h → f+j<=b+d+h → False := by omega

lemma kd3 : f<=d+h → ¬f<=b+d+h → False := by omega

lemma kd4 : f<=d+h+j → ¬f<=b+d+h → j<=b → False := by omega

lemma kd5 : ¬h+j<=b+d+f → ¬f<=d+h+j → False := by omega

lemma kd6 : ¬f<=b → h+j<=d → d+f<=b+h+j → False := by omega

lemma kd7 : ¬f<=b → f+h+j<=b+d → ¬h+j<=d → False := by omega

lemma kd8 : d<=b → ¬h<=b → h<=d → False := by omega

lemma kd9 : d<=b+j → ¬h<=b+j → h<=d → False := by omega

lemma kda : h<=d → d+j<=b+f+h → ¬j<=b+f → False := by omega

lemma kdb : j<=b → ¬h+j<=b+d → h<=d → False := by omega

lemma kdc : h<=d → j<=b+f → ¬h+j<=b+d+f → False := by omega

lemma kdd : ¬h<=d → h+j<=b+d → ¬j<=b → False := by omega

lemma kde : ¬h<=b+d → h<=d → False := by omega

lemma kdf : h<=d+j → ¬f+h<=b+j → d+f<=b → False := by omega

lemma kdg : h<=d+j → ¬f<=b → d+f+j<=b+h → False := by omega

lemma kdh : ¬d<=b+f+h → ¬h<=d+j → False := by omega

lemma kdi : h<=d+j → ¬f+h<=b+d+j → f<=b → False := by omega

lemma kdj : ¬h<=d+j → ¬d+f+j<=b+h → f<=b → False := by omega

lemma kdk : ¬d+j<=b → h<=b → ¬h<=d+j → False := by omega

lemma kdl : f+h<=b+d+j → ¬h<=d+j → ¬f<=b → False := by omega

lemma kdm : j<=d → d+f+h<=b+j → ¬f+h<=b → False := by omega

lemma kdn : j<=d → d<=b → ¬j<=b → False := by omega

lemma kdo : j<=d → ¬h<=b+f → d+h<=b+f+j → False := by omega

lemma kdp : j<=d → f+h<=b → ¬f+h+j<=b+d → False := by omega

lemma kdq : j<=d → ¬h+j<=b+d+f → h<=b+f → False := by omega

lemma kdr : j<=d → ¬j<=d+f → False := by omega

lemma kds : ¬d+f<=b+h → ¬j<=d → f+j<=b+h → False := by omega

lemma kdt : ¬j<=d → h<=b → ¬d+h<=b+j → False := by omega

lemma kdu : ¬d<=b → ¬j<=d → j<=b → False := by omega

lemma kdv : ¬j<=d → ¬d+h<=b+f+j → h<=b+f → False := by omega

lemma kdw : ¬d<=b+f → j<=b+f → ¬j<=d → False := by omega

lemma kdx : ¬h<=b → h+j<=b+d → ¬j<=d → False := by omega

lemma kdy : ¬j<=d → ¬h<=b+f → h+j<=b+d+f → False := by omega

lemma kdz : j<=d → ¬j<=b+d → False := by omega

lemma kdA : j<=d+h → ¬j<=b+d → h<=b → False := by omega

lemma kdB : ¬d+f<=b+h+j → ¬h+j<=d+f → False := by omega

lemma kdC : ¬h+j<=b+d+f → h+j<=d+f → False := by omega

lemma kdD : h<=d+f → ¬h<=b → d+f<=b → False := by omega

lemma kdE : d+f+j<=b+h → h<=d+f → ¬j<=b → False := by omega

lemma kdF : ¬d+f<=b+h → ¬h<=d+f → False := by omega

lemma kdG : ¬h<=d+f → ¬d<=b+f+h → False := by omega

lemma kdH : ¬h<=d+f → ¬f<=b+h → False := by omega

lemma kdI : ¬h+j<=b+d+f → h<=d+f → j<=b → False := by omega

lemma kdJ : ¬f<=b+d+h → ¬h<=d+f → False := by omega

lemma kdK : ¬d+f<=b → h<=b → ¬h<=d+f → False := by omega

lemma kdL : ¬d+f+j<=b+h → ¬h<=d+f → j<=b → False := by omega

lemma kdM : ¬h<=d+f → ¬f+j<=b+h → j<=b+d → False := by omega

lemma kdN : ¬h<=d+f → ¬j<=b → h+j<=b+d+f → False := by omega

lemma kdO : h<=d+f → ¬h<=b+d+f → False := by omega

lemma kdP : d+f+h<=b+j → ¬h<=b → j<=d+f → False := by omega

lemma kdQ : ¬d+f<=b+h+j → ¬j<=d+f → False := by omega

lemma kdR : ¬h+j<=b+d+f → h<=b → j<=d+f → False := by omega

lemma kdS : ¬f<=b+d+h+j → ¬j<=d+f → False := by omega

lemma kdT : ¬d+f+h<=b+j → h<=b → ¬j<=d+f → False := by omega

lemma kdU : ¬j<=d+f → ¬d+f<=b+h → j<=b+h → False := by omega

lemma kdV : ¬f<=b+h → j<=b+d+h → ¬j<=d+f → False := by omega

lemma kdW : ¬h<=b → h+j<=b+d+f → ¬j<=d+f → False := by omega

lemma kdX : ¬h<=b+j → h<=b+d+f → ¬j<=d+f → False := by omega

lemma kdY : j<=d+f+h → d+f+h<=b → ¬j<=b → False := by omega

lemma kdZ : ¬j<=d+f+h → ¬d+f+h<=b+j → False := by omega

lemma ke0 : d+f<=b → ¬j<=b+h → j<=d+f+h → False := by omega

lemma ke1 : ¬j<=d+f+h → j<=b+h → ¬d+f<=b → False := by omega

lemma ke2 : ¬j<=d+f+h → j<=b+f+h → ¬d<=b → False := by omega

lemma ke3 : ¬j<=d+f+h → ¬f+h<=b → j<=b+d → False := by omega

lemma ke4 : ¬j<=d+f+h → j<=b+d+f → ¬h<=b → False := by omega

lemma ke5 : ¬j<=b+d+f+h → j<=d+f+h → False := by omega

lemma ke6 : ¬d+f+h<=b+j → d+f+h+j<=b → False := by omega

lemma ke7 : ¬d+f<=b → d+f+h+j<=b → False := by omega

lemma ke8 : ¬d+f+j<=b+h → d+f+h+j<=b → False := by omega

lemma ke9 : ¬d+h+j<=b+f → d+f+h+j<=b → False := by omega

lemma kea : ¬d+h<=b+f+j → d+f+h+j<=b → False := by omega

lemma keb : ¬d+j<=b+f+h → d+f+h+j<=b → False := by omega

lemma kec : ¬h<=b → d+f+h+j<=b → False := by omega

lemma ked : ¬f+h+j<=b+d → d+f+h+j<=b → False := by omega

lemma kee : ¬d+f+h<=b+j → d+f+h<=b → False := by omega

lemma kef : ¬d+f<=b → d+f+h<=b → False := by omega

lemma keg : ¬d<=b → d+f+h<=b → False := by omega

lemma keh : ¬d+h<=b+f+j → d+f+h<=b → False := by omega

lemma kei : ¬h<=b → d+f+h<=b → False := by omega

lemma kej : ¬f+h<=b+d → d+f+h<=b → False := by omega

lemma kek : ¬f+h<=b+d+j → d+f+h<=b → False := by omega

lemma kel : ¬d+f+h<=b+j → ¬j<=b+d+f+h → False := by omega

lemma kem : d+f+h<=b+j → ¬d+f<=b+j → False := by omega

lemma ken : d+f+h<=b+j → ¬d+f<=b+h+j → False := by omega

lemma keo : d+f+h<=b+j → ¬d+h<=b+j → False := by omega

lemma kep : d+f+h<=b+j → ¬d<=b+j → False := by omega

lemma keq : ¬d+h<=b+f+j → d+f+h<=b+j → False := by omega

lemma ker : d+f+h<=b+j → ¬d<=b+f+h+j → False := by omega

lemma kes : d+f+h<=b+j → ¬h<=b+j → False := by omega

lemma ket : ¬f+h<=b+d+j → d+f+h<=b+j → False := by omega

lemma keu : ¬f<=b+d+h+j → d+f+h<=b+j → False := by omega

lemma kev : d+f+h<=b+j → ¬h<=b+d+f+j → False := by omega

lemma kew : ¬d+f<=b+h → d+f<=b → False := by omega

lemma kex : ¬d+f<=b+h+j → d+f<=b → False := by omega

lemma key : ¬d<=b → d+f<=b → False := by omega

lemma kez : ¬f<=b+d+h → d+f<=b → False := by omega

lemma keA : ¬f<=b+d+h+j → d+f<=b → False := by omega

lemma keB : ¬d+f+j<=b+h → ¬h<=b+d+f+j → False := by omega

lemma keC : d+f+j<=b+h → ¬d+f<=b+h → False := by omega

lemma keD : d+f+j<=b+h → ¬d+f<=b+h+j → False := by omega

lemma keE : d+f+j<=b+h → ¬d+j<=b+h → False := by omega

lemma keF : d+f+j<=b+h → ¬d<=b+h → False := by omega

lemma keG : d+f+j<=b+h → ¬d+j<=b+f+h → False := by omega

lemma keH : d+f+j<=b+h → ¬d<=b+f+h → False := by omega

lemma keI : d+f+j<=b+h → ¬j<=b+h → False := by omega

lemma keJ : ¬f+j<=b+d+h → d+f+j<=b+h → False := by omega

lemma keK : d+f+j<=b+h → ¬f<=b+d+h → False := by omega

lemma keL : ¬f<=b+d+h+j → d+f+j<=b+h → False := by omega

lemma keM : d+f+j<=b+h → ¬j<=b+d+f+h → False := by omega

lemma keN : ¬d+f<=b+h → ¬h<=b+d+f → False := by omega

lemma keO : d+f<=b+h → ¬d+f<=b+h+j → False := by omega

lemma keP : ¬f<=b+d+h → d+f<=b+h → False := by omega

lemma keQ : ¬h+j<=b+d+f → ¬d+f<=b+h+j → False := by omega

lemma keR : ¬h<=b+d+f → ¬d+f<=b+h+j → False := by omega

lemma keS : ¬f<=b+d+h+j → d+f<=b+h+j → False := by omega

lemma keT : ¬d<=b → d+h<=b → False := by omega

lemma keU : ¬h<=b → d+h<=b → False := by omega

lemma keV : ¬d+h<=b+f+j → d+h<=b+j → False := by omega

lemma keW : d+h<=b+j → ¬d<=b+f+h+j → False := by omega

lemma keX : ¬d<=b → d+j<=b → False := by omega

lemma keY : ¬d+j<=b+f → d+j<=b → False := by omega

lemma keZ : ¬d<=b+f → d+j<=b → False := by omega

lemma kf0 : ¬d+j<=b+f+h → d+j<=b → False := by omega

lemma kf1 : ¬j<=b → d+j<=b → False := by omega

lemma kf2 : ¬j<=b+d → d+j<=b → False := by omega

lemma kf3 : d<=b → ¬d<=b+j → False := by omega

lemma kf4 : d<=b → ¬d<=b+f → False := by omega

lemma kf5 : d<=b → ¬d<=b+f+h → False := by omega

lemma kf6 : ¬j<=b+d → ¬d<=b+j → False := by omega

lemma kf7 : d+j<=b+h → ¬d<=b+h+j → False := by omega

lemma kf8 : d+j<=b+h → ¬j<=b+h → False := by omega

lemma kf9 : d+j<=b+h → ¬j<=b+d+h → False := by omega

lemma kfa : d+j<=b+h → ¬j<=b+d+f+h → False := by omega

lemma kfb : ¬d<=b+h+j → ¬h+j<=b+d → False := by omega

lemma kfc : ¬f<=b+d+h+j → ¬d+h+j<=b+f → False := by omega

lemma kfd : d+h+j<=b+f → ¬d+h<=b+f → False := by omega

lemma kfe : ¬d+h<=b+f+j → d+h+j<=b+f → False := by omega

lemma kff : d+h+j<=b+f → ¬d+j<=b+f → False := by omega

lemma kfg : d+h+j<=b+f → ¬d<=b+f → False := by omega

lemma kfh : d+h+j<=b+f → ¬d+j<=b+f+h → False := by omega

lemma kfi : d+h+j<=b+f → ¬d<=b+f+h+j → False := by omega

lemma kfj : d+h+j<=b+f → ¬h+j<=b+f → False := by omega

lemma kfk : d+h+j<=b+f → ¬h<=b+f → False := by omega

lemma kfl : d+h+j<=b+f → ¬h+j<=b+d+f → False := by omega

lemma kfm : d+h+j<=b+f → ¬h<=b+d+f+j → False := by omega

lemma kfn : ¬d+h<=b+f → ¬f<=b+d+h → False := by omega

lemma kfo : ¬d+h<=b+f+j → d+h<=b+f → False := by omega

lemma kfp : ¬d<=b+f → d+h<=b+f → False := by omega

lemma kfq : d+h<=b+f → ¬h<=b+d+f → False := by omega

lemma kfr : ¬d+h<=b+f+j → ¬f+j<=b+d+h → False := by omega

lemma kfs : ¬d+h<=b+f+j → ¬f<=b+d+h → False := by omega

lemma kft : ¬f<=b+d+h+j → ¬d+h<=b+f+j → False := by omega

lemma kfu : ¬d+h<=b+f+j → ¬j<=b+d+f+h → False := by omega

lemma kfv : d+h<=b+f+j → ¬d<=b+f+h+j → False := by omega

lemma kfw : d+h<=b+f+j → ¬h<=b+d+f+j → False := by omega

lemma kfx : ¬d+j<=b+f → ¬f<=b+d+j → False := by omega

lemma kfy : d+j<=b+f → ¬d+j<=b+f+h → False := by omega

lemma kfz : ¬f<=b+d+h+j → ¬d<=b+f → False := by omega

lemma kfA : d<=b+f → ¬d<=b+f+j → False := by omega

lemma kfB : ¬d<=b+f+j → ¬f<=b+d → False := by omega

lemma kfC : ¬f+h<=b+d+j → ¬d+j<=b+f+h → False := by omega

lemma kfD : ¬f<=b+d+h+j → ¬d+j<=b+f+h → False := by omega

lemma kfE : d+j<=b+f+h → ¬d<=b+f+h → False := by omega

lemma kfF : d+j<=b+f+h → ¬j<=b+f+h → False := by omega

lemma kfG : ¬f+h<=b+d+j → ¬d<=b+f+h → False := by omega

lemma kfH : ¬d<=b+f+h+j → ¬f+h+j<=b+d → False := by omega

lemma kfI : ¬f+h<=b+d+j → ¬d<=b+f+h+j → False := by omega

lemma kfJ : ¬h<=b → f+h<=b → False := by omega

lemma kfK : ¬f+h<=b+d+j → f+h<=b → False := by omega

lemma kfL : ¬f+h<=b+d+j → f+h<=b+j → False := by omega

lemma kfM : ¬f<=b → f+j<=b → False := by omega

lemma kfN : ¬f<=b+d+h → f<=b → False := by omega

lemma kfO : ¬f<=b+d+h+j → f<=b → False := by omega

lemma kfP : ¬f+j<=b+d+h → f+j<=b+h → False := by omega

lemma kfQ : f<=b+h → ¬f<=b+d+h → False := by omega

lemma kfR : h+j<=b → ¬j<=b → False := by omega

lemma kfS : ¬h+j<=b+d+f → h+j<=b → False := by omega

lemma kfT : ¬h<=b+j → h<=b → False := by omega

lemma kfU : h<=b → ¬h<=b+f → False := by omega

lemma kfV : ¬h<=b+d → h<=b → False := by omega

lemma kfW : j<=b → ¬j<=b+h → False := by omega

lemma kfX : j<=b → ¬j<=b+d → False := by omega

lemma kfY : j<=b+h → ¬j<=b+d+f+h → False := by omega

lemma kfZ : ¬f<=b+d+h → ¬h<=b+f → False := by omega

lemma kg0 : ¬f+h<=b+d+j → f+h+j<=b+d → False := by omega

lemma kg1 : f+h+j<=b+d → ¬f<=b+d → False := by omega

lemma kg2 : f+h+j<=b+d → ¬f+j<=b+d+h → False := by omega

lemma kg3 : ¬f<=b+d+h+j → f+h+j<=b+d → False := by omega

lemma kg4 : f+h+j<=b+d → ¬j<=b+d → False := by omega

lemma kg5 : ¬h+j<=b+d+f → f+h+j<=b+d → False := by omega

lemma kg6 : f+h+j<=b+d → ¬j<=b+d+f+h → False := by omega

lemma kg7 : ¬f+h<=b+d+j → f+h<=b+d → False := by omega

lemma kg8 : ¬h<=b+d+f → f+h<=b+d → False := by omega

lemma kg9 : ¬f+h<=b+d+j → ¬j<=b+d+f+h → False := by omega

lemma kga : ¬f<=b+d+h+j → f+h<=b+d+j → False := by omega

lemma kgb : f+h<=b+d+j → ¬h<=b+d+f+j → False := by omega

lemma kgc : ¬f+j<=b+d+h → ¬h<=b+d+f+j → False := by omega

lemma kgd : f+j<=b+d+h → ¬f<=b+d+h → False := by omega

lemma kge : ¬f<=b+d+h+j → f+j<=b+d+h → False := by omega

lemma kgf : f+j<=b+d+h → ¬j<=b+d+f+h → False := by omega

lemma kgg : ¬h<=b+d+f → ¬f<=b+d+h → False := by omega

lemma kgh : ¬f<=b+d+h+j → ¬h+j<=b+d+f → False := by omega

lemma kgi : h+j<=b+d → ¬h<=b+d+j → False := by omega

lemma kgj : ¬j<=b+d → h+j<=b+d → False := by omega

lemma kgk : h+j<=b+d+f → ¬h<=b+d+f → False := by omega

lemma kgl : h+j<=b+d+f → ¬h<=b+d+f+j → False := by omega

lemma kgm : h+j<=b+d+f → ¬j<=b+d+f → False := by omega

lemma kgn : h+j<=b+d+f → ¬j<=b+d+f+h → False := by omega

lemma kgo (z : Gap a b c d e f g h i j) : ¬f<=b+d+h+j → ¬e<=a+c+g → False := fun x0 x1 =>
  have w0 := keS x0
  have w1 := fun r5 => k2u z (kge x0) r5 w0 (k9s x1)
  have w2 := Y (kft x0)
  have w3 := k9m x1
  have w4 := Y (fun rb => k16 z w2 w0 w3 rb (Y (fun ra => k9v ra w1)) (k14 z w3 x0))
  have w5 := Y (k8M x1)
  have w6 := Y (kgh x0)
  have w7 := fun rm => k2n z w5 (kg3 x0) w6 rm (Y (k2l z w6 w1)) (fun ri => k9p ri w1)
  k17 z (keL x0) w4 (Y (k9I w4 (Y (k18 z w2 (Y (kfz x0)) w3 (keA x0) (fun re => k8k re w1))))) (Y (k8V w1)) w7 (k30 w7 (fun rq => k2o z (kga x0) w6 w5 (Y (k3Z x1)) rq (Y (k4B w1))))

lemma kgp (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → e+g<=a+c+i → c+g<=a+e+i → h+j<=b+d+f → j<=d+f → ¬f+h+j<=b+d → d+h+j<=b+f → e<=c+g+i → e+g<=c+i → ¬i<=g → ¬f+h<=b+d+j → ¬e+g+i<=a+c → j<=h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  k2v z x3 (ku z x6 x7 (Y (k71 x0)) x5) x4 x2 x1 x11 (Y (k2R x9)) (fun r5 => kgi r5 (kx z x10 x12 x9 x2 x8 (Y (k7r x0))))

lemma kgq (z : Gap a b c d e f g h i j) : j<=h → d+h<=b+f+j → ¬f+h<=b+d+j → h+j<=b+d+f → ¬f+h+j<=b+d → ¬i<=g → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k7J (Y (fun r1 => k2p z x1 x2 x0 r1 x6)) (fun r2 => k2t z x3 x6 x5 r2 x4)

lemma kgr (z : Gap a b c d e f g h i j) : d<=b → ¬f<=b → e+g<=a+c+i → h+j<=b+d+f → j<=d+f → ¬f+h+j<=b+d → d+h+j<=b+f → ¬i<=g → ¬f+h<=b+d+j → d+h<=b+f+j → ¬d+f+j<=b+h → ¬c+i<=a+g → ¬d+f<=b+h+j → j<=h → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
  have w0 := kgq z x13 x9 x8 x3 x5 x7
  have w1 := fun r3 => k23 z x9 x8 w0 (fun r2 => k2Y r2 x7 w0) r3 x13
  have w2 := fun r8 => k17 z x10 x0 (Y (k9I x0 x13)) r8 x7 x11
  have w3 := Y (fun rb => kgp z w1 x2 (Y (fun r6 => k5Q r6 (kv z x8 x6 (Y (k2I x7))))) x3 x4 x5 x6 (Y (k67 w2)) (Y (k4Z w2)) x7 x8 rb x13)
  have w4 := km z x12 x1 x14 w3 w1
  k6d w4 w1 (Y (fun rd => k6e w3 rd w4))

lemma kgs (z : Gap a b c d e f g h i j) : ¬i<=g → ¬f+j<=b+d+h → ¬f<=b → e+i<=a+c+g → ¬c+i<=a+g → d+j<=b+f+h → ¬d+f+j<=b+h → ¬d+f<=b+h+j → d+h<=b+f+j → ¬d+f<=b → ¬d+f+h<=b+j → h+j<=b+d+f → j<=d+f → ¬f+h+j<=b+d → d+h+j<=b+f → ¬f+h<=b+d+j → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 =>
  have w0 := fun r3 => kgr z x16 x2 (Y (fun r2 => k37 x0 r2 (Y (fun r1 => k38 x0 r1 x3)))) x11 x12 x13 x14 x0 x15 x8 x6 x4 x7 r3 x1
  have w1 := Y (fun r5 => k26 z x10 x1 r5 w0 x3)
  have w2 := Y (kq z x6 x9 w1 w0 (Y (kf4 x16)))
  have w3 := fun r9 => ks z w2 x5 r9 (fun r8 => k17 z x6 x16 r8 (Y (fun r7 => k8G r7 w2)) x0 x4)
  km z x7 x2 x1 w1 (fun re => k6z (Y (k6T (k5L w3 (k8m x4)) w1)) re (k5N x4 w3)) (Y (k6e w1 (k5M w3 (k8t x4))))

lemma kgt (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬f+j<=b+d+h → ¬d+f<=b+h+j → ¬f<=b → e+i<=a+c+g → ¬e<=a+g → False := fun x0 x1 x2 x3 x4 x5 =>
  k6z (Y (k6W x5 x4)) (Y (fun r4 => km z x2 x3 x1 x0 r4 (Y (k6e x0 (fun r2 => k97 r2 x5))))) x5

lemma kgu (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬d+f<=b+h+j → ¬f+j<=b+d+h → ¬f<=b → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := km z x1 x3 x2 x0 x4
  k6e x0 (k6d w0 x4) w0

lemma kgv (z : Gap a b c d e f g h i j) : e<=c+i → d+j<=b+f+h → ¬d+f+j<=b+h → d<=b+f → ¬d+f<=b → e+g+i<=a+c → ¬j<=h → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  ks z (Y (kq z x2 x4 x5 x6 x3)) x1 x0 (fun r2 => ka2 x7 r2 x6)

lemma kgw (z : Gap a b c d e f g h i j) : ¬i<=g → d+h<=b+f+j → ¬f+h<=b+d+j → h+j<=b+d+f → ¬f+h+j<=b+d → d+j<=b+f+h → ¬d+f+j<=b+h → d<=b+f → ¬d+f<=b → ¬d<=b → ¬d+f<=b+h+j → ¬f+j<=b+d+h → ¬f<=b → ¬c+i<=a+g → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 =>
  have w0 := Y (fun r4 => kgv z (Y (fun r3 => k5N x13 r3 (Y (kgt z x14 x11 x10 x12 (Y (k9l x14)))))) x5 x6 x7 x8 x14 r4 x9)
  have w1 := kgq z w0 x1 x2 x3 x4 x0
  k2Y (Y (fun r7 => k23 z x1 x2 w1 r7 (Y (kgu z x14 x10 x11 x12)) w0)) x0 w1

lemma kgx (z : Gap a b c d e f g h i j) : ¬c+i<=a+g → ¬f<=b+d+h+j → ¬i<=g → False := fun x0 x1 x2 =>
  have w0 := keu x1
  have w1 := kge x1
  have w2 := Y (kft x1)
  have w3 := kga x1
  have w4 := Y (kgh x1)
  have w5 := kg3 x1
  have w6 := Y (kfD x1)
  have w7 := keL x1
  have w8 := keA x1
  have w9 := kfO x1
  have w10 := keS x1
  have w11 := Y (k2u z w1 (Y (k9u (Y (kgo z x1)))) w10)
  have w12 := kgs z x2 w1 w9 w11 x0 w6 w7 w10 w2 w8 w0 w4 (Y (kdS x1)) w5 (Y (kfc x1)) w3
  have w13 := kgw z x2 w2 w3 w4 w5 w6 w7 (Y (kfz x1)) w8 w12 w10 w1 w9 x0
  have w14 := Y (fun rk => k26 z w0 w1 w13 rk w11)
  have w15 := kgq z w14 w2 w3 w4 w5 x2
  k2Y (Y (fun rp => k23 z w2 w3 w15 rp (Y (fun ro => k8g ro (fun rn => k16 z w2 w10 w13 w12 rn (k14 z w13 x1)))) w14)) x2 w15

lemma kgy (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬c+e+i<=a+g → i<=g → g<=c+i → ¬c+e+g<=a+i → ¬f<=b+d+h+j → ¬e+g+i<=a+c → ¬e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := keS x5
  have w1 := kg3 x5
  have w2 := kge x5
  have w3 := Y (k2u z w2 (Y (k9u (Y (kgo z x5)))) w0)
  have w4 := Y (fun r9 => k26 z (keu x5) w2 x6 r9 w3)
  have w5 := kga x5
  have w6 := Y (fun rc => k28 z w4 w5 w3 rc (keL x5))
  have w7 := ku z (Y (kfc x5)) (Y (k6b (k14 z x6 x5) (Y (k2S x2 w6)))) (Y (k71 (fun rh => k23 z (Y (kft x5)) w5 x4 (fun rg => k2L rg x2 x1) rh w4))) w1
  kdx w7 (Y (k2v z (Y (kgh x5)) w7 (Y (kdS x5)) x0 w6 x6 (Y (k5F w6 x7)))) (ko z w0 (kfO x5) w1 x1 w6 x4 x3 x2)

lemma kgz (z : Gap a b c d e f g h i j) : ¬f<=b+d+h+j → ¬c+i<=a+g → False := fun x0 x1 =>
  have w0 := Y (kgx z x1 x0)
  have w1 := kv z (kga x0) (Y (kfc x0)) (Y (k7k x1))
  have w2 := fun r6 => k2F w0 r6 w1
  have w3 := fun r8 => k5x (k2N x1 w0) r8 w2
  have w4 := fun ra => k88 ra x1
  have w5 := Y (fun re => kgy z (Y (fun r9 => k5Q r9 w1)) w4 w0 (Y (k6q x1)) (fun rd => k2K (fun rc => k2L rc w0 w4) rd w0) x0 re w2)
  have w6 := Y (k6e w5 w3)
  k6c (Y (fun rj => km z (keS x0) (kfO x0) (kge x0) w5 rj w6)) w3 w6

lemma kgA : c+g<=a+e+i → e+g<=a+c+i → ¬g<=a+i → False := fun x0 x1 x2 =>
  k5F x1 (fun r1 => k5j x0 r1 x2) x2

lemma kgB (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → h+j<=b+d+f → i<=g → d+h+j<=b+f → ¬f+h<=b+d+j → c+g<=a+e+i → g<=a+i → c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := fun r2 => k2o z x4 x1 x5 r2 x7 (Y (k2V x2))
  k7n (fun r6 => k24 z x1 x2 (Y (k44 x7 w0)) r6 x0) x6 (fun r4 => kv z x4 x3 r4 (Y (k3S w0)))

lemma kgC (z : Gap a b c d e f g h i j) : i<=g → ¬f+h+j<=b+d → h+j<=b+d+f → c+e<=a+g+i → d+h+j<=b+f → ¬f+h<=b+d+j → e+g<=a+c+i → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k8D x7)
  have w1 := kgB z x1 x2 x0 x4 x5 w0 (Y (kgA w0 x6))
  k3h w1 (k3a x3 w1) x7

lemma kgD (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → h+j<=b+d+f → d+h<=b+f+j → c+e<=a+g+i → ¬f+h<=b+d+j → ¬f+h+j<=b+d → ¬d+f+j<=b+h → d<=b+f → ¬d+f<=b → e+g+i<=a+c → d+h+j<=b+f → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (fun r4 => k23 z x2 x4 x0 r4 x3 (Y (fun r3 => kq z x6 x8 x9 r3 x7 (kgC z x11 x5 x1 x3 x10 x4 (Y (k9i x9))))))
  k2L w0 x11 (fun r5 => k24 z x1 x11 r5 w0 x5)

lemma kgE (z : Gap a b c d e f g h i j) : c+e<=a+g+i → ¬f+h<=b+d+j → c+i<=a+g → d+h<=b+f+j → h+j<=b+d+f → ¬f+h+j<=b+d → ¬d+f+j<=b+h → d<=b+f → ¬d+f<=b → e+g+i<=a+c → d+h+j<=b+f → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := kgD z x11 x4 x3 x0 x1 x5 x6 x7 x8 x9 x10
  have w1 := Y (k2D w0)
  have w2 := Y (fun r3 => k30 w0 r3 x2)
  k2o z x1 x4 (Y (k3W w2 w1)) w1 w2 (Y (k4D w2 x11))

lemma kgF (z : Gap a b c d e f g h i j) : c+e+g<=a+i → h+j<=b+d+f → ¬f+h<=b+d+j → ¬f+h+j<=b+d → c+i<=a+g → ¬i<=g → False := fun x0 x1 x2 x3 x4 x5 =>
  k4E (k2o z x2 x1 (Y (k7S x0)) (Y (k2D x5)) (Y (fun r2 => k30 x5 r2 x4))) (fun r5 => k2t z x1 x0 x5 r5 x3) x4

lemma kgG (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → h+j<=b+d+f → d+h+j<=b+f → ¬f+h<=b+d+j → c+i<=a+g → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (kgF z x5 x1 x3 x0 x4)
  k2M (kgB z x0 x1 w0 x2 x3 (Y (k7S x5)) (Y (k7V x5))) w0 (Y (k7Q x5))

lemma kgH (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → c+i<=a+g → d+h<=b+f+j → h+j<=b+d+f → ¬f+h+j<=b+d → ¬d+f+j<=b+h → d<=b+f → ¬d+f<=b → d+h+j<=b+f → ¬d+f<=b+h+j → ¬f+j<=b+d+h → ¬f<=b → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  kgG z x4 x3 x8 x0 x1 (Y (kgE z (Y (kgu z x12 x9 x10 x11)) x0 x1 x2 x3 x4 x5 x6 x7 x12 x8))

lemma kgI (z : Gap a b c d e f g h i j) : i<=g → ¬f<=b+d+h+j → c+g<=a+e+i → False := fun x0 x1 x2 =>
  have w0 := kga x1
  have w1 := Y (kgz z x1)
  have w2 := Y (kgh x1)
  have w3 := kg3 x1
  have w4 := keL x1
  have w5 := Y (kfc x1)
  have w6 := keS x1
  have w7 := kge x1
  have w8 := kgH z w0 w1 (Y (kft x1)) w2 w3 w4 (Y (kfz x1)) (keA x1) w5 w6 w7 (kfO x1)
  have w9 := Y (k2u z w7 (Y (k9u (Y (kgo z x1)))) w6)
  have w10 := Y (kgA x2 (Y (fun rj => k28 z (Y (fun ri => k26 z (keu x1) w7 w8 ri w9)) w0 w9 rj w4)))
  have w11 := kgB z w3 w2 x0 w5 w0 x2 w10
  k2F x0 (Y (kgy z x2 (k3V w11 (Y (k46 x2 w11))) x0 (Y (k6w w11 w10)) (kgG z w3 w2 w5 w0 w1) x1 w8)) (kv z w0 w5 (Y (k7o w11 (Y (k8P x2)))))

lemma kgJ (z : Gap a b c d e f g h i j) : ¬f<=b+d+h+j → i<=g → False := fun x0 x1 =>
  have w0 := kg3 x0
  have w1 := Y (kgh x0)
  have w2 := Y (kft x0)
  have w3 := kge x0
  have w4 := kga x0
  have w5 := Y (kfc x0)
  have w6 := kgI z x1 x0
  have w7 := Y (fun rh => k26 z (keu x0) w3 (kgH z w4 (Y (kgz z x0)) w2 w1 w0 (keL x0) (Y (kfz x0)) (keA x0) w5 (keS x0) w3 (kfO x0)) rh (Y (fun rg => k8L rg w6)))
  have w8 := fun rj => kv z w4 w5 rj (Y (k5Q w6))
  k24 z w1 x1 (Y (k7i w8)) (Y (fun rm => k23 z w2 w4 (fun rl => k7S rl w6) rm (Y (k7j w8)) w7)) w0

lemma kgK (z : Gap a b c d e f g h i j) : ¬f<=b+d+h+j → False := fun x0 =>
  have w0 := kgJ z x0
  have w1 := Y (k2D w0)
  have w2 := Y (kgz z x0)
  have w3 := Y (fun r4 => k30 w0 r4 w2)
  have w4 := Y (kgh x0)
  have w5 := kga x0
  k3W w3 w1 (fun rb => k2o z w5 w4 rb w1 w3 (Y (k4D w3 (kgG z (kg3 x0) w4 (Y (kfc x0)) w5 w2))))

lemma kgL (z : Gap a b c d e f g h i j) : h+j<=b+d+f → c+g<=a+e+i → ¬f+h<=b+d+j → g<=e+i → ¬c+e+g<=a+i → c<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  k4D x5 x4 (k2o z x2 x0 x1 x3 x5)

lemma kgM (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → ¬f+h<=b+d+j → d<=b+f → ¬c+e+g<=a+i → d+h<=b+f+j → ¬i<=g → ¬c+i<=a+e+g → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := fun r1 => k2Y r1 x5 x3
  have w1 := k23 z x4 x1 x3 w0 x7
  have w2 := ket x1
  have w3 := k9Z w1 w2
  have w4 := ka0 w3 w1
  have w5 := ka8 w1 (ka7 w1 x1)
  k2w z (Y (fun re => k2u z w5 (Y (k8k x7)) re (k26 z w2 w5 (fun rc => kq z w4 w3 rc w1 x2 x0) w1))) (k2Z w0 x5) x7 w5 (Y (fun r8 => kaK r8 w4 (Y (kp z x4 x2 w4 (Y (kfC x1)) x6 x3 x5))))

lemma kgN (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → e<=c+g+i → e+g<=a+c+i → h+j<=b+d+f → e+g<=c+i → d+h+j<=b+f → ¬i<=g → ¬f+h<=b+d+j → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := kg0 x7
  have w1 := ku z x5 x1 (Y (k71 x0)) w0
  have w2 := kgp z x0 x2 (Y (fun r4 => k5Q r4 (kv z x7 x5 (Y (fun r2 => k7j r2 x0))))) x3 (Y (kdW w1 x3)) w0 x5 x1 x4 x6 x7 x8
  k18 z (Y (fun ra => kfe ra x5)) (Y (kfg x5)) x8 (kao (Y (k9U w2 (Y (kbn w1 (Y (kfj x5)))))) (keU w1)) x0 w2

lemma kgO (z : Gap a b c d e f g h i j) : ¬g+i<=e → e+g+i<=a+c → h+j<=b+d+f → h<=d+f → ¬c+e+g<=a+i → d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 =>
  k3i x0 (k12 z x1 x2 x4 x5) (Y (kS z x1 x3 x5 x2))

lemma kgP (z : Gap a b c d e f g h i j) : d+h+j<=b+f → ¬c+e+g<=a+i → ¬f+h<=b+d+j → h+j<=b+d+f → ¬i<=e+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := k3f x4
  have w1 := fun r2 => k4D r2 x1 x4
  have w2 := k3h w1 w0
  have w3 := Y (kfg x0)
  have w4 := Y (fun r5 => kfe r5 x0)
  have w5 := fun r6 => k2V r6 x4
  have w6 := fun r7 => k4F w1 r7 x4
  have w7 := kgM z w2 x2 w3 x1 w4 w5 w6
  have w8 := Y (k4r x4)
  have w9 := Y (k4A x4)
  have w10 := Y (kgN z w7 w8 w9 x3 (Y (fun rb => k4p rb x4)) x0 w5 x2)
  have w11 := kg0 x2
  have w12 := Y (k71 w7)
  have w13 := ku z x0 w8 w12 w11
  have w14 := kC z w10 w6 (kek x2)
  have w15 := fun rn => keC rn w14
  have w16 := Y (kp z w4 w3 w15 (Y (kfh x0)) w6 x1 w5)
  have w17 := Y (kgr z (Y (fun rr => keX rr w16)) (kax (Y (fun rs => kaK rs w15 w16)) w13) w9 x3 (Y (kdW w13 x3)) w11 x0 w5 x2 w4 w15 (k30 w5 w1) (kgO z w0 w10 x3 (Y (kdF w14)) x1) (Y (fun ro => kq z w15 (kew w14) w10 ro w3 w2)))
  have w18 := kv z x2 x0 (Y (k4s x4))
  have w19 := fun rE => kG z (Y (k9l w10)) (fun ri => kch w13 ri (Y (kfd x0))) (kg7 x2) (Y (kgd w17)) rE (Y (k9n w10)) (k5V w18 w1)
  k3E w19 (fun rF => k3D w19 rF w18) w12

lemma kgQ : c+g<=a+e+i → ¬c+e<=a+g+i → ¬g<=e → False := fun x0 x1 x2 =>
  k3J (k3H x2 x1) x2 x0

lemma kgR : ¬f+h<=b+d+j → d+h<=b+f+j → f<=d → False := fun x0 x1 x2 =>
  kcp x0 x2 (Y (kci x2 x1))

lemma kgS (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬f<=d → g<=e → ¬e+i<=a+g → ¬f+h<=b+d → e+g+i<=a+c → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := fun r3 => kG z (Y (k9l x5)) x1 x4 r3 x2 (Y (k9n x5)) x3
  kgu z x5 x6 (fun r4 => kgd r4 w0) (kfN w0) x0

lemma kgT (z : Gap a b c d e f g h i j) : ¬c+g+i<=a → d+h+j<=b+f → ¬e+g+i<=a+c → ¬d+f<=b+h+j → ¬d<=b → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k16 z (Y (fun r1 => kfe r1 x1)) x3 x2 x4 x5)
  k5A (fun r3 => k5o r3 x2 w0) (k1a z x0 (Y (kag x4 x1)) (Y (kgK z)) x1) w0

lemma kgU (z : Gap a b c d e f g h i j) : d<=b → ¬d+f<=b+h+j → h+j<=b+d+f → d+h+j<=b+f → ¬f+h<=b+d+j → ¬c<=a → ¬c+e+i<=a+g → ¬c+e+g<=a+i → ¬h<=b → c+g<=a+e+i → ¬e+g+i<=a+c → j<=h → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  have w0 := kax (Y (fun r2 => kaM (Y (kf3 x0)) r2 x1)) x8
  have w1 := keJ x12
  have w2 := Y (fun rb => k28 z x11 x4 (Y (k2u z x12 (Y (k8C (k1a z (k8l x5) (Y (fun r6 => kaf x0 r6 x1)) (Y (kgK z)) x3))) x1)) rb w1)
  have w3 := Y (kdQ x1)
  have w4 := fun rd => kg2 rd x12
  have w5 := Y (kgA x9 w2)
  have w6 := fun ri => ko z x1 w0 w4 x6 w2 x7 (Y (k6w x5 w5)) ri (Y (kdx x8 (Y (k2v z x2 x8 w3 x9 w2 x10 w5))))
  kgr z x0 w0 w2 x2 w3 w4 x3 w6 x4 (Y (fun rj => kfr rj x12)) w1 (k30 w6 x5) x1 x11 x12

lemma kgV (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬e+g+i<=a+c → h+j<=b+d+f → d+h+j<=b+f → ¬f+h<=b+d+j → d<=b → d+j<=b+h → ¬d+f+j<=b+h → ¬c<=a → ¬i<=g → e<=c+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := fun r2 => k17 z x7 x5 x6 r2 x9 (k30 x9 x8)
  have w1 := kg0 x4
  have w2 := ku z x3 x10 (Y (k71 x0)) w1
  kgp z x0 (Y (k8U w0)) (Y (fun r6 => k5Q r6 (kv z x4 x3 (Y (k2I x9))))) x2 (Y (kdW w2 x2)) w1 x3 x10 (Y (k4Z w0)) x9 x4 x1 (Y (ka5 w2 (Y (fun rh => kf1 rh (Y (kp z (Y (fun rc => kfe rc x3)) (Y (kfg x3)) x7 (Y (kfh x3)) w0 (k7P x0) x9))))))

lemma kgW (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → c+g<=a+e+i → h+j<=b+d+f → ¬f+h<=b+d+j → ¬c+e+g<=a+i → d+h+j<=b+f → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r1 => kfe r1 x5)
  have w1 := kgR x3 w0
  have w2 := Y (kgQ x1 x0)
  have w3 := kv z x3 x5 (Y (fun r4 => k7j r4 x0))
  have w4 := fun r8 => k2o z x3 x2 x1 (Y (k3C w2)) r8 (Y (kgP z x5 x4 x3 x2))
  have w5 := kg7 x3
  have w6 := fun rb => kgS z x0 w1 w2 (k5V w3 w4) w5 rb x6
  have w7 := k8l w4
  have w8 := Y (fun re => kgT z w7 x5 w6 x6 re (Y (k8g x0)))
  have w9 := Y (k65 (k1a z w7 (Y (fun rf => kaf w8 rf x6)) (Y (kgK z)) x5))
  have w10 := Y (k18 z w0 (Y (kfg x5)) w6 (kex x6) x0)
  have w11 := Y (fun ro => kgV z x0 w6 x2 x5 x3 w8 (Y (k9I w8 w10)) (fun rn => keD rn x6) w4 ro w9)
  have w12 := kg0 x3
  have w13 := Y (kgU z w8 x6 x2 x5 x3 w4 (k87 x0) x4 (ku z x5 w9 (Y (k71 x0)) w12) x1 w6 w10)
  have w14 := Y (k2n z x1 w12 x2 w11 (Y (kaD (Y (kaL w8 (fun rw => keO rw x6))) w13)))
  k5F w14 (fun rp => k2F w11 rp w3) (fun rA => kr z w0 w1 w5 w14 (Y (kgd w13)) rA x4 w11)

lemma kgX (z : Gap a b c d e f g h i j) : ¬j<=h → ¬e+g+i<=a+c → ¬f+h<=b+d+j → e<=a+c+g+i → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 =>
  have w0 := ka8 x0 (ka7 x0 x2)
  k26 z (fun r1 => ken r1 x4) w0 x1 x0 (Y (k2u z w0 x3 x4))

lemma kgY (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬f+h<=b+d+j → ¬c+e+g<=a+i → c+e<=a → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k2Y x3 r1 x2)
  k2L x3 w0 (fun r3 => k24 z x0 w0 r3 x3 (kg0 x1))

lemma kgZ (z : Gap a b c d e f g h i j) : i<=g → h+j<=b+d+f → ¬f+h<=b+d+j → ¬c+e+g<=a+i → c+g<=a+e+i → ¬e+g+i<=a+c → d+h+j<=b+f → c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := fun r3 => kgL z x1 x4 x2 r3 x3 x7
  have w1 := kg0 x2
  have w2 := fun rd => k2n z x4 w1 x1 x0 rd (fun rc => kgA x4 rc (fun rb => kgB z w1 x1 x0 x6 x2 x4 rb x7))
  k26 z (ket x2) (kd2 (fun rf => kfX rf w2) (kcW (Y (kfj x6)) w2)) x5 (k23 z (Y (fun r1 => kfe r1 x6)) x2 x3 (kgY z x1 x2 x3) (Y (k8f (Y (k45 (Y (fun r4 => k8v r4 x7)) w0))))) (Y (fun rh => k3Y rh w0))

lemma kh0 (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → ¬f+j<=b+d+h → d<=b+f → d+h<=b+f+j → ¬e+g+i<=a+c → e<=a+c+g+i → ¬f+h<=b+d+j → ¬j<=h → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  kdf (Y (k9C x7)) (kfL x6) (Y (fun r4 => k18 z x3 x2 x4 r4 (fun r3 => k2w z (Y (kgX z x7 x4 x6 x5)) x0 r3 x1 x8) x7))

lemma kh1 (z : Gap a b c d e f g h i j) : i<=g → ¬f+h<=b+d+j → ¬c+e+i<=a+g → ¬e+g+i<=a+c → h+j<=b+d+f → c+g<=a+e+i → d+h+j<=b+f → ¬e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := fun r2 => k2n z x5 (kg0 x1) x4 x0 r2 x7
  have w1 := Y (fun r3 => kaV x4 r3 w0)
  have w2 := fun r4 => kaD w1 r4 w0
  have w3 := Y (k8C (fun r8 => k1e z (Y (kgK z)) x6 r8 x7))
  have w4 := Y (fun ra => kh0 z x2 w2 (Y (kfg x6)) (Y (fun r6 => kfe r6 x6)) x3 w3 x1 ra w1)
  have w5 := fun re => k28 z w4 x1 re x7 (fun rd => kap rd (kf2 w0) w1)
  k2T x0 w5 (Y (fun rf => k2q z w2 (Y (ka9 w4)) w5 rf w3))

lemma kh2 (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → d+h+j<=b+f → c+g<=a+e+i → ¬f+h<=b+d+j → ¬c+e+g<=a+i → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r1 => kfe r1 x2)
  have w1 := kgZ z x6 x1 x4 x5 x3 x0 x2
  have w2 := k3V w1 (Y (k46 x3 w1))
  have w3 := Y (kh1 z x6 x4 w2 x0 x1 x3 x2)
  have w4 := fun r9 => kr z w0 (kgR x4 w0) (kg7 x4) w3 r9 (Y (kgA x3 w3)) x5 x6
  have w5 := Y (kaE w4)
  have w6 := fun rg => k23 z w0 x4 x5 (kgY z x1 x4 x5) rg (Y (fun re => kh0 z w2 (fun rb => kgd rb w4) (Y (kfg x2)) w0 x0 (Y (k9p w3)) x4 re w5))
  have w7 := Y (kgW z w6 x3 x1 x4 x5 x2)
  have w8 := Y (k1b z (Y (k8g w6)) w7 x2 w5)
  have w9 := fun rr => k1f z x0 w0 w7 x1 (Y (fun rq => kar w7 rq w5)) rr (k2Q x6 (k5U (kv z x4 x2 (Y (k7o w1 (Y (k8P x3))))) (k8p w1))) w8
  k6Q w9 (Y (fun rt => k6X w9 rt w8)) (k2M w1 x6)

lemma kh3 (z : Gap a b c d e f g h i j) : j<=d+f → ¬e+g+i<=a+c → e+g<=a+c+i → g<=a+i → h+j<=b+d+f → c+g<=a+e+i → j<=d+h → ¬j<=b+d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k2v z x4 (kdA x6 x7) x0 x5 x2 x1 x3 (kgj x7)

lemma kh4 (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → h+j<=b+d+f → ¬i<=g → d+h+j<=b+f → ¬f+h<=b+d+j → ¬c+e<=a+g+i → ¬e+g+i<=a+c → ¬c<=a → j<=h → d+f<=b+h+j → h+j<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (fun r1 => kac x9 r1 x10)
  k65 (k1a z (k8l x7) x10 (Y (kgK z)) x3) (kgV z x5 x6 x1 x3 x4 w0 (Y (k9I w0 x8)) x0 x7 x2)

lemma kh5 (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → h+j<=b+d+f → ¬i<=g → d+h+j<=b+f → ¬f+h<=b+d+j → ¬e+g+i<=a+c → ¬c<=a → j<=h → d+f<=b+h+j → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (fun r2 => kag r2 x3 (kh4 z x9 x1 x2 x3 x4 x0 x5 x6 x7 x8))
  have w1 := Y (k9I w0 x7)
  k67 (fun r6 => k17 z x9 w0 w1 r6 x2 (k30 x2 x6)) (kgV z x0 x5 x1 x3 x4 w0 w1 x9 x6 x2)

lemma kh6 (z : Gap a b c d e f g h i j) : d+f<=b+h+j → d+h<=b+f+j → h+j<=b+d+f → ¬c+e<=a+g+i → ¬c<=a → d<=b → ¬e+g+i<=a+c → ¬d+f+h<=b → d+f<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := k1S z x3 x4 x5 x1 x8 x7
  k4J (k4L x6) (Y (fun r7 => k1f z x6 x1 x0 x2 (Y (kf3 x5)) (Y (k6E w0)) r7 (Y (k8B w0)))) (k8y w0)

lemma kh7 (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → d+h+j<=b+f → ¬f+h<=b+d+j → c+g<=a+e+i → ¬c+e+g<=a+i → j<=h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r1 => kfe r1 x2)
  have w1 := fun r3 => k23 z w0 x3 x5 (kgY z x1 x3 x5) r3 x6
  have w2 := Y (kgW z w1 x4 x1 x3 x5 x2)
  have w3 := kh2 z x0 x1 x2 x4 x3 x5
  have w4 := fun r9 => k2o z x3 x1 x4 (Y (k2D w3)) r9 (Y (kgP z x2 x5 x3 x1))
  have w5 := fun rc => kh6 z w2 w0 x1 w1 w4 rc x0 (kek x3) (Y (keC (Y (kh5 z w1 x1 w3 x2 x3 x0 w4 x6 w2))))
  kag w5 x2 (kac w2 w5)

lemma kh8 (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → h+j<=b+d+f → ¬c+e+g<=a+i → ¬e+g+i<=a+c → d+h+j<=b+f → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := kh7 z x4 x2 x5 x1 x0 x3
  have w1 := Y (kfg x5)
  have w2 := Y (fun r8 => kfe r8 x5)
  have w3 := k9Z w0 (ket x1)
  have w4 := kh0 z (k2Z (kgY z x2 x1 x3) (kh2 z x4 x2 x5 x0 x1 x3)) (ka8 w0 (ka7 w0 x1)) w1 w2 x4 (Y (k8k (Y (fun rb => k18 z w2 w1 x4 w3 rb w0)))) x1 w0
  kaN w4 x5 (kaK w4 (ka0 w3 w0))

lemma kh9 (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬c<=a → d+h<=b+f+j → ¬c+e<=a → ¬f+h<=b+d+j → ¬c+e+g<=a+i → c+e<=a+g+i → d<=b+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := k23 z x2 x4 x5 x3 x6
  have w1 := k9Z w0 (ket x4)
  kq z (ka0 w1 w0) w1 x0 w0 x7 (k3h x1 (k3a x6 x1))

lemma kha (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬c+e+g<=a+i → h+j<=b+d+f → c+g<=a+e+i → d+h+j<=b+f → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r1 => kh8 z x3 x0 x2 x1 r1 x4)
  have w1 := kgY z x2 x0 x1
  have w2 := kv z x0 x4 (Y (k7n w1 (Y (kgA x3 (Y (k9i w0))))))
  have w3 := Y (fun r8 => kfe r8 x4)
  have w4 := fun rd => k2o z x0 x2 x3 (Y (fun rb => k3S rb w2)) rd (Y (kgP z x4 x1 x0 x2))
  have w5 := fun re => kh9 z w0 w4 w3 w1 x0 x1 re (Y (kfg x4))
  have w6 := Y (kgS z w5 (kgR x0 w3) (Y (kgQ x3 w5)) (k5V w2 w4) (kg7 x0) w0)
  k6U (fun rk => k1h z w0 w3 (Y (kfk x4)) x2 w6 rk (k4I w2)) (k12 z w0 x2 x1 w6) (Y (k9j w0))

lemma khb (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬f+h<=b+d+j → d+h+j<=b+f → False := fun x0 x1 x2 =>
  have w0 := Y (kfl x2)
  have w1 := fun r4 => kha z x1 x0 w0 r4 x2
  have w2 := k23 z (Y (fun r1 => kfe r1 x2)) x1 x0 (kgY z w0 x1 x0) (Y (k7j (fun r6 => kv z x1 x2 r6 (Y (k5Q w1)))))
  have w3 := ket x1
  have w4 := k9Z w2 w3
  k26 z w3 (ka8 w2 (ka7 w2 x1)) (fun rg => kq z (ka0 w4 w2) w4 rg w2 (Y (kfg x2)) (fun rf => k8D rf w1)) w2 (Y (fun rh => k8L rh w1))

lemma khc (z : Gap a b c d e f g h i j) : d+h<=b+f+j → c+e<=a+g+i → e+g+i<=a+c → ¬f+h<=b+d+j → ¬c+e+g<=a+i → h+j<=b+d+f → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kcj (kgR x3 x0) (kh9 z x2 (fun r4 => kM z x5 (kha z x3 x4 x5 (Y (k8D x6))) x4 r4 x6) x0 (kgY z x5 x3 x4) x3 x4 x1)

lemma khd (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → e+g+i<=a+c → ¬c+g+i<=a+e → d<=b+f → ¬j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := k9Z x4 x0
  kq z (ka0 w0 x4) w0 x1 x4 x3 x2

lemma khe (z : Gap a b c d e f g h i j) : c+e<=a → h+j<=b+d+f → ¬c+e+g<=a+i → ¬f+h+j<=b+d → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k2Y x0 r1 x2)
  k2L x0 w0 (fun r2 => k24 z x1 w0 r2 x0 x3)

lemma khf (z : Gap a b c d e f g h i j) : c+e<=a+g+i → d<=b+f → e+g+i<=a+c → ¬f+h<=b+d+j → ¬c+e+g<=a+i → h+j<=b+d+f → d+h<=b+f+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  khd z (ket x3) x2 (khc z x6 x0 x2 x3 x4 x5) x1 (k23 z x6 x3 x4 (kgY z x5 x3 x4) x0)

lemma khg : c+e<=a+g+i → e+g+i<=a+c → ¬e<=a → False := fun x0 x1 x2 =>
  k6e x1 x2 (k6c x0 x2)

lemma khh (z : Gap a b c d e f g h i j) : c<=a → c+g<=a+e+i → ¬d+f+j<=b+h → f+j<=b+d+h → h+j<=b+d+f → ¬f+h<=b+d+j → i<=e+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := fun r1 => k2o z x5 x4 x1 r1 x0 x6
  k3C (Y (k2e z x3 x1 (Y (k44 x0 w0)) x2)) w0

lemma khi : ¬d+h+j<=b+f → ¬d+f<=b+h+j → d<=b → False := fun x0 x1 x2 =>
  kaf x2 (kad x2 x0) x1

lemma khj : ¬f+h<=b+d+j → ¬d+h<=b+f+j → h<=b+j → False := fun x0 x1 x2 =>
  kcx (fun r1 => kcp x0 r1 x2) x1 x2

lemma khk (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬d+h<=b+f+j → ¬f+h<=b+d+j → ¬d+f+j<=b+h → c+e<=a+g+i → ¬d<=b → g<=c+e+i → d<=b+f+j → e+i<=a+c+g → i<=a+c → g+i<=a+c+e → e<=a+g → ¬c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  have w0 := Y (fun r4 => kA z x1 x5 (Y (k61 x12 x11)) x10 x8 x0 x9 r4 x7)
  have w1 := Y (fun r6 => k2f z x3 x5 x1 x4 r6 (Y (k5d w0)) x6)
  k21 z x0 w1 x1 x2 (Y (fun r2 => k69 (k8s x12) r2 x11)) (Y (k3o w1 (Y (fun r7 => k5f r7 w0)))) (khj x2 x1)

lemma khl (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → h+j<=b+d+f → ¬f+h<=b+d+j → ¬c+e+g<=a+i → ¬d+h<=b+f+j → c+e<=a+g+i → ¬d<=b → d<=b+f+j → e+i<=a+c+g → i<=a+c → g+i<=a+c+e → e<=a+g → e+g<=a+c+i → c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  have w0 := Y (khk z x13 x4 x2 x0 x5 x6 (Y (k7n (kgY z x1 x2 x3) (Y (kgA x13 x12)))) x7 x8 x9 x10 x11)
  khh z w0 x13 x0 (Y (kfr x4)) x1 x2 (Y (k4D w0 x3))

lemma khm (z : Gap a b c d e f g h i j) : ¬d+h<=b+f → ¬c+g<=a+e+i → ¬f+h<=b+d → e+g+i<=a+c → ¬c+e<=a → ¬g<=c+e+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := k6j x5
  have w1 := Y (k6N x4 (Y (k6n w0 x3)))
  kF z x3 x2 x0 w1 (Y (kI z x0 x2 w1 (Y (k9o x3)) (k7d (k7c x5) x4) x1)) (k6k w0 x4)

lemma khn (z : Gap a b c d e f g h i j) : d<=b+f → h+j<=b+d+f → ¬f+h<=b+d+j → ¬c+e+g<=a+i → e+g+i<=a+c → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (khg x5 x4)
  have w1 := fun r2 => k12 z x4 x1 x3 r2 w0
  have w2 := fun r3 => keD r3 w1
  have w3 := khi (khb z x3 x2) w1
  have w4 := khf z x5 x0 x4 x2 x3 x1
  have w5 := khl z w2 x1 x2 x3 w4 x5 w3 (Y (kfA x0)) (Y (k9l x4)) (Y (k9n x4)) (Y (k9o x4)) (Y (k97 w0)) (Y (k9i x4))
  have w6 := Y (fun rj => k2f z w2 w3 w4 x5 rj (Y (k5Q w5)) (Y (khm z (kfo w4) w5 (kg7 x2) x4 (kgY z x1 x2 x3))))
  k3v w6 (Y (k3s w6 x5)) w5

lemma kho (z : Gap a b c d e f g h i j) : i<=c → ¬h<=b → ¬f+h+j<=b+d → g+i<=c+e → g<=e → ¬c+g<=a+e+i → ¬d+h<=b+f+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kc9 (Y (fun r2 => kB z x5 x1 x0 x6 r2 (Y (k3N x4)))) (fun r4 => k22 z x4 (Y (k5Q x5)) x6 x1 x2 r4 x3)

lemma khp (z : Gap a b c d e f g h i j) : i<=g → ¬f+h+j<=b+d → ¬h<=b → ¬c+g<=a+e+i → ¬f+h<=b → h+j<=b+d+f → ¬d+h+j<=b+f → ¬c+e<=a+g+i → ¬c<=a → e+g+i<=a+c → ¬c+e+g<=a+i → e<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := kP z x6 (fun r1 => k12 z x9 x5 x10 r1 x11) x8 x7
  have w1 := Y (kn z w0 x3 x5 x0)
  have w2 := Y (k5x x8 x11)
  kdx x2 w1 (fun r7 => kw z x1 w1 (Y (k2F x0 w2)) (Y (k4Z w0)) w2 r7 x4)

lemma khq (z : Gap a b c d e f g h i j) : ¬c<=a → ¬f+h<=b+d → e+g+i<=a+c → ¬f+h+j<=b+d → ¬f+h<=b → h+j<=b+d+f → ¬d+h+j<=b+f → ¬c+e<=a+g+i → ¬c+g<=a+e+i → ¬c+e+g<=a+i → ¬d+h<=b+f+j → ¬h<=b+j → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  have w0 := kfo x10
  have w1 := kfT x11
  have w2 := fun r4 => kho z x12 w1 x3 (Y (k71 x7)) r4 x8 x10
  have w3 := khp z (Y (fun r7 => k2D r7 (kg z w2 (Y (kgl x5)) x11 x10 x8))) x3 w1 x8 x4 x5 x6 x7 x0 x2 x9
  kF z x2 x1 w0 x12 (Y (kI z w0 x1 x12 (Y (k9o x2)) (k3L w2 w3) x8)) (k92 w3)

lemma khr : ¬c+e<=a+g+i → e+i<=a+c+g → ¬i<=c → False := fun x0 x1 x2 =>
  k6W (k6O x0 x2) x1 x2

lemma khs (z : Gap a b c d e f g h i j) : ¬c<=a → h+j<=b+d+f → ¬c+e<=a+g+i → ¬c+e+g<=a+i → ¬c+g<=a+e+i → e+g+i<=a+c → ¬f+h<=b+d+j → ¬d+h<=b+f+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := khq z x0 (kg7 x6) x5 (kg0 x6) (kfK x6) x1 (kfe x7) x2 x4 x3 x7 (khj x6 x7)
  k3l (Y (fun r8 => k3E r8 w0 (Y (k71 x2)))) (Y (k5Q x4)) w0

lemma kht (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬c+e<=a+g+i → h+j<=b+d+f → ¬c+e+g<=a+i → e+g+i<=a+c → ¬f+h<=b+d+j → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := k3d x6
  have w1 := Y (khs z (fun r2 => k3g x1 r2 w0) x2 x1 x3 x0 x4 x5)
  have w2 := kH z w1 x0 x1 (kgR x5 w1) (kg7 x5) (k3H x6 x1)
  kgu z x4 (kgO z w0 x4 x2 (Y (kdJ w2)) x3) (fun ra => kgd ra w2) (kfN w2) x1

lemma khu (z : Gap a b c d e f g h i j) : d<=b+f → h+j<=b+d+f → ¬f+h<=b+d+j → e+g+i<=a+c → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => k7S r1 x4
  have w1 := khb z w0 x2
  have w2 := khn z x0 x1 x2 w0 x3
  have w3 := Y (kht z x4 w2 x1 w0 x3 x2)
  have w4 := Y (khs z (k3u w3 (k8K x4)) x1 w2 w0 x4 x3 x2)
  have w5 := kgR x2 w4
  k20 z w1 w5 (kcv w5 w1) w3 (Y (k71 w2)) (Y (k66 x4)) (Y (kcL (kcM (Y (ka6 (Y (khd z (ket x2) x3 (fun rc => k8D rc x4) x0)))) (kH z w4 x4 w2 w5 (kg7 x2) (fun rh => k3v w3 rh x4)))))

lemma khv (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬c+e+g<=a+i → c+g<=a+e+i → d<=b+f → d+j<=b+f+h → ¬d+h+j<=b+f → ¬c+e<=a+g+i → ¬c<=a → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := kP z x5 x8 x7 x6
  have w1 := Y (fun r5 => kp z x0 x3 (fun r3 => keD r3 x8) x4 w0 x1 r5 (keX (khi x5 x8)))
  k2P w1 w0 (Y (k2O x2 w1))

lemma khw (z : Gap a b c d e f g h i j) : ¬e+g<=a → d+f<=b+h+j → ¬c+e<=a+g+i → c<=a+e+g+i → h+j<=b+d+f → e+g+i<=a+c → ¬f<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k4G (Y (k1h z x5 (Y (fun r2 => kfs r2 x6)) (Y (kfZ x6)) x4 x1 (Y (k6T x0 x5)))) (Y (fun r7 => k1T z x3 x2 r7 (Y (kaE x6)) x1 (keP x6))) x0

lemma khx (z : Gap a b c d e f g h i j) : ¬f<=d → ¬f+h<=b+d → ¬c+e+g<=a+i → ¬c+e<=a+g+i → h+j<=b+d+f → e+g+i<=a+c → c+g<=a+e+i → d<=b+f → d+j<=b+f+h → ¬d+h+j<=b+f → ¬c<=a → d+h<=b+f+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (khv z x11 x2 x6 x7 x8 x9 x3 x10)
  have w1 := k12 z x5 x4 x2 w0
  have w2 := Y (khw z (k92 w1) w0 x3 (Y (k8O x6)) x4 x5)
  have w3 := Y (k9i x5)
  k35 (kr z x11 x0 x1 w3 w2 (Y (kgA x6 w3)) x2) w1 (Y (kG z (Y (k9l x5)) x0 x1 w2 (Y (kgQ x6 x3)) (Y (k9n x5))))

lemma khy (z : Gap a b c d e f g h i j) : e+g+i<=a+c → h+j<=b+d+f → ¬f+h<=b+d+j → ¬f<=d → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kcj x3)
  have w1 := Y (khu z w0 x1 x2 x0)
  have w2 := khn z w0 x1 x2 x4 x0
  have w3 := Y (kgQ w1 w2)
  have w4 := kg7 x2
  have w5 := kgL z x1 w1 x2 (Y (k3C w3)) x4
  have w6 := khx z x3 w4 x4 w2 x1 x0 w1 w0 (Y (kfC x2)) (kha z x2 x4 x1 w1) w5
  k5V (k5S (fun rd => k21 z w1 w3 w6 x2 rd (Y (k71 w2)) (kcx x3 w6))) w5 (Y (kG z (Y (k9l x0)) x3 w4 (Y (kfs w6)) w3 (Y (k9n x0))))

lemma khz (z : Gap a b c d e f g h i j) : e+g+i<=a+c → f<=d → ¬d+h<=b+f → ¬f+h<=b+d → ¬e<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := k92 x4
  k6T w0 x0 (fun r2 => kF z x0 x3 x2 r2 x1 w0)

lemma khA : ¬c+e+g<=a+i → e+g+i<=a+c → ¬i<=c → False := fun x0 x1 x2 =>
  k6T (k6M x2 x0) x1 x2

lemma khB (z : Gap a b c d e f g h i j) : e<=a+g+i → ¬h<=b+j → ¬d+h<=b+f+j → ¬f+h<=b+d+j → ¬c+e+g<=a+i → h+j<=b+d+f → ¬h<=b → i<=c → g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (k3o x8 x7)
  have w1 := Y (fun r3 => kho z x7 x6 (kg0 x3) w0 x8 r3 x2)
  k6a (fun r4 => k21 z w1 x8 x2 x3 r4 w0 x1) (kgL z x5 w1 x3 (Y (k3C x8)) x4) x0

lemma khC (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → h+j<=b+d+f → ¬f+h<=b+d+j → e+g+i<=a+c → False := fun x0 x1 x2 x3 =>
  have w0 := Y (khA x0 x3)
  have w1 := Y (fun r2 => khy z x3 x1 x2 r2 x0)
  have w2 := kg7 x2
  have w3 := kcp x2 w1
  have w4 := kcK (Y (kcs w1)) w3
  have w5 := Y (kF z x3 w2 w4 w0 w1)
  have w6 := fun r9 => kgR x2 r9 w1
  have w7 := khB z (Y (k93 w5)) w3 w6 x2 x0 x1 (fun ra => kco ra w1 w2) w0
  have w8 := fun re => k12 z x3 x1 x0 re (Y (khz z x3 w1 w4 w2))
  have w9 := khb z x0 x2
  have w10 := fun rn => k2f z (fun rf => keD rf w8) (khi w9 w8) w6 rn w7 (Y (k3D w7 w0)) (Y (k6u (Y (k6v (k7Y (kgY z x1 x2 x0)) w5))))
  khq z (fun ro => k3g w10 ro (k3d w7)) w2 x3 (kg0 x2) (kfK x2) x1 w9 w10 (fun rr => kgQ rr w10 w7) x0 w6 w3 w0

lemma khD (z : Gap a b c d e f g h i j) : ¬d<=b → h+j<=b+d+f → ¬f+h<=b+d+j → e+i<=c+g → ¬d+h<=b+f+j → c+e<=a+g+i → i<=g → ¬g<=e → e+i<=a+c+g → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := khj x2 x4
  have w1 := kg0 x2
  have w2 := fun r5 => keD r5 x9
  have w3 := k2f z w2 x0 x4 x5 x7 x3
  have w4 := Y (fun rc => k28 z (Y (k9P w0)) x2 x8 rc w2)
  have w5 := fun re => kt z (kfT w0) x1 w1 x6 (Y (k7m w3)) w4 re (Y (fun rd => k5F w4 rd (fun ra => k7n (fun r9 => k24 z x1 x6 (Y (k7i w3)) r9 w1) ra w3)))
  kaH (kak (Y (kcP x4)) w5) w5 (Y (kdB x9))

lemma khE : ¬d+h<=b+f+j → h+j<=b+d+f → ¬j<=d → False := fun x0 x1 x2 =>
  kdy x2 (kdv x2 x0) x1

lemma khF (z : Gap a b c d e f g h i j) : ¬d<=b → h+j<=b+d+f → ¬f+h<=b+d+j → e+i<=c+g → ¬d+h<=b+f+j → c+e<=a+g+i → i<=g → ¬g<=e → e+i<=a+c+g → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := khj x2 x4
  have w1 := kg0 x2
  have w2 := k2f z x9 x0 x4 x5 x7 x3
  have w3 := Y (fun r8 => k28 z (Y (k9P w0)) x2 x8 r8 x9)
  k5F w3 (kt z (kfT w0) x1 w1 x6 (Y (k7m w2)) w3 (Y (khE x4 x1))) (fun rc => k7n (fun rb => k24 z x1 x6 (Y (k7i w2)) rb w1) rc w2)

lemma khG (z : Gap a b c d e f g h i j) : c+e<=a+g+i → i<=c → ¬d+h<=b+f+j → h+j<=b+d+f → ¬f+h<=b+d+j → e+i<=c+g → ¬c+e+g<=a+i → i<=g → ¬g<=e → e+i<=a+c+g → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (khF z x10 x3 x4 x5 x2 x0 x7 x8 x9)
  have w1 := k1I z (khC z x6 x3 x4) x10 w0 x2
  have w2 := fun ra => k1R z (k6I x1 w1) w1 (Y (k6K x1)) (kfo x2) ra (Y (keC w0)) (kap w0 (keX x10))
  have w3 := Y (k1z z w2 (key x10) (Y (khD z x10 x3 x4 x5 x2 x0 x7 x8 x9)) (keq x2) x9)
  k7e (k7b w3 w2) (fun rh => k1 z (Y (kgl x3)) rh w2 w0) w3

lemma khH (z : Gap a b c d e f g h i j) : i<=c → ¬c+e+g<=a+i → ¬g<=e → ¬d+h<=b+f+j → h+j<=b+d+f → ¬f+h<=b+d+j → e+i<=c+g → i<=g → e+i<=a+c+g → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (khG z x9 x0 x3 x4 x5 x6 x1 x7 x2 x8)
  have w1 := fun r5 => kz z (Y (kb3 w0 (kb0 w0 x3))) x9 (keq x3) x2 r5 w0 x0
  have w2 := Y (k1D z x1 w1 (keh x3) (Y (fun r8 => kaL w0 r8 (fun r7 => kat w0 r7 (kfo x3)))))
  k4h w2 (k4i w2 w1) (Y (fun rd => k1F z (Y (kfs x3)) (kg7 x5) rd w1))

lemma khI (z : Gap a b c d e f g h i j) : i<=c → ¬d+h<=b+f+j → ¬f+h<=b+d → g+i<=a+c+e → ¬h<=b → ¬c+g<=a+e+i → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k9g (Y (fun r2 => kI z (kfo x1) x2 x0 x3 r2 x5 x6)) (kB z x5 x4 x0 x1 (kc8 x6))

lemma khJ (z : Gap a b c d e f g h i j) : d+f+j<=b+h → g+i<=a+c+e → ¬e+g+i<=a+c → ¬d+h<=b+f+j → i<=c → ¬d+j<=b → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := k1I z x2 x6 x0 x3
  k1R z (k6I x4 w0) w0 (Y (k6K x4)) (kb4 (fun r4 => kaZ x6 r4 x0) x5) x1 (Y (keC x0)) (kap x0 x5)

lemma khK (z : Gap a b c d e f g h i j) : i<=g → ¬f+h+j<=b+d → j<=d → ¬f+h<=b → h+j<=b+d+f → i<=a+g → ¬c+i<=a+e+g → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k5D x6 x5)
  kw z x1 (Y (kn z x6 x7 x4 x0)) (Y (k2F x0 w0)) (Y (k4Z x6)) w0 x2 x3

lemma khL (z : Gap a b c d e f g h i j) : i<=g → ¬f+h+j<=b+d → ¬h<=b → j<=d → ¬c+g<=a+e+i → h+j<=b+d+f → e+g<=a+c+i → c+i<=a+e+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := kt z x2 x5 x1 x0 x7 x6 x3
  k5B w0 x4 (Y (k5F x6 w0))

lemma khM (z : Gap a b c d e f g h i j) : ¬g<=e → ¬c+g<=a+e+i → ¬d+h<=b+f+j → ¬c+e+g<=a+i → h+j<=b+d+f → ¬f+h<=b+d+j → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := khj x5 x2
  have w1 := Y (k3P (Y (k6Z x6)) x0)
  have w2 := kg z x0 (Y (kgl x4)) w0 x2 x1
  have w3 := Y (fun r7 => k2D r7 w2)
  have w4 := kg0 x5
  have w5 := kfT w0
  have w6 := Y (khE x2 x4)
  have w7 := khH z x6 x3 x0 x2 x4 x5 (Y (k3D x0 x6)) w3 w1
  have w8 := Y (k8g w7)
  have w9 := khC z x3 x4 x5
  have w10 := k1B z (Y (khI z x6 x2 (kg7 x5) w8 w5 x1)) (Y (k8Y w9)) (k3H x0 w7) x1 x2
  khJ z (Y (k28 z (Y (k9P w0)) x5 w1 (fun re => khL z w3 w4 w5 w6 x1 x4 re (Y (fun rd => khK z w3 w4 w6 (kfK x5) x4 (Y (k3X w2)) rd x1))))) w8 w9 x2 x6 (keZ w10) (fun rq => kf4 rq w10)

lemma khN (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬c+g<=a+e+i → ¬c+e+g<=a+i → h+j<=b+d+f → ¬f+h<=b+d+j → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := khM z x5 x1 x0 x2 x3 x4
  have w1 := khj x4 x0
  have w2 := kg z x5 (Y (kgl x3)) w1 x0 x1
  have w3 := Y (fun ra => k2D ra w2)
  have w4 := kg0 x4
  have w5 := Y (khE x0 x3)
  khK z w3 w4 w5 (kfK x4) x3 (Y (k3X w2)) (khL z w3 w4 (kfT w1) w5 x1 x3 (Y (fun r6 => k1F z (Y (kfs x0)) (kg7 x4) r6 (k6Y w0 (k6S w0 x1))))) x1

lemma khO (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬c+e+g<=a+i → ¬f+h<=b+d+j → ¬d+h<=b+f+j → h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (khN z x3 x0 x1 x4 x2)
  have w1 := Y (k5Q x0)
  k3o w0 (Y (k3l w0 w1)) (k22 z w0 w1 x3 (kfT (khj x2 x3)) (kg0 x2) (Y (khE x3 x4)))

lemma khP (z : Gap a b c d e f g h i j) : j<=b+h → d+h<=b+f+j → ¬f<=d → ¬f+h<=b+d → ¬c+e<=a+g+i → ¬d+h+j<=b+f → g<=e → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  kcL (kcM x0 (kH z x1 x7 x4 x2 x3 (fun r1 => k3v x6 r1 x7))) (k20 z x5 x2 (kcv x2 x5) x6 (Y (k71 x4)) (Y (k66 x7)))

lemma khQ (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → g+i<=a+c+e → d+h<=b+f+j → ¬e+g+i<=a+c → ¬d+h+j<=b+f → ¬c<=a+i → ¬c+g<=a+e+i → ¬f<=d → ¬f+h<=b+d → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kcj x7)
  have w1 := kH z x2 x6 x0 x7 x8 x5
  have w2 := fun rf => k1T z (Y (k8Y x3)) x0 x5 (Y (kaE w1)) rf (keP w1)
  have w3 := kP z x4 w2 (k8v x5) x0
  k4K (k4L x3) (k2P (Y (fun rh => kp z x2 w0 (kaZ x9 (Y (kb5 x9 x2))) (Y (k9M w0 (Y (k18 z x2 w0 x3 (key x9) x0)))) w3 (k7P x0) rh (keX x9))) w3) (Y (k16 z x2 w2 x3 x9 x1))

lemma khR (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬e+g+i<=a+c → e+i<=a+c+g → ¬j<=h → False := fun x0 x1 x2 x3 =>
  ket x0 (Y (fun r3 => k26 z r3 (ka8 x3 (ka7 x3 x0)) x1 x3 x2))

lemma khS (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → h+j<=b+d+f → ¬c+g<=a+e+i → False := fun x0 x1 x2 =>
  have w0 := fun r1 => k7S r1 x2
  have w1 := Y (fun r2 => khO z x2 w0 x0 r2 x1)
  have w2 := khC z w0 x1 x0
  have w3 := Y (khR z x0 w2 (Y (fun r3 => k8L r3 x2)))
  have w4 := fun r7 => k23 z w1 x0 w0 (kgY z x1 x0 w0) r7 w3
  have w5 := khb z w0 x0
  have w6 := kgR x0 w1
  have w7 := kg7 x0
  have w8 := k3H (fun rd => khP z (Y (ka6 w3)) w1 w6 w7 w4 w5 rd x2) w4
  have w9 := Y (khQ z w4 (Y (k8g w4)) w1 w2 w5 w8 x2 w6 w7)
  have w10 := kH z w1 x2 w4 w6 w7 w8
  k1T z (Y (k8Y w2)) w4 w8 (Y (kaE w10)) (Y (kaf w9 (kad w9 w5))) (keP w10)

lemma khT (z : Gap a b c d e f g h i j) : ¬c<=a+i → ¬c+e<=a+g+i → d+f<=b+h+j → ¬f<=b+d+h → c<=a+e+g+i → False := fun x0 x1 x2 x3 x4 =>
  k1T z x4 x1 x0 (Y (kaE x3)) x2 (keP x3)

lemma khU (z : Gap a b c d e f g h i j) : i<=c → d+h<=b+f+j → ¬e+g+i<=a+c → ¬e+g<=a → d+f<=b+h+j → h+j<=b+d+f → g+i<=a+c+e → ¬d<=b → ¬h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  kaZ x7 (Y (kb5 x7 x1)) (Y (fun r5 => k1O z x0 x2 x6 x7 x8 x4 r5 (k6I x0 (k1f z x2 x1 x4 x5 (Y (kaP x8 x1)) x0 x3))))

lemma khV (z : Gap a b c d e f g h i j) : ¬d<=b → d+h<=b+f+j → ¬e+g+i<=a+c → h+j<=b+d+f → ¬f+h<=b+d+j → ¬c<=a+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (fun r1 => k6C r1 x5)
  have w1 := fun r3 => k7R r3 x5
  have w2 := Y (khS z x4 x3)
  have w3 := fun ra => k3s (Y (fun r9 => k3J x5 r9 w2)) ra x5
  have w4 := Y (khv z x1 w1 w2 (Y (kcj (kgR x4 x1))) (Y (kfC x4)) (kh8 z w2 x4 x3 w1 x2) w3 (k8v x5))
  have w5 := Y (khU z w0 x1 x2 (k6G w0 x2) w4 x3 (Y (k6J w0 (Y (k6F w0 w2)))) x0)
  kaq x0 (Y (k1T z (Y (k8Y x2)) w3 x5 w5 w4)) w5

lemma khW (z : Gap a b c d e f g h i j) : i<=e → ¬d+f+h<=b+j → d<=b+h → d+j<=b+f+h → d+f<=b+h+j → ¬d<=b → g+i<=a+c+e → ¬e<=c+i → ¬g<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  k5P x7 x8 (Y (k1J z x5 x8 x0 x6 x3 x4 x1 x2))

lemma khX (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → d+h<=b+f+j → d<=b+j → ¬e+g<=a → d+f<=b+h+j → h+j<=b+d+f → i<=c → g<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k6I x6 (k1f z x0 x1 x4 x5 x2 x6 x3) x7

lemma khY (z : Gap a b c d e f g h i j) : g+i<=a+c+e → h+j<=b+d+f → ¬e+g+i<=a+c → d+h<=b+f+j → d+f<=b+h+j → ¬d<=b → ¬f+h<=b+d+j → ¬c+e<=a+g+i → d<=b+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (khS z x6 x1)
  have w1 := ket x6
  have w2 := k1M z (Y (kgQ w0 x7)) (Y (k71 x7)) w1 x4 w0 x8 x5
  have w3 := Y (k18 z x3 (Y (kcj (kgR x6 x3))) x2 (key x5) x7)
  have w4 := kgL z x1 w0 x6 (Y (fun rh => k45 (Y (khV z x5 x3 x2 x1 x6)) rh (fun rf => k8f rf x7))) (k7P x7)
  have w5 := fun rm => khX z x2 x3 x8 (fun rl => k93 rl (k6a w2 w4)) x4 x1 rm (Y (khW z (Y (k49 w2)) w1 (Y (k9J w3 x8)) (Y (kfC x6)) x4 x5 x0 (k5K w2)))
  have w6 := fun rp => k6W (k69 (k8s w4) w2) rp w5
  have w7 := fun rr => k1P z x0 rr w5 (kg7 x6) w6
  k2q z (fun rs => kgd rs w7) (Y (ka9 w3)) w6 (k6V w5 (k68 w2 (k8p w4))) (Y (fun rz => k2l z x1 rz (kah (kac x4 x5) w7)))

lemma khZ (z : Gap a b c d e f g h i j) : ¬c<=a → g<=e → ¬f<=d → ¬f+h<=b+d → ¬i<=c → h<=f → d+f<=b+h+j → c+e<=a+g+i → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kgd (Y (fun r3 => k2w z x6 (fun r2 => k3q x1 r2 (k8s x0)) x7 r3 x5)))
  have w1 := Y (k1P z x8 w0 x4 x3)
  k3A x1 w1 (fun r8 => kG z w1 x2 x3 w0 x1 r8 (fun r7 => k3x x1 r7 (k6R x4 x0)))

lemma ki0 (z : Gap a b c d e f g h i j) : c<=a → ¬f+h<=b+d+j → h+j<=b+d+f → j<=h → d+h<=b+f+j → ¬i<=e+g → False := fun x0 x1 x2 x3 x4 x5 =>
  kgq z x3 x4 x1 x2 (kg0 x1) (fun r3 => k2V r3 x5) (Y (fun r1 => k4D x0 r1 x5))

lemma ki1 (z : Gap a b c d e f g h i j) : e+g<=a+c+i → d+h<=b+f+j → h+j<=b+d+f → f<=b+d+h → ¬f+h<=b+d+j → j<=h → c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (khS z x4 x2)
  have w1 := fun r3 => k2o z x4 x2 w0 r3 x6 (Y (ki0 z x6 x4 x2 x5 x1))
  have w2 := Y (fun r4 => k2D r4 w1)
  k2K (fun rb => k24 z x2 w2 (Y (k44 x6 w1)) rb (kg0 x4)) (Y (fun r8 => kr z x1 (kgR x4 x1) (kg7 x4) x0 x3 (Y (kgA w0 x0)) r8 w2)) w2

lemma ki2 (z : Gap a b c d e f g h i j) : c+e<=a+g+i → d+h<=b+f+j → ¬f+h<=b+d+j → h+j<=b+d+f → ¬h+j<=f → ¬e+g+i<=a+c → h<=d+f → ¬d+f+j<=b+h → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (khR z x2 x5 x8)
  have w1 := Y (fun r2 => k28 z w0 x2 x8 r2 x7)
  have w2 := Y (khS z x2 x3)
  have w3 := ki1 z w1 x1 x3 (Y (fun r8 => kah x4 r8 (Y (kh3 z (Y (k9D w0 x6)) x5 w1 (Y (kgA w2 w1)) x3 w2 (Y (k9W w0)))))) x2 w0
  k23 z x1 x2 (k2p z x1 x2 w0 (fun rb => k7L rb w3)) (fun ra => k82 ra w3) x0 w0

lemma ki3 (z : Gap a b c d e f g h i j) : h<=f → d+f<=b+h+j → d+h<=b+f+j → ¬f+h<=b+d+j → h+j<=b+d+f → ¬e+g+i<=a+c → ¬d<=b → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (fun r2 => khY z x7 x4 x5 x2 x1 x6 x3 r2 (Y (fun r1 => kar x1 r1 x0)))
  have w1 := ki2 z w0 x2 x3 x4 (kac x1 x6) x5 (Y (kaJ x0)) (kaZ x6 (Y (fun r5 => kaG r5 x0)))
  have w2 := Y (fun rc => k1P z x7 (Y (kgd (Y (fun ra => k2w z x1 (fun r9 => k8d r9 w1) w0 ra x0)))) rc (kg7 x3) w1)
  k6H w2 (Y (k6z w2 w0)) w1

lemma ki4 (z : Gap a b c d e f g h i j) : j<=h → d+h<=b+f+j → ¬f+h<=b+d+j → ¬c+e+g<=a → ¬c+e<=a → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 =>
  k2p z x1 x2 x0 x3 (Y (fun r1 => k23 z x1 x2 r1 x4 x5 x0))

lemma ki5 : ¬f+h<=b+d+j → f+j<=b+d+h → ¬j<=h → False := fun x0 x1 x2 =>
  ka8 x2 (ka7 x2 x0) x1

lemma ki6 (z : Gap a b c d e f g h i j) : d+f<=b+h+j → ¬f+h<=b+d+j → h+j<=b+d+f → d+h<=b+f+j → ¬e+g+i<=a+c → ¬d<=b → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := ki3 z x6 x0 x3 x1 x2 x4 x5
  have w1 := Y (fun r2 => k8g r2 w0)
  have w2 := Y (fun r9 => k2w z x0 (fun r8 => k8d r8 (ki2 z w1 x3 x1 x2 (kac x0 x5) x4 (Y (kaJ x6)) (kaZ x5 (Y (fun r5 => kaG r5 x6))))) w1 r9 x6)
  have w3 := Y (ki5 x1 w2)
  have w4 := Y (kgd w2)
  have w5 := ki1 z (Y (fun rd => k1F z w4 (kg7 x1) rd w0)) x3 x2 w4 x1 w3
  ki4 z w3 x3 x1 (fun rg => k7L rg w5) (fun rf => k82 rf w5) w1

lemma ki7 (z : Gap a b c d e f g h i j) : d+f<=b+h+j → ¬e+g+i<=a+c → d+h<=b+f+j → h+j<=b+d+f → ¬d<=b → ¬f+h<=b+d+j → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := khY z (Y (k8g x6)) x3 x1 x2 x0 x4 x5 x6
  kaP (kar x0 w0) x2 w0

lemma ki8 (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → d+h<=b+f+j → c+e<=a+g+i → j<=h → ¬c<=a → False := fun x0 x1 x2 x3 x4 =>
  ki4 z x3 x1 x0 (fun r2 => k7L r2 x4) (fun r1 => k82 r1 x4) x2

lemma ki9 (z : Gap a b c d e f g h i j) : ¬d<=b → ¬f+h<=b+d+j → d+h<=b+f+j → ¬e+g+i<=a+c → h+j<=b+d+f → d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := ki6 z x5 x1 x4 x2 x3 x0
  have w1 := Y (fun r4 => kaU w0 r4 (Y (kaV x4 w0)))
  have w2 := Y (ki5 x1 w1)
  have w3 := Y (ki8 z x1 x2 (Y (ki7 z x5 x3 x2 x4 x0 x1)) w2)
  ki0 z w3 x1 x4 w2 x2 (khh z w3 (Y (khS z x1 x4)) (kaZ x0 (Y (kb5 x0 x2))) w1 x4 x1)

lemma kia (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → d+h<=b+f+j → c<=a → j<=h → h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r4 => k2o z x0 x4 (Y (khS z x0 x4)) r4 x2 (Y (ki0 z x2 x0 x4 x3 x1))
  have w1 := Y (fun r5 => k2D r5 w0)
  have w2 := fun r7 => k24 z x4 w1 (Y (k44 x2 w0)) r7 (kg0 x0)
  k23 z x1 x0 (fun rb => k2K w2 rb w1) w2 (Y (k8f (Y (k45 (Y (fun r8 => k8v r8 x2)) w0)))) x3

lemma kib (z : Gap a b c d e f g h i j) : ¬d+f<=b+h+j → h+j<=b+d+f → ¬f+h<=b+d+j → d+h<=b+f+j → j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => kia z x2 x3 r1 x4 x1
  have w1 := fun r2 => ki8 z x2 x3 r2 x4 w0
  have w2 := k7P w1
  have w3 := Y (khS z x2 x1)
  have w4 := Y (k9L x3 x4)
  khv z x3 w2 w3 w4 (Y (k9M w4 x4)) (fun r7 => kgW z w1 w3 x1 x2 w2 r7 x0) w1 w0 x0

lemma kic (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬f+h<=b+d+j → d+h<=b+f+j → h+j<=b+d+f → ¬d<=b → False := fun x0 x1 x2 x3 x4 =>
  have w0 := ki9 z x4 x1 x2 x0 x3
  have w1 := kib z w0 x3 x1 x2
  k8k (Y (fun r6 => k18 z x2 (Y (fun r4 => ka4 w1 r4 (Y (kfC x1)))) x0 (key x4) r6 w1)) (fun r7 => kgX z w1 x0 x1 r7 w0)

lemma kid (z : Gap a b c d e f g h i j) : c+e<=a+g+i → ¬f+h<=b+d+j → ¬e+g+i<=a+c → h+j<=b+d+f → ¬j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := ka8 x4 (ka7 x4 x1)
  have w1 := Y (fun r6 => k9P r6 x4)
  have w2 := kh0 z (fun r2 => k8d r2 (fun r1 => khR z x1 x2 r1 x4)) w0 (Y (kc4 (kc5 x1) w1)) (Y (fun r8 => khj x1 r8 w1)) x2 (Y (k8k x0)) x1 x4
  kaV x3 w2 (kaU w2 w0)

lemma kie (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → d+h<=b+f+j → h+j<=b+d+f → ¬f+h<=b+d+j → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kid z x4 x3 x0 x2)
  kia z x3 x1 (Y (ki8 z x3 x1 x4 w0)) w0 x2

lemma kif (z : Gap a b c d e f g h i j) : d<=b → ¬d+f+j<=b+h → d+j<=b+h → c+i<=a+e+g → ¬c<=a → ¬i<=g → False := fun x0 x1 x2 x3 x4 x5 =>
  k30 x5 x4 (Y (k17 z x1 x0 x2 x3 x5))

lemma kig (z : Gap a b c d e f g h i j) : h<=f → c+g<=a+e+i → h+j<=b+d+f → i<=g → j<=b+d+h → ¬d+h+j<=b+f → ¬e<=c → c+g+i<=a+e → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := fun r1 => kN z x5 x0 x8 x6 r1 x7
  have w1 := k2T x3 w0
  k2n z x1 (fun r6 => kg2 r6 x8) x2 x3 (Y (k2l z x2 (k2q z x8 x4 w0 w1))) (fun r3 => k2S x3 r3 w1)

lemma kih (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬f+h<=b+d+j → ¬e+g+i<=a+c → d+h<=b+f+j → False := fun x0 x1 x2 x3 =>
  have w0 := Y (khS z x1 x0)
  have w1 := kie z x2 x3 x0 x1
  have w2 := k7P w1
  have w3 := kh8 z w0 x1 x0 w2 x2
  have w4 := Y (kgQ w0 w1)
  have w5 := kgR x1 x3
  have w6 := Y (kic z x2 x1 x3 x0)
  have w7 := kgL z x0 w0 x1 (Y (k3C w4)) w2
  have w8 := kh6 z (Y (fun rb => khi w3 rb w6)) x3 x0 w1 w7 w6 x2 (kek x1)
  have w9 := Y (k18 z x3 (Y (kf4 w6)) x2 (kew w8) w1)
  have w10 := Y (kaL w6 w8)
  have w11 := fun rl => k20 z w3 w5 (kcv w5 w3) w4 (Y (k71 w1)) rl (Y (k9K w9 (Y (kat w6 w10))))
  have w12 := fun rm => k5v rm w11
  have w13 := Y (kif z w6 (fun rn => keC rn w8) (Y (k9I w6 w9)) (Y (fun rp => k67 rp w11)) w7)
  have w14 := Y (kig z w10 w0 x0 w13 (Y (ka9 w9)) w3 w12 (Y (fun rs => k65 rs w11)))
  have w15 := Y (k2n z w0 (kg0 x1) x0 w13 (Y (kaD w10 w14)))
  k5F w15 w12 (fun rz => kr z x3 w5 (kg7 x1) w15 (Y (kgd w14)) rz w2 w13)

lemma kii (z : Gap a b c d e f g h i j) : e+g+i<=a+c → c+e<=a+g+i → ¬f+h<=b+d+j → d+h<=b+f+j → ¬c<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => ki8 z x2 x3 x1 r1 x4
  ka4 w0 (fun r5 => khd z (ket x2) x0 (k3h x4 (k3a x1 x4)) r5 w0) (Y (kfC x2))

lemma kij : h+j<=b+d+f → ¬f+j<=b+d+h → ¬h<=f → False := fun x0 x1 x2 =>
  kaV x0 x2 (kaU x2 x1)

lemma kik (z : Gap a b c d e f g h i j) : c+e+g<=a+i → h+j<=b+d+f → ¬f+h<=b+d+j → c+e+i<=a+g → False := fun x0 x1 x2 x3 =>
  have w0 := kg0 x2
  have w1 := Y (kgF z x0 x1 x2 w0 (Y (k88 x3)))
  k2K (fun r4 => k24 z x1 w1 x3 r4 w0) x0 w1

lemma kil (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → d+h<=b+f+j → h+j<=b+d+f → False := fun x0 x1 x2 =>
  have w0 := kgR x0 x1
  have w1 := Y (fun r2 => kih z x2 x0 r2 x1)
  have w2 := Y (khy z w1 x2 x0 w0)
  have w3 := Y (kii z w1 (Y (fun r5 => k7P r5 w2)) x0 x1)
  have w4 := k2o z x0 x2 (Y (khS z x0 x2)) (Y (fun r7 => k44 w3 r7 (kik z w2 x2 x0))) w3
  have w5 := fun ra => k2V ra w4
  have w6 := fun rc => kia z x0 x1 w3 rc x2
  have w7 := ket x0
  have w8 := k9Z w6 w7
  have w9 := ka0 w8 w6
  have w10 := Y (kcj w0)
  have w11 := Y (fun rh => khd z w7 w1 rh w10 w6)
  have w12 := Y (k4q w4)
  have w13 := Y (kfC x0)
  kgF z w2 x2 x0 (kg0 x0) (Y (k17 z w9 (Y (kgv z w12 w13 w9 w10 w8 w1 w6)) (Y (ks z w11 w13 w12)) (Y (fun ri => k8G ri w11)) w5)) w5

lemma kim (z : Gap a b c d e f g h i j) : e+g<=c+i → ¬i<=g → ¬f+h<=b+d+j → ¬c+e<=a → e+g<=a+c+i → h+j<=b+d+f → e<=c+g+i → ¬c+i<=a → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := fun r1 => kil z x2 r1 x5
  have w1 := khj x2 w0
  have w2 := Y (k8D x8)
  have w3 := Y (fun r9 => k3I x7 r9 x8)
  have w4 := fun ra => k21 z w2 w3 w0 x2 x6 ra w1
  have w5 := k75 w4 x3
  have w6 := fun rc => k5i rc x8 w5
  kx z x2 (Y (ki5 x2 (Y (kfr w0)))) x1 w2 x0 (Y (k7u x3 (Y (fun rn => k5H w6 rn (Y (k1P z (Y (fun rj => k8I rj x8)) (Y (kfs w0)) (fun ri => k3o w3 ri w4) (kg7 x2))))))) (Y (kgi (Y (k2v z x5 (kfT w1) (Y (kdX w1 (Y (kgk x5)))) w2 x4 (fun rd => k5E w6 rd w5) (Y (k4Y x0 (Y (k8F x8))))))))

lemma kin (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → ¬h<=f → ¬i<=a → d+f+j<=b+h → e+i<=a+c+g → d+f<=b+h+j → ¬i<=a+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (fun r1 => k5H r1 x7 x5)
  have w1 := fun r2 => k5m r2 w0 x7
  kT z x5 x3 w1 (Y (kgl x1)) x4 (fun r3 => k1u z x6 x1 w1 x3 x0 x2 r3 w0)

lemma kio (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → e+g<=a+c+i → c<=a+e+g+i → h+j<=b+d+f → ¬i<=a+g → ¬f+h+j<=b+d → h+j<=b+d → ¬i<=a → ¬d+h<=b+f+j → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kb3 x9 (kb0 x9 x8))
  have w1 := kau (Y (kf3 x9)) x8
  have w2 := Y (k2r z x5 x1 x6 (fun r6 => kin z x0 x3 w1 x7 w0 r6 (Y (keD w0)) x4))
  have w3 := Y (kdn (Y (khE x8 x3)) x9)
  k5m (Y (k2b z (kfe x8) w3 w0 x2 (Y (k9 z x1 x0 w1 w0 x3 w2 w3)))) w2 x4

lemma kip (z : Gap a b c d e f g h i j) : ¬d<=b → ¬f+h+j<=b+d → h+j<=b+d+f → e+g<=a+c+i → h+j<=b+d → ¬h<=b+j → ¬d+h<=b+f+j → d<=b+f+h+j → ¬f+h<=b+d → ¬i<=a+g → ¬i<=c → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (k2r z x1 x3 x4 x11)
  have w1 := fun r2 => k9l r2 x11
  have w2 := Y (k2c z (Y (k1o z (kfT x5) x6 x2 (Y (khE x6 x2)) (Y (k8L x11)) (fun r7 => k1P z r7 (Y (kfs x6)) x10 x8 x11))) (Y (k5u w0)) x7 x6 x11)
  have w3 := kau w2 x6
  have w4 := fun rc => k5m rc w0 x9
  have w5 := Y (fun re => k1y z w4 w1 w3 x0 (Y (kaM w2 w3)) re w0)
  have w6 := Y (kdd (kd9 w2 x5) x4)
  k2b z (kfe x6) w6 w5 (Y (k8Z x11)) (Y (k9 z x3 w1 w3 w5 x2 w0 w6)) w4

lemma kiq (z : Gap a b c d e f g h i j) : ¬i<=e+g → h+j<=b+d+f → c+e+g<=a+i → ¬i<=g → ¬f+h<=b+d+j → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k4A x0)
  have w1 := kih z x1 x4 x5
  have w2 := khj x4 w1
  have w3 := Y (khS z x4 x1)
  have w4 := Y (k2v z x1 (kfT w2) (Y (kdX w2 (Y (kgk x1)))) w3 w0 x5 (Y (k4z x0)))
  have w5 := fun rf => kx z x4 (Y (kid z (Y (fun r3 => k7P r3 x2)) x4 x5 x1)) x3 w3 (Y (fun re => k4p re x0)) rf (Y (kgi w4))
  have w6 := kg0 x4
  have w7 := fun rh => k2t z x1 x2 x3 rh w6
  have w8 := fun ri => k7u w7 ri w5
  have w9 := k7t (fun rj => k7J rj w7) w5
  have w10 := k6L w5
  have w11 := Y (kip z (kio z x5 w0 (Y (k8Y x5)) x1 w8 w6 w4 w9 w1) w6 x1 w0 w4 w2 w1 (Y (kfI x4)) (kg7 x4) w8 w10)
  have w12 := kaG (kl z w11 w1 w10 (k5T w5))
  have w13 := Y (fun rt => kj z w1 w10 w11 w12 rt x2)
  keD w13 (fun ru => kin z x5 x1 w12 w9 w13 w11 ru w8)

lemma kir (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬d+f+h<=b+j → c+g<=a+e+i → ¬c+e+i<=a+g → g<=e+i → ¬d+f+h<=b → d+f+j<=b+h → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (keC x6)
  have w1 := Y (fun r2 => kC z x0 r2 x5 w0)
  have w2 := k1K z x2 x3 w1 x6 x4 x1 (Y (k5m w1 x7))
  have w3 := fun r7 => kE z x6 (kaq w2 w0) x0 w1 (keX w2) r7 x7
  k4X (fun r8 => k4O w1 r8 w3) x0 w3

lemma kis : ¬d+f+j<=b+h → h+j<=b+d+f → ¬h<=d+f → False := fun x0 x1 x2 =>
  kdN x2 (kdL x0 x2) x1

lemma kit (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬d+h<=b+f+j → ¬f+h<=b+d+j → e<=c+g+i → i<=c → g<=e → False := fun x0 x1 x2 x3 x4 x5 =>
  khj x2 x1 (Y (k21 z x0 x5 x1 x2 x3 (Y (k3o x5 x4))))

lemma kiu : ¬d+f+j<=b+h → ¬d+h<=b+f+j → d<=b → False := fun x0 x1 x2 =>
  kb3 x2 (kb0 x2 x1) x0

lemma kiv (z : Gap a b c d e f g h i j) : g<=c+e+i → ¬d+h<=b+f+j → c+g<=a+e+i → e<=c+g+i → ¬f+h<=b+d+j → ¬d+f+j<=b+h → i<=c → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := kit z x2 x1 x4 x3 x6
  k3D w0 x6 (fun r3 => k2f z x5 (kiu x5 x1) x1 x7 w0 r3 x0)

lemma kiw (z : Gap a b c d e f g h i j) : e+g<=c+i → j<=d → ¬d+h<=b+f+j → c+g<=a+e+i → c+e+g<=a+i → g<=c+e+i → g<=e+i → ¬f+h<=b+d+j → e+g+i<=a+c → ¬c+e+i<=a+g → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := fun r4 => kir z x8 (keq x2) x3 x9 x6 (keh x2) r4 x10
  have w1 := fun r7 => kiv z x5 x2 x3 (Y (k5v x10)) x7 w0 r7 (Y (fun r5 => k7P r5 x4))
  have w2 := Y (k9l x8)
  have w3 := Y (fun r9 => kj z x2 w1 w2 r9 w0 x4)
  kw z (kg0 x7) (Y (kfb (kaw w3 (kA z x2 (kiu w0 x2) (Y (k5u x10)) (Y (k9o x8)) w2 x3 (Y (k9n x8)) (k5f w1))))) (Y (fun rk => kl z w2 x2 w1 rk (Y (fun rj => kaG rj w3)))) x0 x10 x1 (kfK x7)

lemma kix (z : Gap a b c d e f g h i j) : ¬i<=g → h+j<=b+d+f → ¬f+h<=b+d+j → c<=a → False := fun x0 x1 x2 x3 =>
  have w0 := Y (k2D x0)
  have w1 := Y (k32 (Y (k8w x3)) x0)
  have w2 := k2o z x2 x1 w1 w0 x3
  have w3 := Y (fun r5 => k4p r5 w2)
  have w4 := fun r6 => kil z x2 r6 x1
  have w5 := Y (fun r8 => kgL z x1 w1 x2 w0 r8 x3)
  have w6 := Y (kiq z w2 x1 w5 x0 x2)
  have w7 := kiw z w3 (Y (khE w4 x1)) w4 w1 w5 (Y (k2I x0)) w0 x2 w6 (kik z w5 x1 x2)
  have w8 := kg0 x2
  k5A w7 (kim z w3 x0 x2 (fun re => k2t z x1 w5 x0 re w8) (Y (k4A w2)) x1 (Y (k4r w2)) (k8t (fun rh => kgF z w5 x1 x2 w8 rh x0))) (Y (k5E w7 w6))

lemma kiy (z : Gap a b c d e f g h i j) : ¬i<=g → ¬f+h<=b+d+j → h+j<=b+d+f → c+e+g<=a+i → False := fun x0 x1 x2 x3 =>
  have w0 := kix z x0 x2 x1
  have w1 := fun r4 => kil z x1 r4 x2
  have w2 := Y (kiq z (fun r9 => k4u r9 w0 x3) x2 x3 x0 x1)
  k5x w0 (Y (khg (Y (fun rd => k7P rd x3)) w2)) (kiw z (Y (fun r3 => k55 (Y (k7U x3)) r3 w0)) (Y (khE w1 x2)) w1 (Y (k7S x3)) x3 (Y (k2I x0)) (Y (k2D x0)) x1 w2 (kik z x3 x2 x1))

lemma kiz (z : Gap a b c d e f g h i j) : ¬i<=g → ¬f+h<=b+d+j → e+g<=c+i → h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  have w0 := kiy z x0 x1 x3
  have w1 := khC z w0 x3 x1
  have w2 := khj x1 (kih z x3 x1 w1)
  have w3 := Y (khS z x1 x3)
  kgi (Y (k2v z x3 (kfT w2) (Y (kdX w2 (Y (kgk x3)))) w3 (Y (k58 x2)) w1 (Y (k2R x0)))) (kx z x1 (Y (k9P w2)) x0 w3 x2 (Y (k7q w0)))

lemma kiA (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬f+h<=b+d+j → ¬i<=g → False := fun x0 x1 x2 =>
  have w0 := kih z x0 x1 (khC z (kiy z x2 x1 x0) x0 x1)
  have w1 := fun r6 => kiz z x2 x1 r6 x0
  have w2 := fun r8 => ky z (khj x1 w0) (Y (kgl x0)) x1 (k2W x2 w1) r8 w1
  have w3 := Y (kfs w0)
  have w4 := kg7 x1
  have w5 := k38 x2 (k37 x2 w2)
  have w6 := Y (fun re => k1P z (Y (k1F z w3 w4 w2)) w3 re w4 w5)
  k6z w6 (Y (fun rh => k1Q z (Y (kfG x1)) rh w5 (kfo w0))) (fun ri => k6H w6 ri w5)

lemma kiB (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → h+j<=b+d+f → False := fun x0 x1 =>
  have w0 := Y (kiA z x1 x0)
  have w1 := Y (khS z x0 x1)
  have w2 := fun r3 => kil z x0 r3 x1
  have w3 := Y (khE w2 x1)
  have w4 := kg0 x0
  have w5 := Y (k2n z w1 w4 x1 w0 (Y (kdz w3)))
  have w6 := khj x0 w2
  have w7 := kt z (kfT w6) x1 w4 w0 (Y (fun rc => k2P w0 rc (Y (k2O w1 w0)))) w5 w3
  k2E w0 (Y (ky z w6 (Y (kgl x1)) x0 w7 w5)) w7

lemma kiC (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → e<=c+g+i → g<=c+e+i → c+g<=a+e+i → ¬f+h<=b+d+j → i<=e+g → e<=a+c → e+g<=a+c+i → c+i<=a+e+g → e+i<=a+c+g → j<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := kiB z x4
  have w1 := Y (k4o x5 (Y (kL z w0 x9 x7 x8 x0 x6 (fun r3 => kaF r3 (Y (kdz x10)) w0))))
  have w2 := kdo x10 (kdq x10 w0)
  have w3 := kit z x3 w2 x4 x1 w1
  k3J (k3H w3 (kiv z x2 w2 x3 x1 x4 x0 w1)) w3 x3

lemma kiD (z : Gap a b c d e f g h i j) : e<=c+g+i → g<=c+e+i → c+g<=a+e+i → ¬f+h<=b+d+j → i<=e+g → e<=a+c → e+g<=a+c+i → c+i<=a+e+g → e+i<=a+c+g → ¬d+h<=b+f+j → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (k4o x4 (Y (kL z (kiB z x3) x8 x6 x7 x10 x5 (kak (Y (kcP x9)) (kiC z x10 x0 x1 x2 x3 x4 x5 x6 x7 x8)))))
  have w1 := kit z x2 x9 x3 x0 w0
  k3J (k3H w1 (kiv z x1 x9 x2 x0 x3 x10 w0)) w1 x2

lemma kiE (z : Gap a b c d e f g h i j) : i<=g → ¬h+j<=b+d+f → h<=b+d+f+j → g<=a+i → e+g<=a+c+i → ¬f<=d → d+h<=b+f+j → ¬f+h<=b+d → ¬h<=d+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r2 => kr z x6 x5 x7 x4 (Y (fun r1 => kdJ r1 x8)) x3 r2 x0)
  have w1 := Y (fun r3 => k2K r3 w0 x0)
  kO z x2 x1 w0 w1 x8 (Y (k2L w1 x0))

lemma kiF (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → e+g<=c+i → i<=g → False := fun x0 x1 x2 x3 =>
  have w0 := kiB z x1
  have w1 := k1W z (Y (k2X x3)) x2 w0
  have w2 := Y (k2E x3 x2)
  have w3 := Y (k58 x2)
  have w4 := Y (k54 x2)
  have w5 := Y (k36 x3)
  have w6 := Y (fun re => k2P x3 re (Y (k2O x0 x3)))
  have w7 := Y (k5r w2 w5)
  have w8 := Y (fun rg => kiD z (Y (k53 x2)) w4 x0 x1 (Y (k2V x3)) (Y (k51 x2 w5)) w3 w6 w7 rg w1)
  have w9 := Y (kiE z x3 w0 (Y (keB w1)) (Y (k5j x0 w2)) w3 (kgR x1 w8) w8 (kg7 x1))
  have w10 := fun rp => k25 z w6 (fun rm => kv z x1 rm w4 (Y (k2F x3 w2))) (Y (keQ w0)) w1 rp w2 (kai w0) w9
  have w11 := Y (k2x z w0 x0 w10 w3 (Y (kdO w9)) (fun rs => k9O (Y (khR z x1 w10 w7)) rs (kdI w0 w9)))
  k5b (Y (k5a w11 x0)) w10 w11

lemma kiG (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬i<=g → e<=c+i → h<=b+d+f+j → c+e<=a → d<=b+f → ¬j<=h → ¬f+h<=b+d+j → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r5 => khR z x7 r5 (Y (k5r x8 (Y (k5m x0 x8)))) x6)
  have w1 := Y (k2Y x4 x1)
  have w2 := fun r7 => kiy z x1 x7 r7 w1
  have w3 := Y (k9C x6)
  have w4 := kdg w3 (kdi w3 x7)
  have w5 := k25 z x0 (fun r8 => kfl r8 w2) (Y (keQ w2)) w4 w0 x8 (kai w2)
  have w6 := Y (kfC x7)
  have w7 := kdf w3 (kfL x7)
  k1N z (ka8 x6 (ka7 x6 x7)) (kO z x3 w2 w1 x4 w5) (Y (kdH w5)) (Y (k17 z w4 (Y (kgv z x2 w6 w4 x5 w7 w0 x6)) (Y (ks z (Y (kq z w4 w7 w0 x6 x5)) w6 x2)) x0 x1))

lemma kiH (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬f+j<=b+d+h → ¬h+j<=b+d+f → ¬d+f+h<=b+j → c+i<=a+e+g → ¬j<=h → d<=b+f → ¬e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k9l x0)
  kN z (fun r1 => kfl r1 x2) (Y (fun r7 => kL z x2 w0 (Y (k9i x0)) x4 (keJ x1) (Y (k9k x0)) r7 (k4R x7))) x1 x7 w0 (Y (fun r8 => khd z x3 x0 r8 x6 x5))

lemma kiI (z : Gap a b c d e f g h i j) : ¬j<=h → e+g<=a+c+i → ¬f+h<=b+d+j → c+e<=a+g+i → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => kid z x3 x2 x4 r1 x0
  have w1 := fun ra => khR z x2 x4 ra x0
  k2x z w0 (Y (k8L w1)) x4 x1 (Y (kbh (Y (fun r3 => k2j z (ket x2) w0 x4 r3 x1)) (Y (k9T x0)))) (fun rf => kaQ (k2w z (Y (kgX z x0 x4 x2 (Y (k8k x3)))) (fun rb => k8d rb w1) x3 (ka8 x0 (ka7 x0 x2))) rf (kdi (Y (k9C x0)) x2)) (k5h w1)

lemma kiJ (z : Gap a b c d e f g h i j) : d+h<=b+f+j → e<=c+i → ¬f+h<=b+d+j → e+g<=a+c+i → ¬i<=g → c+e<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := kil z x2 x0
  have w1 := fun r6 => k2p z x0 x2 r6 (k2h z (Y (kg9 x2)) w0) (Y (k2Y x5 x4))
  have w2 := Y (kiI z w1 x3 x2 (Y (k81 x5)))
  have w3 := ket x2
  have w4 := k9Z w1 w3
  have w5 := Y (kcj (kgR x2 x0))
  have w6 := Y (fun re => k8G re (Y (kq z (ka0 w4 w1) w4 w2 w1 w5)))
  kiH z w2 (ka8 w1 (ka7 w1 x2)) w0 w3 w6 w1 w5 (kiG z w6 x4 x1 (Y (kfw x0)) x5 w5 w1 x2)

lemma kiK (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬c+e+i<=a+g → e+g+i<=a+c → c+i<=a+e+g → ¬i<=g → d+j<=b+h → ¬h+j<=b+d+f → ¬d+f+h<=b+j → d<=b+f → ¬j<=h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := ka0 (k9Z x9 x7) x9
  k9X x9 (k25 z x3 (fun r2 => kfl r2 x6) (Y (keQ x6)) w0 x2 (Y (kiH z x2 x0 x6 x7 x3 x9 x8)) (kai x6)) (Y (kdV (fun ra => k1N z x0 x1 ra (Y (k17 z w0 (Y (fun r8 => ka2 r8 x5 x9)) x5 x3 x4))) (Y (kf9 x5))))

lemma kiL (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d+j<=b+h → c+g<=a+e+i → d+h<=b+f+j → e+g<=c+i → ¬f+h<=b+d+j → e+g+i<=a+c → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := kiF z x2 x5 x4
  have w1 := kiJ z x3 (Y (k52 x4)) x5 (Y (k58 x4)) w0
  have w2 := k2Z w1 w0
  have w3 := kil z x5 x3
  have w4 := ket x5
  have w5 := ki4 z (Y (kiK z x7 w2 x6 x0 w0 x1 w3 w4 (Y (kb1 (Y (kb2 x7)) x1)))) x3 x5 (k2h z (Y (kfa x1)) w3) w1
  have w6 := Y (kgQ x2 w5)
  have w7 := Y (k53 x4)
  have w8 := Y (k71 w5)
  have w9 := kav x1 (k20 z (fun ri => kfl ri w3) (kcf x1 (kfP x7)) (kfS w3) w6 w8 w7)
  k17 z (keJ x7) (Y (fun rq => k1M z w6 w8 w4 (Y (keQ w3)) x2 (Y (kaP w9 x3)) rq w7)) x1 x0 w0 (k1N z x7 w2 (Y (kaz w9)))

lemma kiM (z : Gap a b c d e f g h i j) : e+g+i<=a+c → d+h<=b+f+j → e+g<=c+i → ¬f+h<=b+d+j → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kil z x3 x1
  have w1 := Y (fun r3 => k8G r3 x4)
  have w2 := Y (kfC x3)
  have w3 := Y (k52 x2)
  have w4 := Y (ks z x4 w2 w3)
  have w5 := Y (k8D x4)
  have w6 := Y (kiL z w1 w4 w5 x1 x2 x3 x0)
  have w7 := Y (ki5 x3 w6)
  have w8 := Y (k9i x0)
  have w9 := kiF z w5 x3 x2
  have w10 := k2h z (Y (kg9 x3)) w0
  have w11 := ki4 z w7 x1 x3 w10 (kiJ z x1 w3 x3 w8 w9)
  have w12 := Y (kgQ w5 w11)
  have w13 := Y (k71 w11)
  have w14 := Y (k53 x2)
  have w15 := kgR x3 x1
  have w16 := k20 z (fun r2 => kfl r2 w0) w15 (kfS w0) w12 w13 w14
  have w17 := k1W z (Y (k7q (k2p z x1 x3 w7 w10))) x2 w0
  have w18 := kav w4 w16
  have w19 := Y (k9l x0)
  have w20 := kf z w2 x1 w6 (Y (kcj w15)) (Y (k2D w9)) w1 w19 w5 (Y (k99 (Y (kG z w19 w15 (kg7 x3) (Y (kgd w6)) w12 (Y (k9n x0)))))) (Y (k4S (Y (kL z w0 w19 w8 w1 w17 (Y (k9k x0)) w18)))) (Y (kd0 w16 (Y (kf8 w4))))
  kb3 (Y (fun rH => k1M z w12 w13 (ket x3) (Y (keQ w0)) w5 (Y (kaP w18 x1)) rH w14)) w20 w17

lemma kiN (z : Gap a b c d e f g h i j) : d+h<=b+f+j → c+g<=a+e+i → e+g<=c+i → ¬f+h<=b+d+j → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kiF z x1 x3 x2
  have w1 := kgR x3 x0
  have w2 := Y (kcj w1)
  have w3 := kil z x3 x0
  have w4 := fun r6 => kfl r6 w3
  have w5 := kiM z x4 x0 x2 x3
  have w6 := Y (khd z (ket x3) x4 w5 w2)
  have w7 := Y (k9i x4)
  have w8 := kiJ z x0 (Y (k52 x2)) x3 w7 w0
  have w9 := k2h z (Y (kg9 x3)) w3
  have w10 := ki4 z w6 x0 x3 w9 w8
  have w11 := k20 z w4 w1 (kfS w3) (Y (kgQ x1 w10)) (Y (k71 w10)) (Y (k53 x2))
  have w12 := keY w11
  have w13 := Y (k7r w10)
  have w14 := k1W z w13 x2 w3
  have w15 := Y (fun rp => kp z x0 w2 w14 (Y (kfC x3)) rp (k2p z x0 x3 w6 w9) w0 w12)
  k1A z (k2Z w8 w0) x1 w5 (Y (k2D w0)) (Y (kd0 w11 (Y (ka6 w6)))) w14 w4 x0 w2 w12 (Y (k4S (Y (kL z w3 (Y (k9l x4)) w7 w15 w14 (Y (k9k x4)) (kaC (Y (kfx w11)) (kx z x3 w6 w0 x1 x2 w13)))))) (Y (k33 w0 w15))

lemma kiO (z : Gap a b c d e f g h i j) : d+h<=b+f+j → c+g<=a+e+i → e+g<=c+i → ¬f+h<=b+d+j → j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kil z x3 x0
  have w1 := Y (k58 x2)
  have w2 := kiF z x1 x3 x2
  have w3 := ki4 z x4 x0 x3 (k2h z (Y (kaa x4)) w0) (kiJ z x0 (Y (k52 x2)) x3 w1 w2)
  have w4 := Y (kgQ x1 w3)
  have w5 := Y (k71 w3)
  have w6 := Y (k53 x2)
  have w7 := k20 z (fun r2 => kfl r2 w0) (kgR x3 x0) (kfS w0) w4 w5 w6
  have w8 := ket x3
  kaP (kaC (Y (kfx w7)) (kx z x3 x4 w2 x1 x2 (Y (k7r w3)))) x0 (fun rp => k1M z w4 w5 w8 (Y (keQ w0)) x1 rp (kbc (Y (fun rm => k2j z w8 w0 (kiN z x0 x1 x2 x3) rm w1)) w7) w6)

lemma kiP (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → e+g<=c+i → d+h<=b+f+j → False := fun x0 x1 x2 x3 =>
  have w0 := kiO z x3 x0 x2 x1
  have w1 := kiN z x3 x0 x2 x1
  k9Z w0 (ket x1) (Y (fun r8 => k18 z x3 (Y (kcj (kgR x1 x3))) w1 r8 (fun r7 => kiI z w0 (Y (k58 x2)) x1 r7 w1) w0))

lemma kiQ (z : Gap a b c d e f g h i j) : c+g<=a+e+i → e<=c+g+i → ¬f+h<=b+d+j → ¬c+e<=a+g+i → ¬d+h<=b+f+j → False := fun x0 x1 x2 x3 x4 =>
  khj x2 x4 (Y (k21 z x0 (Y (kgQ x0 x3)) x4 x2 x1 (Y (k71 x3))))

lemma kiR (z : Gap a b c d e f g h i j) : ¬i<=c → e+g<=c+i → ¬d+h<=b+f+j → g+i<=a+c+e → ¬h+j<=b+d+f → ¬c+e+g<=a → g<=e → ¬f+h<=b+d → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kfs x2)
  have w1 := Y (k1P z x3 w0 x0 x7)
  have w2 := fun r3 => k3l x6 r3 x0
  have w3 := Y (kG z w1 x8 x7 w0 x6 (Y (k3A x6 w1)))
  have w4 := Y (fun rc => k5V w2 rc w3)
  have w5 := Y (k4D w4 (kj z x2 x0 w1 (kaG (kl z w1 x2 x0 w2)) (k1W z (Y (fun r9 => k7t x5 r9 (Y (k3x x6 w3)))) x1 x4)))
  k4x (fun rg => k1L z w5 x4 rg (Y (kfr x2)) w4 (Y (k3C x6))) w4 w5

lemma kiS (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬h<=f → ¬i<=c → ¬h+j<=b+d+f → ¬d+f+h<=b+j → e+g<=c+i → ¬d<=b → f<=b+d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k58 x5)
  have w1 := fun r2 => khA x0 r2 x2
  have w2 := Y (fun r5 => k2a z x3 w0 r5 w1 (Y (kbf (Y (fun r3 => k2j z x4 x3 w1 r3 w0)) x7)))
  k1y z (fun ra => k4F (k4M w2 (k6M x2 x0)) ra (fun r7 => k4o r7 w2 x2)) w1 x1 x6 (Y (keQ x3)) (k1W z (Y (k7q x0)) x5 x3) (Y (fun r6 => k4R r6 w2))

lemma kiT (z : Gap a b c d e f g h i j) : ¬i<=a → ¬d+h+j<=b+f → d+f+j<=b+h → c<=a+e+g+i → j<=b → e+g<=c → False := fun x0 x1 x2 x3 x4 x5 =>
  k4O (Y (k2b z x1 x4 x2 x3 x5)) x5 x0

lemma kiU (z : Gap a b c d e f g h i j) : ¬h<=f → ¬h+j<=b+d+f → i<=a+c+e+g → ¬c+e+g<=a → e+g<=c+i → ¬d+h<=b+f+j → ¬i<=c → c+e+g<=a+i → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r1 => kj z x5 x6 x8 x0 r1 x7)
  have w1 := fun r2 => k1W z r2 x4 x1 w0
  have w2 := k7t x3 w1
  have w3 := Y (k1X z w0 x7 x2 (fun r6 => k4C r6 w1))
  have w4 := kiT z w2 (fun r4 => kfl r4 x1) w0 (Y (k7T x7)) w3
  k4X w4 (Y (fun rb => k2a z x1 (Y (k7W x7)) w4 rb (Y (kfX w3)))) w2

lemma kiV (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → g<=e → e+g<=c+i → False := fun x0 x1 x2 x3 =>
  have w0 := kiP z x0 x1 x3
  have w1 := fun r3 => kit z x0 w0 x1 (Y (k53 x3)) r3 x2
  have w2 := kiz z (kiF z x0 x1 x3) x1 x3
  have w3 := Y (k2k z x1 w2 (Y (k3R x2)))
  have w4 := kg7 x1
  have w5 := Y (k1P z w3 (Y (kfs w0)) w1 w4)
  have w6 := kl z w5 w0 w1 (fun rb => k3l x2 rb w1)
  have w7 := kaG w6
  have w8 := k2h z (Y (kg9 x1)) w2
  have w9 := fun rh => kiU z w7 w2 (Y (k9x w3)) w8 x3 w0 w1 rh w5
  kb3 (Y (fun rn => kiS z w9 w7 w1 w2 (ket x1) x3 rn (Y (kcF (Y (kiR z w1 x3 w0 w3 w2 w8 x2 w4)))))) w6 (k1W z (Y (k7q w9)) x3 w2)

lemma kiW (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬c+e+g<=a → e+g<=c+i → ¬h+j<=b+d+f → ¬d+f+h<=b+j → c+e<=a+g+i → ¬g<=e → g+i<=a+c+e → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kb3 x8 (kb0 x8 x0))
  k3P (Y (k3Q x6 x7)) x6 (kiU z (kau (Y (kf3 x8)) x0) x3 (Y (k9x x7)) x1 x2 x0 (kz z w0 x5 x4 x6 x7 x8) (Y (fun r4 => k7q r4 (fun r3 => k1W z r3 x2 x3 w0))))

lemma kiX (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → i<=a+c+e+g → ¬c+e+g<=a → e+g<=c+i → ¬h+j<=b+d+f → e+i<=a+c+g → ¬d+j<=b → d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := fun r1 => k1W z r1 x3 x4 x7
  kiU z (kap x7 x6) x4 x1 x2 x3 x0 (k6L w0) (Y (fun r2 => k7q r2 w0)) x5

lemma kiY (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → c+g<=a+e+i → e+g<=c+i → False := fun x0 x1 x2 =>
  have w0 := kiP z x1 x0 x2
  have w1 := kiz z (kiF z x1 x0 x2) x0 x2
  have w2 := k2h z (Y (kg9 x0)) w1
  have w3 := ket x0
  have w4 := Y (k53 x2)
  have w5 := Y (fun r8 => kiQ z x1 w4 x0 r8 w0)
  have w6 := fun r9 => kiV z x1 x0 r9 x2
  have w7 := Y (k2k z x0 w1 (Y (k8Q x1)))
  have w8 := kiW z w0 w2 x2 w1 w3 w5 w6 w7
  have w9 := Y (k3Q w6 w7)
  have w10 := Y (k3P w9 w6)
  have w11 := kiX z w0 (Y (k9x w7)) w2 x2 w1 w10 (keX w8)
  have w12 := Y (k54 x2)
  have w13 := fun rk => k2f z w11 w8 w0 w5 w6 rk w12
  have w14 := fun rn => kiv z w12 w0 x1 w4 x0 w11 rn w5
  have w15 := kaG (kl z w10 w0 w14 w13)
  kfB (kA z w0 w8 (Y (k3m w6)) w7 w10 x1 w9 (fun rl => k5d rl w13)) (kiS z (kj z w0 w14 w10 w15 w11) w15 w14 w1 w3 x2 w8)

lemma kiZ : g+i<=a+c+e → ¬c+g<=a+e+i → ¬i<=c → False := fun x0 x1 x2 =>
  k6Y x2 (k6S x2 x1) x0

lemma kj0 (z : Gap a b c d e f g h i j) : f<=d → i<=c → ¬f+h<=b+d → ¬c+g<=a+e+i → ¬d+h<=b+f+j → ¬h<=b → ¬d+f+h<=b+j → ¬h+j<=b+d+f → e+g<=a+c+i → ¬j<=d+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  k94 (Y (kF z (Y (fun r2 => k2j z x6 x7 r2 (fun r1 => kbj r1 x9) x8)) x2 (kch x5 x0) x1 x0)) (kB z x3 x5 x1 x4 (kca x9))

lemma kj1 (z : Gap a b c d e f g h i j) : ¬h<=b → e+i<=c+g → ¬h+j<=b+d+f → j<=d+f → ¬d+f+j<=b+h → g<=c+e+i → ¬d+h<=b+f+j → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k71 (fun r3 => k2f z x4 (kiu x4 x6) x6 r3 x7 x1 x5) (k1Z z x2 x7 x1 x3 x0)

lemma kj2 (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → g<=c+e+i → e+g<=a+c+i → g+i<=a+c+e → ¬f+h<=b+d+j → ¬d+h<=b+f+j → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kfT (khj x4 x5)
  have w1 := khO z x0 (fun r4 => k7S r4 x0) x4 x5
  have w2 := Y (kiZ x3 x0)
  have w3 := kg7 x4
  have w4 := Y (kj1 z w0 (Y (k5Q x0)) w1 (Y (kj0 z (Y (khI z w2 x5 w3 x3 w0 x0)) w2 w3 x0 x5 w0 (keq x5) w1 x2)) x6 x1 x5)
  kho z w2 w0 (kg0 x4) (Y (k3o w4 w2)) w4 x0 x5

lemma kj3 (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → d+f<=b+h+j → d+h<=b+f+j → ¬f<=d → ¬f+h<=b+d → ¬d+h+j<=b+f → e<=c+g+i → ¬h+j<=b → i<=c → g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := fun r1 => k3v x9 r1 x0
  have w1 := fun r2 => k3s x9 r2 w0
  have w2 := kH z x2 x0 w1 x3 x4 w0
  kq z (fun r9 => keK r9 w2) (kez w2) (Y (fun rc => k8Y rc (khT z w0 w1 x1 w2))) (k9S (Y (kfx (k20 z x5 x3 x7 x9 (Y (k3o x9 x8)) x6))) w2) (Y (kcj x3)) (fun rd => k8D rd x0)

lemma kj4 (z : Gap a b c d e f g h i j) : ¬g<=e → ¬h+j<=b+d+f → ¬f+h<=b+d → ¬c+g<=a+e+i → d+h<=b+f+j → ¬f<=d → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := k3H x0 x6
  have w1 := kH z x4 x3 x6 x5 x2 w0
  have w2 := Y (fun re => kq z (fun r6 => keK r6 w1) (kez w1) (Y (fun ra => k8Y ra (khT z w0 x6 (Y (keQ x1)) w1))) re (Y (kcj x5)) (k3I (k3G x0 (k87 x6)) x0))
  k1Z z x1 x0 (Y (k5Q x3)) (Y (k9D w2 (Y (kdJ w1)))) (fun rj => k9O w2 rj (kd4 (Y (kd5 x1)) w1)) (Y (k71 x6))

lemma kj5 (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬h+j<=b+d+f → j<=b+d+f+h → c+e<=a → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k2Y x3 r1 x0)
  k2L x3 w0 (k1C z w0 x3 x1 x2)

lemma kj6 (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → e+g<=c+i → False := fun x0 x1 =>
  have w0 := fun r1 => kiY z x0 r1 x1
  have w1 := fun r3 => khS z x0 r3 w0
  have w2 := Y (k58 x1)
  have w3 := Y (k2k z x0 w1 (Y (k59 x1)))
  have w4 := Y (fun r9 => kj2 z w0 (Y (k54 x1)) w2 w3 x0 r9 (k1W z (Y (k7s w0)) x1 w1))
  have w5 := fun ra => k7S ra w0
  have w6 := kgR x0 w4
  have w7 := kg7 x0
  have w8 := Y (kj4 z (kj3 z w0 (Y (keQ w1)) w4 w6 w7 (fun rg => kfl rg w1) (Y (k53 x1)) (kfS w1) (Y (kiZ w3 w0))) w1 w7 w0 w4 w6)
  have w9 := k23 z w4 x0 w5 (kj5 z w5 w1 (Y (kg9 x0))) w8
  khd z (ket x0) (Y (kiI z w9 w2 x0 w8)) (fun rp => k8D rp w0) (Y (kcj w6)) w9

lemma kj7 (z : Gap a b c d e f g h i j) : ¬g<=e → ¬f+h<=b+d+j → ¬c+g<=a+e+i → d+h<=b+f+j → False := fun x0 x1 x2 x3 =>
  have w0 := fun r1 => k7S r1 x2
  have w1 := fun r2 => khS z x1 r2 x2
  have w2 := kgR x1 x3
  have w3 := k23 z x3 x1 w0 (kj5 z w0 w1 (Y (kg9 x1))) (Y (kj4 z x0 w1 (kg7 x1) x2 x3 w2))
  have w4 := ket x1
  ka8 w3 (ka7 w3 x1) (Y (fun rf => k26 z w4 rf (fun rd => khd z w4 rd (fun rc => k8D rc x2) (Y (kcj w2)) w3) w3 (Y (fun re => k8L re x2))))

lemma kj8 (z : Gap a b c d e f g h i j) : ¬j<=h → e+g+i<=a+c → e+i<=a+c+g → d<=b+f → ¬f+h<=b+d+j → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (k9C x0)
  have w1 := kdg w0 (kdi w0 x4)
  have w2 := kil z x4 (Y (ka3 x0 x3))
  have w3 := kj6 z x4
  have w4 := Y (fun r9 => k4Z r9 w3)
  have w5 := Y (fun rb => kL z w2 x2 (Y (k9i x1)) w4 w1 (Y (k9k x1)) rb (k4Q w3))
  have w6 := fun rc => kfl rc w2
  have w7 := k25 z w4 w6 (Y (keQ w2)) w1 x1 (Y (fun rh => kN z w6 w5 (ka8 x0 (ka7 x0 x4)) rh x2 (Y (fun rg => khd z (ket x4) x1 rg x3 x0)))) (kai w2)
  kaJ w5 w7

lemma kj9 (z : Gap a b c d e f g h i j) : c+e<=a+g+i → ¬f+h<=b+d+j → j<=h → d+h<=b+f+j → False := fun x0 x1 x2 x3 =>
  have w0 := kia z x1 x3 (Y (ki8 z x1 x3 x0 x2)) x2
  have w1 := Y (kaa x2)
  have w2 := k2h z w1 w0
  kj5 z (k2p z x3 x1 x2 w2) w0 w1 (Y (fun r5 => ki4 z x2 x3 x1 w2 r5 x0))

lemma kja (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬g<=e → d+h<=b+f+j → False := fun x0 x1 x2 =>
  have w0 := Y (fun r1 => kj7 z x1 x0 r1 x2)
  have w1 := fun r3 => kj9 z (Y (fun r2 => kgQ w0 r2 x1)) x0 r3 x2
  have w2 := Y (k3P (Y (k3Q x1 (Y (k2k z x0 (kil z x0 x2) (Y (k8Q w0)))))) x1)
  kj8 z w1 (Y (fun rc => k26 z (ket x0) (ka8 w1 (ka7 w1 x0)) rc w1 w2)) w2 (Y (kcj (kgR x0 x2))) x0

lemma kjb (z : Gap a b c d e f g h i j) : ¬j<=h → d<=b+f → ¬f+h<=b+d+j → e+g+i<=a+c → False := fun x0 x1 x2 x3 =>
  kj8 z x0 x3 (Y (k9l x3)) x1 x2

lemma kjc (z : Gap a b c d e f g h i j) : d+h<=b+f+j → ¬f+h<=b+d+j → c+e<=a+g+i → False := fun x0 x1 x2 =>
  have w0 := kil z x1 x0
  have w1 := fun r5 => kj9 z x2 x1 r5 x0
  have w2 := fun r7 => ki5 x1 r7 w1
  have w3 := k26 z (ket x1) w2 (kjb z w1 (Y (fun r9 => ka4 w1 r9 (Y (kfC x1)))) x1) w1
  have w4 := Y (fun rh => k1P z (Y (k2k z x1 w0 (Y (k3R (Y (fun r2 => kja z x1 r2 x0)))))) (Y (fun rg => kaE rg (k2w z (Y (keQ w0)) (fun re => k8d re w3) x2 w2))) rh (kg7 x1) w3)
  k6H w4 (Y (k6z w4 x2)) w3

lemma kjd (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬j<=h → d+h<=b+f+j → False := fun x0 x1 x2 =>
  have w0 := Y (kc4 (kc5 x0) (Y (fun r2 => k9P r2 x1)))
  kjb z x1 w0 x0 (Y (fun r8 => k18 z x2 w0 r8 (kdf (Y (k9C x1)) (kfL x0)) (kjc z x2 x0) x1))

lemma kje (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → h<=b+d → False := fun x0 x1 =>
  kbg (Y (kbq x0 x1)) x1 (kiB z x0)

lemma kjf (z : Gap a b c d e f g h i j) : ¬f<=d → ¬f+h<=b+d+j → ¬e+g+i<=a+c → c+g<=a+e+i → j<=h → ¬c+e<=a+g+i → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kiB z x1
  have w1 := Y (k1Q z (Y (kcm x0)) x5 x6)
  have w2 := kje z x1
  have w3 := fun re => k20 z (fun r9 => kfl r9 w0) x0 (kfS w0) (Y (kgQ x3 x5)) (Y (k71 x5)) re (Y (k9K x4 w1))
  k1H z (fun r8 => k2x z w0 x3 x2 r8 (Y (kfq w1)) (kfV w2) (k5h x6)) (Y (fun rg => k65 rg w3)) x1 w0 w2 (Y (k49 w3))

lemma kjg (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬e+g<=a+c+i → c+g+i<=a+e → False := fun x0 x1 x2 =>
  have w0 := k1H z x1 x2 x0 (kiB z x0) (kje z x0)
  k4k w0 (k4j (fun r4 => k7W r4 x1) w0) x2

lemma kjh : e+g<=a+c+i → ¬c+e<=a+g+i → ¬g<=c → False := fun x0 x1 x2 =>
  k6o x2 (k6l x2 x1) x0

lemma kji (z : Gap a b c d e f g h i j) : c+g<=a+e+i → g+i<=c+e → ¬d+f+h<=b+j → d<=b+j → g<=e → ¬f<=d → c+i<=a+e+g → i<=e+g → ¬c+e+i<=a+g → ¬e+g<=c → e+i<=a+c+g → e+g<=a+c+i → g<=c+i → ¬h<=b+d+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  have w0 := Y (k3C x4)
  have w1 := Y (kG z x10 x5 (kg8 x13) (Y (kgg x13)) x4 (Y (k3A x4 x10)))
  have w2 := fun r8 => kgk r8 x13
  have w3 := Y (fun ra => kL z w2 x10 x11 x6 ra (Y (k6t x12 w1)) (kaW x13) x9)
  k6a (k1M z x4 x1 x2 (Y (keR x13)) x0 x3 (k1K z x0 x8 x6 w3 w0 x2 (Y (k99 w1)))) (fun rf => k1L z x7 w2 x6 (Y (fun re => keJ re w3)) rf w0) (Y (k98 w1))

lemma kjj (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬e+g+i<=a+c → ¬f+h<=b+d+j → j<=h → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kiB z x2
  have w1 := Y (k8D x4)
  have w2 := ket x2
  have w3 := Y (kgQ w1 x0)
  have w4 := kiV z w1 x2 w3
  have w5 := k4Q w4
  have w6 := Y (fun r8 => kjg z x2 r8 x4)
  have w7 := k2a z w0 w6 w5 x1
  have w8 := kcr (Y (kbo (Y (fun rb => k2j z w2 w0 x1 rb w6)))) w7
  have w9 := Y (kji z w1 (Y (k71 x0)) w2 (Y (kf6 w7)) w3 w8 (Y (fun re => k8G re x4)) (Y (k4p w4)) (k87 x0) w5 (Y (kjf z w8 x2 x1 w1 x3 x0)) w6 (Y (k6i (Y (kjh w6 x0)))))
  have w10 := Y (k2x z w0 w1 x1 w6 w9 (kfV (kje z x2)))
  k5b (Y (k5a w10 w1)) x1 w10

lemma kjk (z : Gap a b c d e f g h i j) : ¬f<=d → ¬f+h<=b+d+j → ¬c+e<=a+g+i → e<=c+g+i → d<=b+j → j<=f → j<=h → g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := kiB z x1
  have w1 := Y (k71 x2)
  have w2 := k20 z (fun r2 => kfl r2 w0) x0 (kfS w0) x7 w1 x3
  have w3 := fun rc => k1M z x7 w1 (ket x1) (Y (keQ w0)) rc x4 (kbc x5 w2) x3
  have w4 := Y (fun rl => kB z w3 (fun rf => kdR w0 rf (Y (kbj x5))) (Y (khr x2 (Y (fun rj => k1Q z (Y (kcm x0)) x2 rj (fun ri => k9K x6 ri w2))))) rl (kc8 x0) (Y (k3N x7)))
  k3v x7 (Y (fun rn => kH z w4 w3 x2 x0 (kg7 x1) rn (Y (kd3 (Y (kd0 w2 (Y (ka6 x6)))))))) w3

lemma kjl (z : Gap a b c d e f g h i j) : ¬g<=e → ¬c+e<=a+g+i → ¬f+h<=b+d+j → ¬f<=d → False := fun x0 x1 x2 x3 =>
  have w0 := k3J (k3H x0 x1) x0
  have w1 := kj7 z x0 x2 w0
  kcc (kc8 x3) w1 (Y (fun r9 => khI z (Y (fun r6 => k6O x1 r6 (Y (k3y x0)))) w1 (kg7 x2) (Y (k8g x1)) r9 w0 x3))

lemma kjm (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → j<=h → ¬f+h<=b+d+j → ¬e+g+i<=a+c → e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kiB z x2
  have w1 := Y (fun r3 => k2j z (ket x2) w0 x3 r3 x4)
  have w2 := k2a z w0 x4 (k4Q (kj6 z x2)) x3
  have w3 := kcr (Y (kbo w1)) w2
  kjl z (kjk z w3 x2 x0 (Y (k65 (kjj z x0 x3 x2 x1))) (Y (kf6 w2)) w1 x1) x0 x2 w3

lemma kjn (z : Gap a b c d e f g h i j) : g<=e → g+i<=a+c+e → ¬f+h<=b+d+j → g+i<=c+e → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => k3v x0 r1 x4
  have w1 := fun r2 => k3s x0 r2 w0
  have w2 := Y (kho z (Y (kiZ x1 x4)) (kfV (kje z x2)) (kg0 x2) x3 x0 x4)
  kgR x2 w2 (Y (fun re => kH z w2 x4 w1 re (kg7 x2) w0 (Y (fun r7 => khT z w0 w1 (Y (keQ (fun r5 => khS z x2 r5 x4))) r7 (Y (k50 (kj6 z x2)))))))

lemma kjo (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬f+h<=b+d+j → j<=h → g<=e → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (k71 x0)
  have w1 := Y (kjn z x3 (Y (k8g x0)) x1 w0)
  have w2 := Y (k65 (kjj z x0 x4 x1 x2))
  have w3 := Y (kiQ z w1 w2 x1 x0)
  have w4 := kgR x1 w3
  have w5 := Y (kjf z w4 x1 x4 w1 x2 x0)
  have w6 := kiB z x1
  have w7 := k20 z (khb z (k7P x0) x1) w4 (kfS w6) x3 w0 w2
  have w8 := kjm z x0 x2 x1 x4
  have w9 := ket x1
  have w10 := Y (k28 z x2 x1 w5 w8)
  k1K z w1 (k87 x0) (Y (fun rn => k8U rn w8)) w10 (Y (k3C x3)) w9 (Y (k99 (Y (kG z w5 w4 (kg7 x1) (Y (kfn (fun rh => k9K x2 rh w7))) x3 (Y (k3A x3 w5)))))) (Y (fun ru => k1M z x3 w0 w9 (Y (keQ w6)) w1 (Y (kaP (kap w10 (keY w7)) w3)) ru w2))

lemma kjp (z : Gap a b c d e f g h i j) : j<=h → ¬e+g+i<=a+c → ¬f+h<=b+d+j → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 =>
  have w0 := fun r1 => kjo z x3 x2 x0 r1 x1
  have w1 := Y (k8g x3)
  have w2 := k3H w0 x3
  have w3 := kja z x2 w0
  have w4 := k1B z (Y (kjl z w0 x3 x2)) (Y (k8Y x1)) w2 (k3J w2 w0) w3
  khJ z (Y (k28 z x0 x2 (Y (k3P (Y (k3Q w0 w1)) w0)) (kjm z x3 x0 x2 x1))) w1 x1 w3 (Y (fun r8 => k3E w0 r8 (Y (k71 x3)))) (keZ w4) (fun rg => kf4 rg w4)

lemma kjq (z : Gap a b c d e f g h i j) : ¬e+g<=a+c+i → ¬e+g+i<=a+c → ¬g<=e → e+i<=a+c+g → j<=h → ¬f+h<=b+d+j → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (k28 z x4 x5 x3 x0)
  have w1 := Y (k1F z (Y (keK w0)) (kg7 x5) x0)
  have w2 := fun r8 => kz z w0 (Y (kjp z x4 x1 x5)) (ket x5) x2 w1 r8 x6
  keX w2 (Y (fun r9 => khJ z w0 w1 x1 (kja z x5 x2) x6 r9 w2))

lemma kjr (z : Gap a b c d e f g h i j) : f<=b+d → ¬h+j<=b+d+f → ¬e+g<=c → ¬e+g+i<=a+c → ¬d+f+h<=b+j → e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 x5 =>
  kbf (Y (fun r1 => k2j z x4 x1 x3 r1 x5)) x0 (k2a z x1 x5 x2 x3)

lemma kjs : ¬c+g+i<=a+e → ¬e+g<=a+c+i → g<=a → False := fun x0 x1 x2 =>
  k5O (k5J x2 x1) x0 x2

lemma kjt (z : Gap a b c d e f g h i j) : ¬h<=f → ¬e+g+i<=a+c → ¬e+g<=a+c+i → j<=h → ¬f+h<=b+d+j → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k1F z (Y (fun r1 => kaE r1 x0)) (kg7 x4) x2)
  have w1 := kjs (kjg z x4 x2) x2
  have w2 := Y (k3P (Y (k3Q x5 w0)) x5)
  k1R z w1 (k6X (kjq z x2 x1 x5 w2 x3 x4) w1) (Y (k7p w1 w0)) (kfo (kja z x4 x5)) w0 (Y (keC (Y (k28 z x3 x4 w2 x2)))) x0

lemma kju (z : Gap a b c d e f g h i j) : j<=h → ¬f+h<=b+d+j → ¬e+g+i<=a+c → f<=d → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kcF x3)
  have w1 := kaB w0 (kje z x1)
  have w2 := kjr z w0 (kiB z x1) (k4Q (kj6 z x1)) x2 (ket x1)
  have w3 := Y (kjt z w1 x2 w2 x0 x1)
  have w4 := Y (k3v w3 (Y (k3s w3 (Y (kjp z x0 x2 x1)))))
  have w5 := kjg z x1 w2
  have w6 := Y (k65 w5)
  have w7 := fun rf => kgR x1 rf x3
  have w8 := Y (kcG x3)
  have w9 := kg7 x1
  have w10 := Y (k1F z w8 w9 w2)
  have w11 := kjs w5 w2
  have w12 := kcp x1 x3
  keC (Y (k28 z x0 x1 (Y (k1P z w10 w8 (fun rg => kit z w4 w7 x1 w6 rg w3) w9)) w2)) (fun ru => k1R z w11 (k76 (fun ro => k21 z w4 w3 w7 x1 w6 ro w12) (k3w w3 w11)) (Y (k7p w11 w10)) (kcK (Y (kcs x3)) w12) w10 ru w1)

lemma kjv (z : Gap a b c d e f g h i j) : ¬e+g<=a+c+i → ¬d+h<=b+f → j<=h → ¬f+h<=b+d+j → f<=b+d+h → ¬i<=c → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := kg7 x3
  have w1 := Y (k1F z x4 w0 x0)
  have w2 := kjs (kjg z x3 x0) x0
  have w3 := Y (k1R z w2 (k6X x5 w2) (Y (k7p w2 w1)) x1 w1 (Y (keC (Y (k28 z x2 x3 (Y (k1P z w1 x4 x5 w0)) x0)))))
  kam w3 (Y (fun rf => kak (Y (kcP (kj9 z (Y (kjp z x2 (fun rb => k9i rb x0) x3)) x3 x2))) rf w3)) (kdC (kiB z x3))

lemma kjw (z : Gap a b c d e f g h i j) : j<=h → ¬f+h<=b+d+j → ¬e+g<=a+c+i → False := fun x0 x1 x2 =>
  have w0 := fun r1 => k9i r1 x2
  have w1 := Y (kjp z x0 w0 x1)
  have w2 := kj9 z w1 x1 x0
  have w3 := kfo w2
  have w4 := Y (kfs w2)
  have w5 := Y (kjv z x2 w3 x0 x1 w4)
  have w6 := kg7 x1
  have w7 := kjg z x1 x2
  kjq z x2 w0 (kit z (Y (fun rc => kI z w3 w6 w5 (Y (k1F z w4 w6 x2)) (kjs w7 x2) rc (kju z x0 x1 w0))) w2 x1 (Y (k65 w7)) w5) (Y (k6H w5 (Y (k6z w5 w1)))) x0 x1 w5

lemma kjx (z : Gap a b c d e f g h i j) : e<=c+g+i → i<=c → g+i<=a+c+e → ¬d+j<=b → ¬d+h<=b+f+j → ¬e+g+i<=a+c → c+e<=a+g+i → c+g<=a+e+i → g<=c+e+i → ¬f+h<=b+d+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (fun r1 => kiv z x8 x4 x7 x0 x9 r1 x1 x6)
  keq x4 (Y (fun r4 => kz z w0 x6 r4 (kit z x7 x4 x9 x0 x1) x2 (Y (khJ z w0 x2 x5 x4 x1 x3)) x1))

lemma kjy (z : Gap a b c d e f g h i j) : e<=a+g+i → ¬h+j<=b+d+f → f+j<=b+d+h → ¬e<=c+g+i → False := fun x0 x1 x2 x3 =>
  k1L z (Y (fun r1 => k4r r1 x3)) x1 (Y (fun r3 => k67 r3 x3)) x2 (Y (fun r2 => k6a x3 r2 x0)) (Y (k3T x3))

lemma kjz (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬e+g+i<=a+c → c+e<=a+g+i → ¬f+h<=b+d+j → e+g<=a+c+i → ¬f<=d → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kiB z x3
  have w1 := Y (k2k z x3 w0 (Y (k9q x4)))
  have w2 := Y (fun re => khI z x6 x0 (kg7 x3) w1 (kcw x5 (kfo x0)) re x5)
  kjx z (Y (kjy z (Y (k8j x2)) w0 (Y (kfr x0)))) x6 w1 (kf2 (k2a z w0 x4 (k4Q (kj6 z x3)) x1)) x0 x1 x2 w2 (Y (k7n (kj5 z (k6y x6 (k6G x6 x1)) w0 (Y (kfu x0))) (Y (kgA w2 x4)))) x3

lemma kjA (z : Gap a b c d e f g h i j) : ¬i<=c → ¬h<=f → g+i<=a+c+e → d+f<=b+h → ¬d+h<=b+f → ¬g<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  k1R z x5 (k6X x0 x5) (Y (k7p x5 x2)) x4 x2 x3 x1

lemma kjB (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → j<=b+d+f+h → ¬g<=e+i → c+g<=a+i → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k2D r1 x2)
  have w1 := Y (k43 x3 x2)
  k2L w1 w0 (k1C z w0 w1 x0 x1)

lemma kjC (z : Gap a b c d e f g h i j) : j<=h → ¬f+h<=b+d+j → ¬e+g+i<=a+c → False := fun x0 x1 x2 =>
  have w0 := kiB z x1
  have w1 := kju z x0 x1 x2
  have w2 := Y (kjp z x0 x2 x1)
  have w3 := kj9 z w2 x1 x0
  have w4 := Y (kjw z x0 x1)
  have w5 := kjz z w3 x2 w2 x1 w4 w1
  have w6 := Y (k2k z x1 w0 (Y (k9q w4)))
  have w7 := Y (fun rb => kiZ w6 rb w5)
  have w8 := fun rd => k2x z w0 w7 x2 w4 rd (kcc (kc8 w1) w3) (k5f w5)
  have w9 := kj6 z x1
  have w10 := Y (k4p w9)
  have w11 := Y (fun rg => k4Z rg w9)
  have w12 := Y (kfr w3)
  have w13 := k4Q w9
  have w14 := k2a z w0 w4 w13 x2
  have w15 := Y (kjA z w5 (fun rl => kaD rl w12 w14) w6 (Y (fun rm => keN rm w8)) (kfo w3))
  have w16 := Y (k6Q w5 w15)
  have w17 := Y (fun rq => kjB z w0 (Y (kaa x0)) rq w16)
  have w18 := fun rr => k1L z w10 w0 w11 w12 rr w17
  have w19 := Y (k4l w18 (Y (k56 w9 w15)))
  kji z w7 (Y (k4a w19 (Y (k6m w18 w15)))) (ket x1) (Y (kf6 w14)) (Y (k2U (fun ry => k2M w18 ry w16) w19)) w1 w11 w10 (k3V w18 w17) w13 (Y (k1P z w6 (Y (kfs w3)) w5 (kg7 x1))) w4 (Y (k6w w18 (Y (kgA w7 w4)))) w8

lemma kjD (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → ¬j<=h → False := fun x0 x1 =>
  khj x0 (kjd z x0 x1) (Y (fun r1 => k9P r1 x1))

lemma kjE (z : Gap a b c d e f g h i j) : f<=b+d+h → ¬f<=d → e+g<=a+c+i → d+h<=b+f+j → ¬c+e+g<=a+i → g<=a+i → ¬f+h<=b+d → i<=a+c → e+i<=a+c+g → g<=e → ¬e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := kr z x3 x1 x6 x2 x0 x5 x4
  k35 w0 (k34 w0 x10) (Y (kG z x8 x1 x6 x0 x9 x7))

lemma kjF (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬d+h+j<=b+f → d+f<=b+h+j → c+i<=a+e+g → ¬h+j<=f → ¬f<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := fun r3 => k25 z x3 x1 x2 (fun r2 => keK r2 x5) x0 r3 x4 (Y (kdJ x5))
  k5A w0 (kN z x1 (Y (kaE x5)) (fun r5 => kgd r5 x5) w0 (Y (k9l x0))) (Y (k5E w0 x0))

lemma kjG (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → d+h<=b+f+j → False := fun x0 x1 =>
  have w0 := kil z x0 x1
  have w1 := fun r2 => kfl r2 w0
  have w2 := kj6 z x0
  have w3 := Y (fun r5 => kja z x0 r5 x1)
  have w4 := kjc z x1 x0
  have w5 := Y (fun r7 => kjd z x0 r7 x1)
  have w6 := Y (kjo z w4 x0 w5 w3)
  have w7 := Y (fun ra => k4Z ra w2)
  have w8 := Y (kjF z w6 w1 (Y (keQ w0)) w7 (kai w0))
  have w9 := kgR x0 x1
  have w10 := Y (kjw z w5 x0)
  have w11 := k7P w4
  have w12 := kg7 x0
  have w13 := Y (kgA (Y (khP z (Y (ka6 w5)) x1 w9 w12 w4 w1 w3)) w10)
  have w14 := Y (k9n w6)
  have w15 := Y (k9l w6)
  have w16 := Y (k55 (Y (kjE z w8 w9 w10 x1 w11 w13 w12 w14 w15 w3)) w2)
  have w17 := fun rp => k1L z (Y (k4p w2)) w0 w7 rp w16 (Y (k3C w3))
  have w18 := k2W (kr z x1 w9 w12 w10 w8 w13 w11) w2
  kN z w1 (Y (fun rw => kaz rw (fun rv => k1N z w17 (k87 w4) rv (Y (k5z w18 (Y (kG z w15 w9 w12 w8 w3 w14))))))) w17 w18 w15 (Y (k3b w16 (Y (k3g w4 w16))))

lemma kjH (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → g<=e → False := fun x0 x1 x2 =>
  have w0 := kiV z x0 x1 x2
  have w1 := kjG z x1
  have w2 := fun r8 => k1L z (Y (k4p w0)) (kiB z x1) (Y (fun r3 => k4Z r3 w0)) (Y (kfr w1)) r8 (Y (k3C x2))
  have w3 := Y (kjC z (Y (kjD z x1)) x1)
  have w4 := kg7 x1
  have w5 := k4V w2 (k4Q w0)
  have w6 := Y (k6T w5 w3)
  k5S (fun rm => kit z x0 w1 x1 rm w6 x2) (Y (fun rl => k5V rl w2 (Y (kG z (Y (k9l w3)) (fun rh => kF z w3 w4 (kfo w1) w6 rh w5) w4 (Y (kfs w1)) x2 (Y (k9n w3))))))

lemma kjI (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬f+h<=b+d+j → g<=e+i → False := fun x0 x1 x2 =>
  have w0 := kjH z x0 x1
  have w1 := kja z x1 w0
  have w2 := kiY z x1 x0
  have w3 := Y (k4p w2)
  have w4 := Y (kjD z x1)
  have w5 := Y (kjC z w4 x1)
  have w6 := Y (fun rb => k4Z rb w2)
  have w7 := fun rj => k1L z w3 (kiB z x1) w6 (Y (kfr w1)) rj x2
  kir z w5 (ket x1) x0 (k3V w7 x2) x2 (kek x1) (Y (kiD z (Y (k3n w0)) (Y (k42 x2)) x0 x1 w3 (Y (k9k w5)) (Y (kjw z w4 x1)) w6 (Y (k60 (Y (k3m w0)) (Y (k4X (k4Q w2) w5)))) w1)) (Y (k5x w7 (Y (khg (Y (fun rk => kgQ x0 rk w0)) w5))))

lemma kjJ (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → c+g<=a+e+i → False := fun x0 x1 =>
  have w0 := Y (kjC z (Y (kjD z x0)) x0)
  have w1 := kjH z x1 x0
  have w2 := kja z x0 w1
  have w3 := kjI z x1 x0
  have w4 := Y (fun rb => k2e z (Y (kfr w2)) x1 (Y (k44 (Y (fun r9 => k46 x1 r9 w3)) w3)) rb w1)
  have w5 := kiB z x0
  have w6 := kjB z w5 (Y (kg9 x0)) w3
  have w7 := Y (khA (fun rg => k7Q rg w6) w0)
  have w8 := Y (k2k z x0 w5 (Y (k8Q x1)))
  have w9 := fun rl => kz z w4 (Y (fun ri => kgQ x1 ri w1)) (ket x0) w1 w8 rl w7
  have w10 := kiY z x0 x1
  have w11 := kE z w4 (kaq w9 (Y (keC w4))) w0 (Y (fun rq => k4Z rq w10)) (keX w9) (Y (k4X (k4Q w10) w0))
  kck (fun rw => kF z w0 (kg7 x0) (kfo w2) w7 rw (k5w (k8o w6) w11)) (kA z w2 w9 (Y (k3m w1)) w8 (Y (fun rz => k3Y rz w3)) x1 (Y (k3Q w1 w8)) (k5c w11))

lemma kjK (z : Gap a b c d e f g h i j) : ¬f+h<=b+d+j → False := fun x0 =>
  have w0 := kjG z x0
  have w1 := kjJ z x0
  have w2 := kfo w0
  have w3 := kg7 x0
  have w4 := Y (kjD z x0)
  have w5 := Y (kjC z w4 x0)
  have w6 := fun r7 => k7S r7 w1
  have w7 := Y (k9o w5)
  have w8 := Y (kj2 z w1 (Y (khm z w2 w1 w3 w5 (kj5 z w6 (kiB z x0) (Y (kg9 x0))))) (Y (kjw z w4 x0)) w7 x0 w0)
  have w9 := Y (khA w6 w5)
  have w10 := kje z x0
  have w11 := Y (khI z w9 w0 w3 w7 (kfV w10) w1)
  have w12 := Y (kF z w5 w3 w2 w9 w11)
  have w13 := kj6 z x0
  have w14 := Y (k4J (fun ru => k4H ru w13) w12)
  have w15 := fun rw => k3v rw w14 w1
  keX (fun ry => kz z w8 (Y (fun rx => k3H w15 rx w14)) (ket x0) w15 w7 ry w9) (Y (fun rs => kE z w8 (kaj w11 (kde w10)) w5 (Y (fun rp => k4Z rp w13)) rs (Y (k4X (k4Q w13) w5)) (Y (fun rn => k5w (k8q w1) rn w12))))

lemma kjL (z : Gap a b c d e f g h i j) : f<=d → ¬d+h<=b+f → e+g+i<=a+c → ¬d+f+h<=b → d+f+j<=b+h → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (fun r2 => kC z x2 r2 x3 (Y (keC x4)))
  have w1 := fun r5 => kY z w0 (Y (kjK z)) x5 r5 x0 (Y (keH x4)) x1
  k32 (Y (k33 w1 w0)) w1 x5

lemma kjM : c+i<=a+e+g → ¬c+g<=a+e+i → ¬i<=g → False := fun x0 x1 x2 =>
  k33 x2 x0 (fun r1 => k32 r1 x2 x1)

lemma kjN : e+g<=a+c+i → ¬c+g<=a+e+i → ¬e<=c → False := fun x0 x1 x2 =>
  k5F x0 x2 (k5B x2 x1)

lemma kjO (z : Gap a b c d e f g h i j) : e<=c → ¬d+f+j<=b+h → e+g+i<=a+c → c+i<=a+e+g → ¬h+j<=b+d+f → h<=d+f → False := fun x0 x1 x2 x3 x4 x5 =>
  k25 z x3 (fun r1 => kfl r1 x4) (Y (keQ x4)) x1 x2 x0 (kai x4) x5

lemma kjP (z : Gap a b c d e f g h i j) : ¬g+i<=e → c+i<=a+e+g → ¬d+h+j<=b+f → ¬d+f<=b+h+j → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  k3g x4 (Y (fun r1 => kP z x2 x3 r1 x4 x1)) x0

lemma kjQ (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬c+e+g<=a+i → ¬d+f+j<=b+h → c+i<=a+e+g → h<=d+j → j<=f+h → ¬d+h<=b+f+j → e+i<=c+g → e+g+i<=a+c → h<=d+f → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := kiu x2 x6
  have w1 := k3d x10
  have w2 := Y (kjP z w1 x3 (kfe x6) (kgO z w1 x8 x0 x9 x1))
  have w3 := k2f z x2 w0 x6 w2 x10 x7
  have w4 := Y (fun rc => kU z x3 w2 x5 x2 (Y (kjK z)) (fun rb => kbt w0 rb x5) (Y (k7l w3)) rc x1 x4)
  have w5 := Y (k7i w3)
  k2d z (ke8 x2) (Y (k24 z x0 (Y (fun r8 => k2I r8 w3)) w5 w4)) (Y (k82 w4)) w5 (fun rf => k42 rf w3)

lemma kjR (z : Gap a b c d e f g h i j) : f<=d → c+i<=a+e+g → ¬d+h<=b+f+j → e+g+i<=a+c → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjN (Y (k9i x3)) x4)
  have w1 := kfo x2
  have w2 := fun r6 => kY z x1 (Y (kjK z)) x4 (Y (kjM x1 x4)) x0 r6 w1
  have w3 := Y (fun r7 => kdG r7 w2)
  have w4 := kfe x2
  have w5 := fun ra => kjL z x0 w1 x3 (keh x2) ra x4
  have w6 := fun re => kf5 re w2
  have w7 := Y (kjQ z (Y (fun rb => kjO z w0 w5 x3 x1 rb w3)) (fun rc => k7S rc x4) w5 x1 (Y (kdh w2)) (Y (kh z w6 (k7C x4) (fun rf => kfE rf w2) x3)) x2 (Y (k5Q x4)) x3 w3)
  have w8 := Y (fun ro => kP z w4 ro (k3u w7 (k8K x4)) (fun rn => k3s w7 rn (fun rm => k3v w7 rm x4)) x1)
  kac w8 w6 (Y (fun rp => k25 z x1 w4 w8 w5 x3 w0 rp w3))

lemma kjS (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬f<=d → False := fun x0 x1 =>
  kcC x1 (kcx x1 x0) (Y (kjK z))

lemma kjT (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬c+e<=a+g+i → h+j<=b+d+f → d+f<=b+h+j → c+i<=a+e+g → ¬d+h<=b+f+j → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (kis x6 x2)
  have w1 := kfe x5
  have w2 := kiu x6 x5
  have w3 := fun r5 => k25 z x4 w1 x3 x6 x0 r5 (kac x3 w2) w0
  have w4 := Y (k9i x0)
  have w5 := Y (fun ra => k5A w3 ra (Y (kS z x0 w0 x3 x2)))
  have w6 := Y (kjK z)
  kJ z (Y (kh z w2 (k7z x1) (fun rd => k1g z w6 w4 rd w5 w3) x0)) w6 (keq x5) x1 (Y (fun r7 => kjN w4 r7 w3)) (fun rb => kM z x2 w1 (k7P x1) rb w5)

lemma kjU (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → h+j<=b+d+f → d+f<=b+h+j → c+i<=a+e+g → ¬d+h<=b+f+j → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (kjT z x5 x0 x1 x2 x3 x4)
  have w1 := keh x4
  have w2 := Y (kjL z (Y (kjS z x4)) (kfo x4) x5 w1 w0)
  have w3 := Y (k9i x5)
  have w4 := kir z x5 (keq x4) w2 (k87 x0) (Y (k47 (k12 z x5 x1 (k7P x0) x2) (Y (kgA w2 w3)))) w1 w0
  k5E w4 x5 (k5A w4 (fun rg => k1g z (Y (kjK z)) w3 (Y (keG w0)) rg w4))

lemma kjV (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬c+e<=a+g+i → c<=a → h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  k3b x2 (Y (k3g x1 x2)) (kM z x3 x0 (k7P x1) x2)

lemma kjW (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬e+g+i<=a+c → g+i<=a+c+e → ¬j<=f+h → False := fun x0 x1 x2 x3 =>
  have w0 := kbD x0 x3
  kK z x1 w0 x3 x2 (kbF x3 w0)

lemma kjX (z : Gap a b c d e f g h i j) : d+f<=b+h+j → c+i<=a+e+g → h+j<=b+d+f → ¬d+h<=b+f+j → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (k8g x4)
  have w1 := kjU z x4 x2 x0 x1 x3
  have w2 := keq x3
  have w3 := Y (kjW z w2 w1 w0)
  have w4 := Y (kjK z)
  have w5 := fun r8 => kJ z w3 w4 w2 x4 r8 (fun r3 => kjV z (kfe x3) x4 r3 x2)
  have w6 := fun rd => kY z x1 w4 w5 (Y (kjM x1 w5)) (Y (kjS z x3)) rd (kfo x3)
  have w7 := Y (k1O z (Y (kiZ w0 w5)) w1 w0 (fun re => kf5 re w6) (kar x0 (fun rg => kbx w3 rg w6)) x0 (fun rf => keH rf w6))
  k5g (k5b w7 w1) w7 w5

lemma kjY : c+e<=a+g+i → c+i<=a+e+g → ¬c<=a+g → False := fun x0 x1 x2 =>
  k4m (k4e x0 x2) x2 x1

lemma kjZ (z : Gap a b c d e f g h i j) : j<=f+h → c+e<=a+g+i → c+i<=a+e+g → ¬c+e<=a → ¬c+e+g<=a+i → ¬d+f+h<=b+j → ¬d<=b+f+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kjY x1 x2 (fun r4 => kU z x2 x1 x0 (fun r1 => keH r1 x6) (Y (kjK z)) x5 r4 x3 x4 (Y (kdh x6)))

lemma kk0 (z : Gap a b c d e f g h i j) : c+e<=a+g+i → c+i<=a+e+g → ¬c+e+g<=a+i → ¬d+f+h<=b+j → j<=f+h → ¬c+e<=a → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (kjK z)
  have w1 := kU z x1 x0 x4 x6 w0 x3 (Y (kjY x0 x1)) x5 x2
  kdj w1 x6 (Y (kdl w0 w1))

lemma kk1 (z : Gap a b c d e f g h i j) : c+e<=a+g+i → h+j<=b+d+f → d+f<=b+h+j → ¬c+e+g<=a+i → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  khg x0 x4 (k12 z x4 x1 x3 x2)

lemma kk2 (z : Gap a b c d e f g h i j) : c+g<=a+e+i → c+i<=a+e+g → h+j<=b+d+f → d+f+j<=b+h → ¬c+g+i<=a+e → ¬e+g+i<=a+c → ¬d+h<=b+f+j → ¬c+e+i<=a+g → g<=e+i → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := k1K z x0 x7 x1 x3 x8 (keq x6) (Y (k36 x9))
  have w1 := Y (kjK z)
  have w2 := Y (fun rc => k2 z x4 (Y (k1i z x1 w1 x3 (Y (ka2 w0 (Y (keE x3)))))) w1 (Y (keG x3)) (Y (kjS z x6)) rc (k9e (k1I z x5 w0 x3 x6)))
  k5p w2 (Y (k5j x0 w2)) (kd z x2 w2 x1 (kaq w0 (Y (keC x3))) x3 x9)

lemma kk3 (z : Gap a b c d e f g h i j) : c+g<=a+e+i → d+f+j<=b+h → c+i<=a+e+g → ¬e+g+i<=a+c → ¬d+h<=b+f+j → ¬c<=a → ¬i<=g → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k46 x0 x5)
  have w1 := k1K z x0 (k3V x5 w0) x2 x1 w0 (keq x4) (Y (k5m x2 x7))
  have w2 := Y (k1i z x2 (Y (kjK z)) x1 (Y (ka2 w1 (Y (keE x1)))))
  k3z (Y (k3K (k30 x6 x5) w2)) (Y (k5k x7 w2)) (k5s x7 (k1I z x3 w1 x1 x4))

lemma kk4 : ¬d+f+h<=b+j → d+f+j<=b+h → ¬j<=h → False := fun x0 x1 x2 =>
  ka0 (k9Z x2 x0) x2 x1

lemma kk5 (z : Gap a b c d e f g h i j) : d+j<=b+f+h → c+i<=a+e → f<=d → ¬c+g+i<=a+e → ¬e<=c → False := fun x0 x1 x2 x3 x4 =>
  k5A x4 x3 (Y (k2 z x3 x1 (Y (kjK z)) x0 x2 x4))

lemma kk6 (z : Gap a b c d e f g h i j) : d+f+j<=b+h → h+j<=b+d+f → c+i<=a+e+g → ¬c+g+i<=a+e → ¬e+g+i<=a+c → ¬d+h<=b+f+j → ¬c<=a → c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k46 x7 x6)
  have w1 := kk3 z x7 x0 x2 x4 x5 x6 (kk2 z x7 x2 x1 x0 x3 x4 x5 (k3V x6 w0) w0)
  have w2 := Y (kjK z)
  k5A w1 x3 (Y (k2 z x3 (Y (k1i z x2 w2 x0 (Y (kk4 (keq x5) x0)))) w2 (Y (keG x0)) (Y (kjS z x5)) w1))

lemma kk7 (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → c+i<=a+e+g → ¬d+h<=b+f+j → ¬c<=a → c+e<=a+g+i → j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := fun r1 => k82 r1 x4
  have w1 := k4u (Y (k4F x4 x2)) x4
  have w2 := keq x3
  have w3 := kk6 z (Y (kk0 z x5 x2 w1 w2 x6 w0)) x1 x2 (k3h x4 (k3a x5 x4)) x0 x3 x4
  kjM x2 w3 (fun rd => kY z x2 (Y (kjK z)) w3 rd (Y (kjS z x3)) (Y (kjZ z x6 x5 x2 w0 w1 w2)) (kfo x3))

lemma kk8 (z : Gap a b c d e f g h i j) : d+f<=b+h+j → c+i<=a+e+g → ¬d+h<=b+f+j → h+j<=b+d+f → ¬c<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjX z x0 x1 x3 x2)
  have w1 := kk1 z w0 x3 x0 (k4u (Y (k4F x4 x1)) x4)
  have w2 := kk7 z w1 x3 x1 x2 x4 w0
  have w3 := keq x2
  kW z (Y (k8X x1)) (fun r8 => kjW z w3 w1 r8 w2) (k9V w2) (kbF w2 (kbD w3 w2)) (kbE w2 (keV x2))

lemma kk9 : ¬d+h+j<=b+f → d+f+j<=b+h → h<=f → False := fun x0 x1 x2 =>
  kas x2 x0 (Y (fun r1 => kap x1 r1 x2))

lemma kka (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+i<=a+e+g → h+j<=b+d+f → c+g<=a+e+i → ¬h<=f → i<=g → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k5p x6 (Y (k5j x3 x6)) (kd z x2 x6 x1 x4 x0 x5)

lemma kkb (z : Gap a b c d e f g h i j) : c<=a → ¬d+h+j<=b+f → f<=d → c+i<=a+e+g → h+j<=b+d+f → ¬d+f+h<=b+j → d+f+j<=b+h → i<=g → ¬d+h<=b+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kjK z)
  have w1 := kka z x6 x3 x4 (Y (fun r4 => kY z x3 w0 r4 x7 x2 (Y (keH x6)) x8)) (kk9 x1 x6) x7
  have w2 := Y (kk4 x5 x6)
  have w3 := Y (keG x6)
  have w4 := Y (fun r9 => kk5 z w3 (Y (k1i z x3 w0 x6 w2)) x2 r9 w1)
  k7N (Y (fun rd => k2z z x1 w0 x5 (Y (kcs x2)) (Y (fun rc => k9V rc w2)) rd (Y (fun ra => kM z x4 x1 ra x0 w4)))) (fun re => k1g z w0 re w3 w4 w1)

lemma kkc (z : Gap a b c d e f g h i j) : ¬d+f+h+j<=b → j<=b+d+f+h → h+j<=b+d+f → c<=a → ¬d+h+j<=b+f → c+g+i<=a+e → ¬e<=c → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (fun r1 => kM z x2 x4 r1 x3 x5)
  have w1 := Y (fun r5 => k2K r5 w0 x7)
  k2g z x5 x1 (fun r4 => k1g z (Y (kjK z)) (Y (k7W w0)) r4 x5 x6) (fun r8 => kR z x5 x0 x3 r8 (Y (k24 z x2 x7 (Y (k2L w1 x7)) w1)))

lemma kkd (z : Gap a b c d e f g h i j) : f+j<=b+d+h → c+g<=a+e+i → ¬d+f+j<=b+h → ¬c+g+i<=a+e → c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (k2e z x0 x1 x4 x2)
  k3t (Y (k3q w0 x4)) x3 w0

lemma kke (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬d+h<=b+j → i<=a+c+e+g → ¬d<=b → ¬j<=f+h → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 =>
  kW z x2 (fun r1 => kjW z x0 x5 r1 x4) (k9V x4) (kbF x4 x3) (kbE x4 x1)

lemma kkf (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → c+i<=a+e+g → c+e<=a+g+i → j<=f+h → ¬d+f+h<=b+j → ¬c+e<=a → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kk0 z x2 x1 (fun r1 => k2K x5 r1 x6) x4 x3 x5 x0

lemma kkg (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → c<=a → c+i<=a+e+g → c+e<=a+g+i → ¬d+h<=b+f+j → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kfe x5
  have w1 := keq x5
  have w2 := fun r5 => kkb z x2 w0 (Y (kjS z x5)) x3 x1 w1 r5 x6 (kfo x5)
  have w3 := Y (fun ra => kkf z w2 x3 x4 (Y (fun r9 => kke z w1 (keV x5) (Y (k39 x6)) (kiu w2 x5) r9 x0)) w1 ra x6)
  have w4 := Y (k2L w3 x6)
  have w5 := kea x5
  have w6 := Y (k3W x2 (Y (k2d z w5 (Y (k24 z x1 x6 w4 w3)) x2 w4)))
  have w7 := Y (kfr x5)
  have w8 := Y (fun rj => kkc z w5 (Y (kgn x1)) x1 x2 w0 (Y (fun rh => kkd z w7 w6 w2 rh w4)) rj x6)
  have w9 := Y (k2e z w7 w6 w4 w2)
  k5o w8 x0 (Y (k6A (Y (k48 (Y (k2C w9 x6)) w8)) (Y (k3p w9 w3))))

lemma kkh (z : Gap a b c d e f g h i j) : j<=f+h → j<=b+d+f+h → c<=a → ¬d+f+h+j<=b → h+j<=b+d+f → ¬i<=g → ¬d+f+h<=b+j → ¬d+h+j<=b+f → f<=d+j → ¬e+g+i<=a+c → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (fun r1 => kM z x4 x7 r1 x2 x10)
  have w1 := Y (kjK z)
  have w2 := Y (k1g z w1 (Y (k7W w0)) (Y (fun r8 => k2g z x10 x1 r8 (fun r7 => kR z x10 x3 x2 r7 (Y (k2t z x4 w0 x5 (Y (k7J (Y (fun r4 => k2z z x7 w1 x6 x8 x0 r4 w0))))))))) x10)
  k5o w2 x9 (Y (k5i w2 x10))

lemma kki (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → h+j<=b+d+f → f+j<=b+d+h → ¬i<=g → c+i<=a+e+g → f<=d → ¬e+g+i<=a+c → ¬d+h+j<=b+f → c<=a → ¬d+f+h+j<=b → ¬d+f+h<=b+j → j<=f+h → c+e<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  have w0 := Y (k2Y x12 x3)
  have w1 := Y (k2B z x9 x8 w0 (Y (k2t z x1 w0 x3 x12)))
  have w2 := Y (kjK z)
  have w3 := Y (fun r6 => k2z z x7 w2 x10 (Y (kcs x5)) x11 r6 w0)
  have w4 := Y (k4t w3 w1)
  have w5 := k3t w4 x0
  have w6 := Y (fun re => k2e z x2 (Y (k32 (Y (k84 x12)) x3)) (Y (fun rd => k3G w5 rd w4)) re w5)
  have w7 := Y (keG w6)
  k9 z (Y (fun rl => k37 x3 rl (Y (k86 x12)))) x6 (kk9 x7 w6) w6 x1 (Y (kk5 z w7 (Y (k4w w1 (Y (k7K w3)))) x5 x0)) (Y (kbM w7 (Y (k8 z x2 w2 w7 x4 w0 (Y (kcF x5)) x3)))) (fun rj => k4o w1 rj (k6x w3 (k91 x6)))

lemma kkj (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → h+j<=b+d+f → f<=d → c+i<=a+e+g → ¬d+h+j<=b+f → ¬d+f+h<=b+j → c+e<=a+g+i → f+j<=b+d+h → ¬i<=g → c<=a → ¬d+f+h+j<=b → j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (kcs x2)
  have w1 := kkh z x11 (Y (kbI x11)) x9 x10 x1 x8 x5 x4 w0 x0
  have w2 := kki z w1 x1 x7 x8 x3 x2 x0 x4 x9 x10 x5 x11
  have w3 := Y (kjK z)
  have w4 := Y (kk0 z x6 x3 (k2z z x4 w3 x5 w0 x11 (fun r6 => k7J r6 w2)) x5 x11 w2)
  have w5 := Y (k1i z x3 w3 w4 (Y (kk4 x5 w4)))
  have w6 := Y (kk5 z (Y (keG w4)) w5 x2 w1)
  have w7 := fun ri => k9 z (Y (k5p w6 (Y (k2R x8)))) x0 (kk9 x4 w4) w4 x1 w6 ri (k4P x0 (Y (k5k w6 w5)))
  kdN (fun rj => kdE w4 rj w7) w7 x1

lemma kkk (z : Gap a b c d e f g h i j) : c+e<=a+g+i → c+i<=a+e+g → h+j<=b+d+f → c<=a → ¬d+h<=b+f+j → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := keq x4
  have w1 := kkj z x5 x2 (Y (kjS z x4)) x1 (kfe x4) w0 x0 (Y (kfr x4)) (kkg z x5 x2 x3 x1 x0 x4) x3 (kea x4)
  kbD w0 w1 (Y (fun ra => kke z w0 (keV x4) (Y (k8X x1)) ra w1 x5))

lemma kkl (z : Gap a b c d e f g h i j) : e<=c → ¬d+h+j<=b+f → d+f<=b+h+j → e+g+i<=a+c → ¬d+f+h<=b+j → c+i<=a+e+g → j<=d → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  kaY (Y (kaX x7)) x6 (k25 z x5 x1 x2 (fun r3 => kk4 x4 r3 (k9V x7)) x3 x0 (fun r4 => kae r4 x7))

lemma kkm (z : Gap a b c d e f g h i j) : c+e<=a → c<=a → ¬d+f+h+j<=b → c+e+g<=a+i → h+j<=b+d+f → ¬d+f+h<=b+j → e<=c → ¬d+h<=b+f → c+i<=a+e+g → ¬d+h+j<=b+f → f<=d → d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := fun r1 => kkb z x1 x9 x10 x8 x4 x5 x11 r1 x7
  have w1 := Y (k2t z x4 x3 w0 x0)
  have w2 := fun rc => ki z x5 rc (Y (fun rb => k2W w0 rb x6)) w1 (Y (kbJ (Y (k8 z (Y (fun r4 => keJ r4 x11)) (Y (kjK z)) (Y (keG x11)) x8 x3 (Y (kcF x10)) w0)) (Y (keF x11))))
  k4C (Y (k2B z x2 x1 x3 w1)) w2

lemma kkn (z : Gap a b c d e f g h i j) : d+f<=b+h+j → c+i<=a+e+g → h+j<=b+d+f → ¬d+h<=b+f+j → e<=c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjX z x0 x1 x2 x3)
  have w1 := Y (kk8 z x0 x1 x3 x2)
  have w2 := Y (kkk z w0 x1 x2 w1 x3)
  have w3 := Y (fun r4 => kk1 z w0 x2 x0 r4 w2)
  have w4 := kfe x3
  have w5 := Y (kjS z x3)
  have w6 := keq x3
  have w7 := kkm z (Y (k7J (Y (fun rc => k2z z w4 (Y (kjK z)) w6 (Y (kcs w5)) (Y (kkl z x4 w4 x0 w2 w6 x1 (Y (khE x3 x2)))) rc w3)))) w1 (kea x3) w3 x2 w6 x4 (kfo x3) x1 w4 w5
  kac x0 (kiu w7 x3) (Y (fun ri => k25 z x1 w4 x0 w7 w2 x4 ri (Y (kis w7 x2))))

lemma kko (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h<=b+f+j → h+j<=b+d+f → d+f<=b+h+j → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kjX z x3 x0 x2 x1)
  have w1 := Y (kk8 z x3 x0 x1 x2)
  have w2 := Y (kkk z w0 x0 x2 w1 x1)
  have w3 := Y (fun r4 => kk1 z w0 x2 x3 r4 w2)
  have w4 := kfe x1
  have w5 := Y (kjK z)
  have w6 := kkn z x3 x0 x2 x1
  have w7 := Y (fun rc => k5A w6 rc (Y (k5E w6 w2)))
  have w8 := fun rd => k1g z w5 (Y (k9i w2)) rd w7 w6
  have w9 := Y (kfu x1)
  have w10 := kea x1
  have w11 := fun rl => k2t z x2 w3 (kkc z w10 w9 x2 w1 w4 w7 w6) rl (kR z w7 w10 w1 (Y (k2g z w7 w9 w8)))
  k2z z w4 w5 (keq x1) (Y (kcs (Y (kjS z x1)))) (Y (kh z (kiu (fun re => keG re w8) x1) (k7x w11) w8 w2)) (fun rp => k7J rp w11) w3

lemma kkp (z : Gap a b c d e f g h i j) : c+e+g<=a+i → h+j<=b+d+f → ¬d+f+h+j<=b → j<=b+d+f+h → ¬e<=c → ¬d+h+j<=b+f → ¬d<=b → ¬d+f+h<=b+j → ¬d+h<=b+j → i<=a+c+e+g → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (kke z x7 x8 x9 x6 x10)
  have w1 := Y (fun r3 => k5A x4 r3 (Y (k5E x4 w0)))
  have w2 := kbF x10 x6
  have w3 := Y (fun r6 => kh z x6 r6 w2 w0 x10)
  have w4 := Y (fun r7 => k7A r7 w3)
  kR z w1 x2 w4 (Y (k2g z w1 x3 w2)) (Y (k2t z x1 x0 (kkc z x2 x3 x1 w4 x5 w1 x4) (Y (fun r9 => k7x r9 w3))))

lemma kkq (z : Gap a b c d e f g h i j) : ¬e<=c → h+j<=b+d+f → c+i<=a+e+g → ¬d+h<=b+f+j → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kfe x3
  have w1 := Y (kjK z)
  have w2 := kea x3
  have w3 := Y (kgn x1)
  have w4 := keq x3
  have w5 := Y (fun re => k2z z w0 w1 w4 (Y (kcs (Y (kjS z x3)))) (Y (kkp z x4 x1 w2 w3 x0 w0 (khi w0 (kko z x2 x3 x1)) w4 (keV x3) (Y (k8X x2)))) re x4)
  have w6 := Y (k7L w5)
  have w7 := Y (fun ri => k5A x0 ri (Y (k5E x0 (Y (kkk z (Y (fun r1 => k7P r1 x4)) x2 x1 w6 x3)))))
  k2t z x1 x4 (kkc z w2 w3 x1 w6 w0 w7 x0) (Y (k7J w5)) (kR z w7 w2 w6 (Y (k2g z w7 w3 (fun rk => k1g z w1 (Y (k7W x4)) rk w7 x0))))

lemma kkr (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬e<=c → ¬d+f<=b+h+j → j<=b+d+f+h → c+i<=a+e+g → h+j<=b+d+f → ¬c+e+g<=a+i → ¬d+h+j<=b+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (fun r2 => k5A x1 r2 (Y (k5E x1 x0)))
  have w1 := fun r7 => kM z x5 x7 x6 r7 w0
  k3a (Y (fun r8 => kP z x7 x2 w1 r8 x4)) w1 (Y (k2g z w0 x3 (fun r5 => k1g z (Y (kjK z)) (Y (k9i x0)) r5 w0 x1)))

lemma kks (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → c+i<=a+e+g → h+j<=b+d+f → ¬d+f<=b+h+j → ¬d+h+j<=b+f → False := fun x0 x1 x2 x3 x4 =>
  kjV z x4 x0 (Y (fun r1 => kP z x4 x3 r1 x0 x1)) x2

lemma kkt (z : Gap a b c d e f g h i j) : e+g+i<=a+c → h+j<=b+d+f → c+i<=a+e+g → ¬d+h<=b+f+j → ¬e<=c → False := fun x0 x1 x2 x3 x4 =>
  kfe x3 (Y (kkr z x0 x4 (kko z x2 x3 x1) (Y (kgn x1)) x2 x1 (kkq z x4 x1 x2 x3)))

lemma kku (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → ¬d<=b → ¬j<=f+h → e+g+i<=a+c → False := fun x0 x1 x2 x3 =>
  kbF x2 x1 (Y (fun r1 => kh z x1 x0 r1 x3 x2))

lemma kkv (z : Gap a b c d e f g h i j) : e+g+i<=a+c → c+i<=a+e+g → c+e<=a+g+i → ¬d+f+h<=b+j → ¬d+f+j<=b+h → ¬d<=b → f+j<=b+d+h → c+g<=a+e+i → h+j<=b+d+f → c<=a → ¬d+h+j<=b+f → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (fun r3 => kk0 z x2 x1 x11 x3 (Y (fun r2 => kku z (k7w x11) x5 r2 x0)) r3 x4)
  k2Y w0 (fun r6 => k2L w0 r6 (kkd z x6 x7 x4 (kM z x8 x10 x11 x9))) x11

lemma kkw (z : Gap a b c d e f g h i j) : c+e<=a → h+j<=b+d+f → f+j<=b+d+h → c+g<=a+e+i → e<=c → i<=g → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (k2L x0 x5)
  have w1 := Y (k2e z x2 x3 w0 (fun r1 => keD r1 x6))
  k3o w1 (Y (k3l w1 (Y (k2F x5 x4)))) (kk z (Y (k5v x4)) (Y (k24 z x1 x5 w0 x0)) x6)

lemma kkx (z : Gap a b c d e f g h i j) : ¬g+i<=c+e → e+i<=a+c+g → c+e+g<=a+i → ¬d+f+j<=b+h → ¬d+h<=b+f+j → g<=e → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := fun r1 => k3o x5 r1 x0
  kl z x1 x4 w0 (fun r4 => k3l x5 r4 w0) (Y (fun r3 => kaG r3 (Y (fun r2 => kj z x4 w0 x1 r2 x3 x2))))

lemma kky (z : Gap a b c d e f g h i j) : e<=c → e+i<=a+c+g → h+j<=b+d+f → ¬d+h<=b+f+j → ¬d+f<=b+h+j → c+e+g<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k7J x5)
  have w1 := Y (kfr x3)
  have w2 := Y (k7M x5)
  have w3 := Y (fun r5 => k7I r5 x5)
  have w4 := Y (k2t z x2 w3 (fun r4 => kkw z w0 x2 w1 w2 x0 r4 x4) w0)
  have w5 := fun r9 => keD r9 x4
  have w6 := kkx z (kk z (Y (k5v x0)) w4 x4) x1 w3 w5 x3
  k3G w6 (fun rb => k2e z w1 w2 rb w5 w6) (Y (k4t x5 (Y (k2B z (kea x3) (Y (k7L x5)) w3 w4))))

lemma kkz (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h<=b+f+j → c<=a → h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  have w0 := kfe x1
  have w1 := Y (fun r2 => kjV z w0 r2 x2 x3)
  have w2 := Y (kkk z w1 x0 x3 x2 x1)
  have w3 := keq x1
  have w4 := kko z x0 x1 x3
  have w5 := khi w0 w4
  have w6 := Y (kjS z x1)
  have w7 := kky z (Y (kkt z w2 x3 x0 x1)) (Y (k9l w2)) x3 x1 w4
  have w8 := fun rh => k2z z w0 (Y (kjK z)) w3 (Y (kcs w6)) rh w7 (Y (kkv z w2 x0 w1 w3 (fun r6 => keD r6 w4) w5 (Y (kfr x1)) (Y (kjR z w6 x0 x1 w2)) x3 x2 w0))
  kbF w8 w5 (Y (fun rj => kh z w5 (k7v w7) rj w2 w8))

lemma kkA (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+h<=b+f+j → c+i<=a+e+g → False := fun x0 x1 x2 =>
  have w0 := kko z x2 x1 x0
  have w1 := fun r3 => kkz z x2 x1 r3 x0
  have w2 := kfe x1
  have w3 := keq x1
  have w4 := fun ra => kk0 z (Y (fun r5 => kP z w2 w0 w1 r5 x2)) x2 (k4u (Y (k4F w1 x2)) w1) w3 ra (fun r6 => k82 r6 w1) (fun r2 => keD r2 w0)
  have w5 := khi w2 w0
  kku z (k7A w1) w5 w4 (Y (kke z w3 (keV x1) (Y (k8X x2)) w5 w4))

lemma kkB (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → ¬d+f+h<=b+j → ¬j<=f+h → j<=d → False := fun x0 x1 x2 x3 =>
  have w0 := kbD x1 x2
  have w1 := kbF x2 w0
  have w2 := Y (k8Y (fun r5 => kh z w0 (k7D x0) w1 r5 x2))
  kfH (fun r7 => k1p z w1 x0 w2 r7 (Y (fun r1 => kbA x2 r1 x3))) (k1m z w2 x0 w1)

lemma kkC (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+f+h+j<=b → ¬c+e+i<=a → ¬c+i<=a → ¬d+f+h<=b+j → ¬d+h+j<=b+f → f<=d+j → j<=f+h → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r2 => k2z z x5 (Y (kjK z)) x4 x6 x7 r2 x8)
  k2B z x1 (Y (k7L w0)) x8 (Y (k2t z x0 x8 (k2J w0 x2) (Y (k7J w0)))) (fun r6 => k4t w0 r6 x3)

lemma kkD : ¬c+e+g<=a+i → ¬c+i<=a+e+g → c<=a → False := fun x0 x1 x2 =>
  k4D x2 x0 (k4x x1 x2)

lemma kkE (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → ¬c+i<=a+e+g → ¬d+h<=b+f+j → ¬c+e+g<=a+i → ¬i<=g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r3 => k1U z x1 x3 (Y (kjK z)) x0 x4 r3 (Y (kjS z x2)))
  kcc (kc7 w0 x0) x2 w0

lemma kkF : f+h+j<=b+d → d+j<=b+f+h → ¬j<=b → False := fun x0 x1 x2 =>
  kbY (fun r1 => kbM x1 r1 x2) x2 x0

lemma kkG (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → i<=c+e+g → ¬c+i<=a+e+g → ¬c<=a → ¬d+f+h<=b+j → f+h+j<=b+d → c<=a+e+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := ki z x4 x1 (Y (k4Z x2)) x5
  have w1 := Y (kkF x5 (Y (fun r3 => k1m z x6 x2 r3 x5)))
  have w2 := Y (fun rd => k71 rd (kk z (Y (k67 x2)) x5 (kd6 w0 (Y (kd7 w0 x5)))))
  have w3 := k2y z (kdg (Y (fun r7 => kdl (Y (kjK z)) r7 w0)) w0) w2 x2 x3
  have w4 := Y (kaR w3 w1)
  have w5 := Y (fun rl => k1n z (Y (kg2 x5)) w4 w2 (Y (kg4 x5)) (k8a x2) rl w3)
  have w6 := Y (k3s w5 w2)
  k2A z x0 (Y (kbm w0 w1)) (Y (kaA w4 w1)) (k8p x3) w2 (Y (k3v w5 w6)) (k8G x2) w6

lemma kkH (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+h<=b+f+j → ¬f+h+j<=b+d → False := fun x0 x1 x2 =>
  have w0 := kkA z x0 x1
  have w1 := keq x1
  have w2 := Y (khE x1 x0)
  have w3 := Y (kkE z x2 w0 x1 (kkC z x0 (ked x2) (k7Z w0) (k8u w0) w1 (kfe x1) (Y (kcs (Y (kjS z x1)))) (Y (fun ra => kkB z w0 w1 ra w2))))
  k2O (Y (khK z w3 x2 w2 (fun rd => kdp w2 rd x2) x0 (Y (k36 w3)) w0)) w3 (k2P w3 w0)

lemma kkI (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → h+j<=b+d+f → False := fun x0 x1 =>
  have w0 := keq x0
  have w1 := Y (kkH z x1 x0)
  have w2 := kkA z x1 x0
  have w3 := kfe x0
  have w4 := kkC z x1 (kea x0) (k7Z w2) (k8u w2) w0 w3 (Y (kcs (Y (kjS z x0)))) (Y (fun rc => kkB z w2 w0 rc (Y (khE x0 x1))))
  have w5 := Y (k7q w4)
  have w6 := ki z w0 w5 (Y (k4Z w2)) w1
  kk z (Y (k67 w2)) w1 (kd6 w6 (Y (kd7 w6 w1))) (Y (fun rl => k72 rl (kkG z w3 w5 w2 (kkD w4 w2) w0 w1)))

lemma kkJ (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬d+h<=b+f+j → e+g<=c+i → g<=c+e+i → e+i<=c+g → j<=d → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (kdr x5)
  have w1 := kkI z x1
  have w2 := fun r3 => kdR w1 r3 w0
  have w3 := Y (kj1 z w2 x4 w1 w0 (k1W z (Y (k7s x0)) x2 w1) x3 x1)
  k3o w3 (Y (k3l w3 x4)) (k22 z w3 x4 x1 w2 (kg5 w1) x5)

lemma kkK (z : Gap a b c d e f g h i j) : ¬c+i<=a+e+g → ¬d+h<=b+f+j → ¬c+e+g<=a+i → False := fun x0 x1 x2 =>
  have w0 := kkI z x1
  have w1 := Y (kkE z (kg5 w0) x0 x1 x2)
  have w2 := Y (k4Z x0)
  have w3 := Y (k2E w1 w2)
  have w4 := kkJ z (fun r9 => k2O r9 w1 (k2P w1 x0)) x1 w2 (Y (fun ra => k7m ra x0)) (Y (k2F w1 w3))
  have w5 := k1W z (Y (k7q x2)) w2 w0
  k1Y z x0 w3 w0 w5 (Y (k36 w1)) (kak (Y (kcP x1)) w4) (kdu (kiu w5 x1) w4)

lemma kkL (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → ¬c+i<=a+e+g → False := fun x0 x1 =>
  have w0 := keq x0
  have w1 := kkI z x0
  have w2 := fun ra => k2z z (kfe x0) (Y (kjK z)) w0 (Y (kcs (Y (kjS z x0)))) ra (k2h z (Y (kfu x0)) w1) (Y (kkK z x1 x0))
  k2j z w0 w1 (kku z (k7D x1) (kbD w0 w2) w2) (kbi w2) (Y (k8U x1))

lemma kkM (z : Gap a b c d e f g h i j) : i<=a+c+e+g → ¬d+f+h<=b+j → ¬d+h<=b+j → ¬c+e+g+i<=a → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kbD x1 x4
  kku z x3 w0 x4 (Y (kke z x1 x2 x0 w0 x4))

lemma kkN (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬h+j<=b+d+f → f+j<=b+d+h → ¬d+f+h<=b+j → c+g<=a+e+i → j<=f+h → ¬c+e<=a+g+i → i<=e+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (kJ z x5 (Y (kjK z)) x3 x6 x4)
  k44 w0 (k1L z x7 x1 x0 x2 w0) (k87 x6)

lemma kkO (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → d+f+j<=b+h → ¬d<=b → ¬d+h<=b+f+j → g<=a+c+e+i → i<=e+g → c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r1 => k4x r1 x6 x5)
  have w1 := k1L z x5 (kkz z w0 x3 x6) w0 (Y (fun r3 => keJ r3 x1)) x6
  have w2 := Y (k44 x6 w1)
  have w3 := Y (kgb (Y (kjK z)))
  k41 (Y (k4 z x4 w2 x1 w3)) w1 (fun ra => khJ z x1 (Y (fun r8 => k1 z w3 w2 r8 x1)) x0 x3 ra (keX x2) x2)

lemma kkP (z : Gap a b c d e f g h i j) : ¬j<=f → ¬d<=b → ¬d+h<=b+f+j → c+g<=a+e+i → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := keq x2
  have w1 := kkI z x2
  have w2 := k2j z w0 w1 x4 x0
  have w3 := Y (fun r5 => k4A r5 w2)
  have w4 := Y (kkL z x2)
  have w5 := Y (fun ra => kke z w0 (keV x2) (Y (k8X w4)) x1 ra x4)
  have w6 := Y (fun rb => kkN z w4 w1 (Y (kfr x2)) w0 x3 w5 rb w3)
  have w7 := fun rc => k7W rc w2
  have w8 := Y (kk0 z w6 w4 w7 w0 w5 (kj5 z w7 w1 (Y (kfu x2))))
  have w9 := kkO z x4 w8 x1 x2 (Y (k8Q x3)) w3
  have w10 := Y (kjK z)
  have w11 := Y (fun rr => k2 z (k3h w9 (k3a w6 w9)) (Y (k1i z w4 w10 w8 (Y (fun rl => ka0 (key x1) rl w8)))) w10 (Y (keG w8)) (Y (kjS z x2)) rr (k9e (k1I z x4 x1 w8 x2)))
  k5p w11 (Y (k5j x3 w11)) w2

lemma kkQ (z : Gap a b c d e f g h i j) : d+f+j<=b+h → e+g+i<=a+c → ¬d+j<=b → c+i<=a+e+g → ¬h<=f → ¬h+j<=b+d+f → i<=c+e+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kE z x0 x4 x1 x3 x2 (Y (k57 (fun r1 => k1W z x6 r1 x5 x0) (Y (k9h x1))))
  k5E w0 x1 (k5A w0 (fun r8 => k1g z (Y (kjK z)) (Y (k9i x1)) (Y (keG x0)) r8 w0))

lemma kkR (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → c+i<=a+e+g → ¬h+j<=b+d+f → ¬d+f+h<=b+j → j<=f+h → c+g<=a+e+i → f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k4D (Y (kJ z x4 (Y (kjK z)) x3 x0 x5)) (k7P x0) (kkN z x1 x2 x6 x3 x5 x4 x0)

lemma kkS (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → j<=f → False := fun x0 x1 =>
  kbg x1 (Y (kbe x1 (Y (kjK z)))) x0

lemma kkT (z : Gap a b c d e f g h i j) : d<=b → ¬d+f+h<=b+j → c+i<=a+e+g → c+g<=a+e+i → d+f+j<=b+h → c+e<=a+g+i → f<=d → ¬c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k46 x3 x7)
  k1K z x3 (k3V x7 w0) x2 x4 w0 x1 (Y (k5m x2 (Y (kk5 z (Y (keG x4)) (Y (k1i z x2 (Y (kjK z)) x4 (Y (kk4 x1 x4)))) x6 (k3h x7 (k3a x5 x7)))))) x0

lemma kkU (z : Gap a b c d e f g h i j) : c+g<=a+e+i → c+e<=a+g+i → d+f+j<=b+h → ¬h+j<=b+d+f → c+i<=a+e+g → i<=e+g → f+j<=b+d+h → ¬d+f+h<=b+j → f<=d → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kkT z x9 x7 x4 x0 x2 x1 x8)
  have w1 := k1L z x5 x3 x4 x6 w0
  have w2 := Y (k44 w0 w1)
  have w3 := Y (kgb (Y (kjK z)))
  kz z x2 x1 x7 (fun r3 => k3C r3 w1) (Y (fun ra => k1 z w3 w2 ra x2)) x9 (Y (k41 (Y (k4 z (Y (k8Q x0)) w2 x2 w3)) w1))

lemma kkV (z : Gap a b c d e f g h i j) : c+e<=a+g+i → ¬d+h<=b+f+j → c+g<=a+e+i → False := fun x0 x1 x2 =>
  have w0 := Y (kkL z x1)
  have w1 := keq x1
  have w2 := kkI z x1
  have w3 := Y (kfu x1)
  have w4 := k2h z w3 w2
  have w5 := Y (kkM z (Y (k8X w0)) w1 (keV x1) (k7v w4))
  have w6 := kfe x1
  have w7 := Y (kjS z x1)
  have w8 := k2z z w6 (Y (kjK z)) w1 (Y (kcs w7)) w5 w4
  have w9 := Y (kk0 z x0 w0 w8 w1 w5 (kj5 z w8 w2 w3))
  have w10 := Y (k7q w8)
  have w11 := kkU z x2 x0 w9 w2 w0 (Y (k4p (fun rj => k1W z w10 rj w2 w9))) (Y (kfr x1)) w1 w7
  kkQ z w9 (Y (kkP z (kkS z w2) w11 x1 x2)) (keX w11) w0 (kk9 w6 w9) w2 w10

lemma kkW (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → c+e<=a+g+i → False := fun x0 x1 =>
  have w0 := Y (kkL z x0)
  have w1 := kkV z x1 x0
  have w2 := keq x0
  have w3 := fun rd => k7S rd w1
  kjZ z (Y (kkM z (Y (k8N w1)) w2 (keV x0) (k7C w1))) x1 w0 (kj5 z w3 (kkI z x0) (Y (kfu x0))) w3 w2 (fun r7 => kY z w0 (Y (kjK z)) w1 (Y (kjM w0 w1)) (Y (kjS z x0)) r7 (kfo x0))

lemma kkX (z : Gap a b c d e f g h i j) : ¬d+h<=b+f+j → False := fun x0 =>
  have w0 := kkI z x0
  have w1 := keq x0
  have w2 := Y (kjS z x0)
  have w3 := Y (kkL z x0)
  have w4 := kkW z x0
  have w5 := Y (kkM z (Y (k8X w3)) w1 (keV x0) (k7z w4))
  have w6 := fun rc => kkR z w4 w3 w0 w1 w5 rc (Y (kfr x0))
  have w7 := fun rd => kjR z w2 w3 x0 rd w6
  have w8 := Y (k8g w4)
  have w9 := fun rm => kY z w3 (Y (kjK z)) w6 (Y (kjM w3 w6)) w2 rm (kfo x0)
  have w10 := Y (keQ w0)
  k1O z (Y (kiZ w8 w6)) w7 w8 (fun rn => kf5 rn w9) (kar w10 (fun rq => kbx w5 rq w9)) w10 (fun ro => keH ro w9) (kjs (fun rf => k8D rf w6) (k2j z w1 w0 w7 (kkS z w0)))

lemma kkY : c<=a → ¬c+e+i<=a+g → ¬c+g<=a+e+i → False := fun x0 x1 x2 =>
  k44 x0 (fun r1 => k3W x0 r1 x2) x1

lemma kkZ (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬d<=b → ¬c+g+i<=a → c+i<=a+e+g → ¬c<=a → ¬c+e<=a+g+i → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k8g x5 (kgT z x2 (Y (fun r1 => kP z r1 x6 x4 x5 x3)) x0 x6 x1)

lemma kl0 : ¬c+g<=a+e+i → ¬c+e<=a+g+i → c<=a+i → False := fun x0 x1 x2 =>
  k3H (fun r1 => k3v r1 x2 x0) x1 x2

lemma kl1 (z : Gap a b c d e f g h i j) : d+f<=b+h+j → ¬c+e<=a+g+i → ¬c<=a+i → c<=a+e+g+i → ¬d<=b → h<=f → False := fun x0 x1 x2 x3 x4 x5 =>
  kaq x4 (Y (k1T z x3 x1 x2 x5 x0)) x5

lemma kl2 (z : Gap a b c d e f g h i j) : ¬d<=b → ¬c+g<=a+e+i → ¬c+e<=a+g+i → c+i<=a+e+g → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kl0 x1 x2
  have w1 := Y (kkZ z x4 x0 (k8n x1) x3 (k8v w0) x2)
  have w2 := Y (k1O z (Y (khr x2 (Y (fun r1 => k8L r1 x1)))) x4 (Y (k8g x2)) x0 (kl1 z w1 x2 w0 (Y (k8Y x4)) x0) w1 (kaZ x0 (Y (kb5 x0 (Y (kkX z))))))
  k5g (k5b w2 x4) w2 x1

lemma kl3 (z : Gap a b c d e f g h i j) : ¬d<=b → ¬c+g<=a+e+i → c+i<=a+e+g → ¬c+e<=a+g+i → d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kl2 z x0 x1 x3 x2)
  have w1 := kl0 x1 x3
  have w2 := kl1 z x4 x3 w1 (Y (k8W x2)) x0
  have w3 := Y (kkX z)
  have w4 := kaO w2 x0
  have w5 := fun rd => kY z x2 (Y (kjK z)) x1 (Y (kjM x2 x1)) rd (Y (kbx (Y (fun r4 => kku z (k7C x1) x0 r4 w0)) (Y (kaP w2 w3)))) w4
  have w6 := kac x4 x0
  kcB (kcw w5 w4) w5 (Y (fun ri => kH z w3 x1 x3 w5 ri w1 (Y (kjF z w0 (fun rg => kag x0 rg w6) x4 x2 w6))))

lemma kl4 (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬c+e<=a+g+i → c+i<=a+e+g → ¬d<=b → False := fun x0 x1 x2 x3 =>
  have w0 := kl3 z x3 x0 x2 x1
  have w1 := Y (kks z x1 x2 (Y (fun r2 => keQ r2 w0)) w0)
  have w2 := ku z w1 (Y (k66 x0)) (Y (k71 x1)) (k13 z x1 (Y (kfv (Y (kkX z)))) (Y (kl2 z x3 x0 x1 x2)))
  kcO w2 (Y (kjK z)) (kcJ w1 w2)

lemma kl5 (z : Gap a b c d e f g h i j) : e<=c+g+i → g+i<=c+e → d<=b → ¬d+f<=b+h+j → False := fun x0 x1 x2 x3 =>
  have w0 := ku z (Y (fun r3 => khi r3 x3 x2)) x0 x1 (fun r2 => kk z x0 r2 x3 x1)
  kab (Y (fun r1 => kaf x2 r1 x3)) (Y (kcO w0 (Y (kjK z)))) (kd8 x2 w0)

lemma kl6 (z : Gap a b c d e f g h i j) : d+h+j<=b+f → ¬h<=b → False := fun x0 x1 =>
  kcO x1 (Y (kjK z)) (kcJ x0 x1)

lemma kl7 (z : Gap a b c d e f g h i j) : d<=b → ¬c<=a → ¬d+f+h<=b → i<=c → e<=c+g+i → d+h+j<=b+f → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (k71 x6)
  have w1 := Y (kl5 z x4 w0 x0)
  have w2 := Y (kkX z)
  have w3 := fun r8 => k13 z x6 (Y (kfi x5)) r8 (Y (fun r7 => ku z x5 x4 w0 r7 (Y (kl6 z x5))))
  have w4 := Y (kfl x5)
  k1b z (Y (k8g x6)) w1 x5 (Y (kaL x0 (kh6 z w1 w2 w4 x6 x1 x0 w3 x2))) (k1f z w3 w2 w1 w4 (Y (kf3 x0)) x3 (k6G x3 w3))

lemma kl8 (z : Gap a b c d e f g h i j) : ¬c<=a+i → ¬c+e<=a+g+i → c<=a+e+g+i → d+f<=b+h+j → d<=b → ¬d+f<=b+h → False := fun x0 x1 x2 x3 x4 x5 =>
  kaL x4 x5 (fun r1 => k1T z x2 x1 x0 r1 x3 x5)

lemma kl9 (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬d+h+j<=b+f → d+f<=b+h+j → c+i<=a+e+g → ¬h+j<=f → e<=c → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  k25 z x3 x1 x2 (fun r2 => kk9 x1 r2 x6) x0 x5 x4 (Y (kaJ x6))

lemma kla (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → c+i<=a+e+g → ¬d+f+h<=b → h+j<=b+d+f → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kl4 z x0 x4 x1)
  have w1 := Y (k66 x0)
  have w2 := Y (kl5 z w1 (Y (k71 x4)) w0)
  have w3 := kl0 x0 x4
  have w4 := k8v w3
  have w5 := Y (fun ra => kh6 z w2 (Y (kkX z)) x3 x4 w4 w0 ra x2 (Y (kl8 z w3 x4 (Y (k8W x1)) w2 w0)))
  have w6 := Y (k9i w5)
  have w7 := Y (kjN w6 x0)
  have w8 := fun rf => kl7 z w0 w4 x2 (Y (khr x4 (Y (fun rd => k8L rd x0)))) w1 rf x4
  have w9 := kad w0 w8
  have w10 := fun rj => kd z x3 w7 x1 (kl9 z w5 w8 w2 x1 w9 w7) rj (Y (kjM x1 x0)) w6
  kis w10 x3 (k25 z x1 w8 w2 w10 w5 w7 w9)

lemma klb : ¬d+f+h<=b+j → ¬h+j<=b+d+f → h<=b → False := fun x0 x1 x2 =>
  kdT x0 x2 (kdR x1 x2)

lemma klc (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → ¬c+e<=a+g+i → f<=b+d+h → ¬h<=b → ¬f<=d → False := fun x0 x1 x2 x3 x4 =>
  kl0 x0 x1 (Y (fun r3 => kH z (Y (kkX z)) x0 x1 x4 (kcB x3 x4) r3 x2))

lemma kld (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → c+i<=a+e+g → ¬d+f+h<=b+j → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kl4 z x3 x0 x1)
  have w1 := klb x2 (fun r9 => kla z x3 x1 (kee x2) r9 x0)
  have w2 := Y (klc z x3 x0 (Y (fun r7 => khT z (kl0 x3 x0) x0 (Y (kl5 z (Y (k66 x3)) (Y (k71 x0)) w0)) r7 (Y (k8W x1)))) w1)
  kch w1 w2 (Y (kY z x1 (Y (kjK z)) x3 (Y (kjM x1 x3)) w2 (Y (kf5 w0))))

lemma kle (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬c+e+g+i<=a → g+i<=a+c+e → ¬j<=f+h → False := fun x0 x1 x2 x3 =>
  kku z x1 (kbD x0 x3) x3 (Y (fun r1 => kjW z x0 r1 x2 x3))

lemma klf (z : Gap a b c d e f g h i j) : d+f<=b+h+j → ¬d<=b+j → False := fun x0 x1 =>
  kaP (kar x0 x1) (Y (kkX z)) x1

lemma klg (z : Gap a b c d e f g h i j) : ¬d+f<=b → d<=b+f+h → ¬c+e<=a+g+i → ¬e+g+i<=a+c → ¬d+h+j<=b+f → ¬f+j<=b+d+h → ¬e<=c → c+g+i<=a+e → ¬j<=f → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  kfp (fun r5 => k18 z (Y (kkX z)) r5 x3 x0 x2 (k9y x9 x8)) (Y (k1Q z x1 x2 (fun r1 => kN z x4 x9 x5 x6 r1 x7)))

lemma klh (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬c+e<=a+g+i → ¬e+g+i<=a+c → ¬d+h+j<=b+f → ¬d+f+h<=b+j → c+g<=a+e+i → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (kjW z x4 x2 (Y (k8g x1)))
  have w1 := Y (kJ z w0 (Y (kjK z)) x4 x1 x5)
  have w2 := kjV z x3 x1 w1
  have w3 := Y (keQ w2)
  have w4 := Y (klf z w3)
  have w5 := Y (kbx w0 w4)
  have w6 := kkS z w2
  have w7 := klg z (key x6) w5 x1 x2 x3 x0 (fun re => k5v re (k1M z (Y (kgQ x5 x1)) (Y (k71 x1)) x4 w3 x5 w4 x6)) (Y (k3b w1 (Y (k3g x1 w1)))) w6
  have w8 := fun rl => k2N (k1N z x0 (k87 x1) (Y (kaz w7))) rl w1
  k37 w8 (k2j z x4 w2 x2 w6) (Y (fun rp => k38 w8 rp (Y (fun ro => k1Q z w5 x1 ro (kaO w7 x6)))))

lemma kli (z : Gap a b c d e f g h i j) : d<=b → ¬e+g+i<=a+c → j<=f+h → ¬c+e<=a+g+i → ¬d+j<=b+h → False := fun x0 x1 x2 x3 x4 =>
  k18 z (Y (kkX z)) (Y (kf4 x0)) x1 (kbu x2 x4) x3 (fun r2 => k9I x0 r2 x4)

lemma klj (z : Gap a b c d e f g h i j) : ¬h<=b → c+i<=a+e+g → ¬d+f+h<=b+j → ¬e+g+i<=a+c → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kld z x4 x1 x2)
  have w1 := Y (kjW z x2 x3 (Y (k8g x4)))
  have w2 := Y (kjK z)
  have w3 := Y (kJ z w1 w2 x2 x4 w0)
  have w4 := fun r6 => kl6 z r6 x0
  have w5 := kkR z x4 x1 (kjV z w4 x4 w3) x2 w1 w0
  have w6 := Y (klh z w5 x4 x3 w4 x2 w0)
  have w7 := Y (kli z w6 x3 w1 x4)
  have w8 := k1N z w5 (k87 x4) (Y (kcI (Y (kcO x0 w2)) w7))
  k2N w8 (Y (fun rg => k17 z (keJ w5) w6 w7 x1 rg w8)) w3

lemma klk (z : Gap a b c d e f g h i j) : c+g+i<=a+e → ¬f+h+j<=b+d → g+i<=c+e → c<=a → ¬c+e+g<=a+i → ¬d+f+h<=b+j → h<=b → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r3 => kM z (Y (fun r2 => klb x5 r2 x6)) r3 x4 x3 x0)
  k5v (Y (k1g z (Y (kjK z)) (Y (k1e z (Y (kgK z)) w0 x0)) (Y (kfh w0)) x0)) (fun r8 => ku z w0 r8 x2 x1 x6)

lemma kll (z : Gap a b c d e f g h i j) : c+i<=a+e+g → g<=a+i → ¬f+j<=b+d+h → ¬c+e+i<=a+g → c+g+i<=a+e → ¬d+h+j<=b+f → e+g+i<=a+c → d<=b → j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := keJ x2
  have w1 := Y (kbw x8 x7)
  have w2 := Y (k9i x6)
  have w3 := Y (k1g z (Y (kjK z)) w2 w1 x4)
  have w4 := Y (ks z x4 w1 (Y (k5t w3)))
  have w5 := kad x7 x5
  have w6 := Y (kaf x7 w5)
  have w7 := k25 z x0 x5 w6 w0 x6 w3 w5
  have w8 := Y (fun rd => k17 z w0 x7 w4 x0 rd (k1N z x2 x3 (Y (kdH w7))))
  have w9 := kfP x2
  k2L (Y (fun rl => k2K rl (Y (fun rk => kr z (Y (kkX z)) (kcf w4 w9) (kbz x8 (kdM w7 w9)) w2 (Y (kjF z x6 x5 w6 x0 w5)) x1 rk w8)) w8)) w8 x3

lemma klm (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+f+h<=b+j → ¬c+e<=a+g+i → False := fun x0 x1 x2 =>
  have w0 := Y (kld z x2 x0 x1)
  have w1 := Y (kle z x1 (k7z x2) (Y (k8g x2)))
  have w2 := Y (kJ z w1 (Y (kjK z)) x1 x2 w0)
  have w3 := Y (k3g x2 w2)
  have w4 := Y (k3b w2 w3)
  have w5 := Y (k71 x2)
  have w6 := k7P x2
  have w7 := klk z w4 (kR z w4 (ke6 x1) w2 w3) w5 w2 w6 x1
  have w8 := fun re => kl6 z re w7
  have w9 := Y (kgQ w0 x2)
  have w10 := fun ri => kM z ri w8 w6 w2 w4
  have w11 := fun rj => k1L z (Y (k4D w2 w6)) w10 x0 rj w2 (Y (k3C w9))
  have w12 := Y (fun rl => klj z w7 x0 x1 rl x2)
  have w13 := Y (k9i w12)
  have w14 := Y (keQ w10)
  have w15 := k1M z w9 w5 x1 w14 w0 (Y (klf z w14)) (fun rp => kll z x0 (Y (kgA w0 w13)) w11 (k87 x2) w4 w8 w12 rp w1)
  have w16 := Y (k9l w12)
  kN z w8 (Y (fun rw => kL z w10 w16 w13 x0 (keJ w11) (Y (k9k w12)) rw (k4T w15))) w11 (fun rx => k5v rx w15) w16 w4

lemma kln (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → d+f+h<=b+j → e+g+i<=a+c → ¬d<=b → False := fun x0 x1 x2 x3 =>
  kku z x0 x3 (kbt x3 x1) x2

lemma klo (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬f+j<=b+d+h → c+i<=a+e+g → ¬h+j<=b+d+f → ¬d+h+j<=b+f → ¬e<=c → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k9l x0)
  k5A x5 (kN z x4 (Y (fun r6 => kL z x3 w0 (Y (k9i x0)) x2 (keJ x1) (Y (k9k x0)) r6 (k4R x5))) x1 x5 w0) (Y (k5E x5 x0))

lemma klp (z : Gap a b c d e f g h i j) : e+g+i<=a+c → c+i<=a+e+g → ¬h+j<=b+d+f → ¬f+j<=b+d+h → ¬d+h+j<=b+f → ¬c+e<=a+g+i → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := keJ x3
  have w1 := k7z x5
  have w2 := Y (fun r3 => klm z x1 r3 x5)
  have w3 := Y (kln z w1 w2 x0)
  have w4 := Y (keQ x2)
  have w5 := kai x2
  have w6 := Y (klo z x0 x3 x1 x2 x4)
  have w7 := Y (k8D x6)
  have w8 := k87 x5
  have w9 := Y (k27 z (Y (k8H x6)) (Y (kL z x2 (Y (k9l x0)) (Y (k9i x0)) x1 w0 (Y (k9k x0)) (kl9 z x0 x4 w4 x1 w5 w6))) x0 w2 (kll z x1 (Y (k5j w7 w6)) x3 w8 x6 x4 x0 w3))
  have w10 := k1N z x3 w8 (Y (kdH (k25 z x1 x4 w4 w0 x0 w6 w5)))
  k2N w10 (Y (fun ro => k17 z w0 w3 (Y (ks z x6 w9 (Y (k5t w6)))) x1 ro w10)) (Y (fun rq => k19 z w2 x5 (Y (k10 z w1 x0)) rq w7))

lemma klq (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬c+e+i<=a+g → ¬c+g+i<=a+e → ¬d+f+j<=b+h → d<=b+f → f<=d+h → c+i<=a+e+g → e<=c+g → ¬d+j<=b → ¬i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  k1A z x1 (Y (fun r2 => kjM x6 r2 x9)) x2 (Y (k2D x9)) x5 x3 x0 (Y (kkX z)) x4 x8 x7 (Y (k33 x9 x6))

lemma klr (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬c+e<=a+g+i → ¬d+h+j<=b+f → c+i<=a+e+g → e+g+i<=a+c → ¬h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (klo z x4 x0 x3 x5 x2)
  have w1 := k87 x1
  have w2 := keJ x0
  have w3 := k7z x1
  have w4 := Y (fun r7 => klm z x3 r7 x1)
  have w5 := kjO z w0 w2 x4 x3 x5
  have w6 := Y (keQ x5)
  have w7 := kai x5
  have w8 := Y (klq z x2 w1 (klp z x4 x3 x5 x0 x2 x1) w2 (Y (kf4 (Y (kln z w3 w4 x4)))) (Y (kcQ w5)) x3 (Y (k5u w0)) (kaK (kl9 z x4 x2 w6 x3 w7 w0) w2))
  have w9 := k19 z w4 x1 (Y (k10 z w3 x4)) (k2N (k1N z x0 w1 (Y (kdH w5))) w8)
  have w10 := fun rp => k1E z x3 x2 w4 w9 rp w0
  have w11 := Y (klc z w9 x1 (Y (kjF z x4 x2 w6 x3 w7)) w10)
  kY z x3 (Y (kjK z)) w9 w8 w11 (Y (kdG w5)) (kch w10 w11)

lemma kls (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → c+i<=a+e+g → ¬c+e<=a+g+i → ¬d+h+j<=b+f → ¬e+g+i<=a+c → d<=b → ¬j<=f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r1 => klm z x1 r1 x2)
  have w1 := Y (k1d z x4 w0 (Y (k8g x2)) x5)
  have w2 := Y (kli z x5 x4 w1 x2)
  have w3 := Y (kcI (Y (kb9 x6)) w2)
  have w4 := k1N z x0 (k87 x2) w3
  have w5 := k19 z w0 x2 (Y (fun rc => kbC rc w1)) (k2N w4 (Y (fun ra => k17 z (keJ x0) x5 w2 x1 ra w4)))
  have w6 := kcf w2 (kfP x0)
  have w7 := Y (fun rh => klc z w5 x2 (Y (kfQ w3)) rh w6)
  k1G z x3 w5 (Y (k5l (k1E z x1 x3 w0 w5 w7))) w7 (Y (fun rk => kcw w6 rk w7))

lemma klt (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬h+j<=b+d+f → ¬d+h+j<=b+f → c+i<=a+e+g → ¬c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r3 => klr z x0 x4 x2 x3 r3 x1
  have w1 := fun r4 => kls z x0 x3 x4 x2 w0 r4 (kkS z x1)
  have w2 := kbt w1 (Y (fun r1 => klm z x3 r1 x4))
  kbF w2 w1 (Y (kK z w0 w1 w2 (Y (k8g x4))))

lemma klu (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → g+i<=a+c+e → d+f+h<=b+j → ¬d<=b → False := fun x0 x1 x2 x3 =>
  have w0 := kbt x3 x2
  kK z (kku z x0 x3 w0) x3 w0 x1 (kbF w0 x3)

lemma klv (z : Gap a b c d e f g h i j) : ¬h+j<=b+d+f → c+i<=a+e+g → ¬c+e+g<=a+i → c<=a → f+j<=b+d+h → ¬c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 =>
  k1L z (Y (k4D x3 x2)) x0 x1 x4 x3 (Y (fun r2 => k44 x3 r2 x5))

lemma klw (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d<=b+f+h → ¬d+h+j<=b+f → d+f+h<=b+j → h<=b → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := k1G z x2 x5 (Y (k5l (k1E z x0 x2 x3 x5 x4))) x4
  kcw (fun r6 => kY z x0 (Y (kjK z)) x5 (Y (kjM x0 x5)) r6 x1 w0) w0 x4

lemma klx (z : Gap a b c d e f g h i j) : f<=b+d+h → ¬c+e<=a+g+i → c+i<=a+e+g → ¬d+h+j<=b+f → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kf5 (Y (kl4 z x4 x1 x2)))
  have w1 := fun r4 => klw z x2 w0 x3 (Y (fun r3 => kld z x1 x2 r3 x4)) r4 x4
  have w2 := Y (klc z x4 x1 x0 w1)
  kch w1 w2 (Y (kY z x2 (Y (kjK z)) x4 (Y (kjM x2 x4)) w2 w0))

lemma kly (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+i<=a+e+g → ¬c+e<=a+g+i → j<=d+f+h → f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r4 => k19 z (Y (fun r1 => klm z x1 r1 x2)) x2 x3 r4 (Y (klx z (Y (kgd x4)) x2 x1 x0)))
  klv z (kjV z x0 x2 w0) x1 (k7P x2) w0 x4 (k87 x2)

lemma klz (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → c+i<=a+e+g → ¬c+e<=a+g+i → ¬d+h+j<=b+f → False := fun x0 x1 x2 x3 =>
  have w0 := Y (k8g x2)
  have w1 := Y (fun r3 => klm z x1 r3 x2)
  have w2 := Y (klu z (k7E x0) w0 w1)
  have w3 := Y (kls z (kly z x3 x1 x2 (Y (fun r6 => kbC r6 (Y (k1d z x0 w1 w0 w2))))) x1 x2 x3 x0 w2)
  kbb w3 (Y (kba w3 w1)) x3

lemma klA (z : Gap a b c d e f g h i j) : d+h+j<=b+f → d+j<=b+f+h → ¬e<=c+g+i → False := fun x0 x1 x2 =>
  have w0 := Y (fun r2 => k65 r2 x2)
  k1g z (Y (kjK z)) (Y (k1e z (Y (kgK z)) x0 w0)) x1 w0 (fun r1 => k5v r1 x2)

lemma klB (z : Gap a b c d e f g h i j) : d+j<=b+f+h → d+h+j<=b+f → ¬e+g+i<=a+c → c+g+i<=a+e → False := fun x0 x1 x2 x3 =>
  have w0 := Y (k1g z (Y (kjK z)) (Y (k1e z (Y (kgK z)) x1 x3)) x0 x3)
  k5o w0 x2 (Y (k5i w0 x3))

lemma klC (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → c+i<=a+e+g → ¬c+e<=a+g+i → e<=c → False := fun x0 x1 x2 x3 =>
  have w0 := Y (k8g x2)
  have w1 := Y (khr x2 (Y (k5r x3 (Y (k5m x1 x3)))))
  have w2 := k6G w1 x0
  have w3 := Y (kkX z)
  have w4 := Y (fun r7 => klm z x1 r7 x2)
  have w5 := Y (ken w4)
  have w6 := Y (klz z x0 x1 x2)
  have w7 := Y (kfl w6)
  have w8 := Y (kep w4)
  have w9 := k1f z x0 w3 w5 w7 w8 w1 w2
  have w10 := fun rd => k1b z w0 w5 w6 rd w9
  have w11 := k19 z w4 x2 (Y (fun rm => kbC rm (Y (k1d z x0 w4 w0 (Y (klu z (k7E x0) w0 w4)))))) (fun ri => k3g x2 ri (k3c (Y (k5I x3)) w9))
  have w12 := Y (kV z (k3 z w1 w11 x0 (khX z x0 w3 w8 w2 w5 w7 w1) w3 (Y (fun rt => ku z w6 (Y (k5v x3)) (Y (k71 x2)) rt (Y (kl6 z w6))))) (Y (k8h x2)) w11 w6 (Y (kal w10)))
  kd z w7 x3 x1 w10 (Y (fun rf => kaK w10 rf (Y (kaN w10 w6)))) (Y (kjM x1 w11)) (Y (k5p x3 w12))

lemma klD (z : Gap a b c d e f g h i j) : ¬c+g<=a+e+i → d+h+j<=b+f → g+i<=a+c+e → g<=a+c+e+i → d<=b+j → ¬e+g+i<=a+c → ¬e+g<=a → ¬e<=c → f+h+j<=b+d → d+f<=b+h+j → ¬g<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (kiZ x2 x0)
  have w1 := Y (kkX z)
  kal (fun r5 => k1b z x2 x9 x1 r5 (k1f z x5 w1 x9 (Y (kfl x1)) x4 w0 x6)) (fun r8 => kV z (k3 z w0 x0 x5 x10 w1 x8) x3 x0 x1 r8 (k5B x7 x0))

lemma klE : ¬c+g+i<=a+e → ¬c+e<=a+g+i → c<=a → False := fun x0 x1 x2 =>
  k3g x1 x2 (fun r1 => k3b x2 r1 x0)

lemma klF (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬e+g+i<=a+c → ¬c+e<=a+g+i → False := fun x0 x1 x2 =>
  have w0 := klC z x1 x0 x2
  have w1 := Y (fun r3 => klm z x0 r3 x2)
  have w2 := Y (klz z x1 x0 x2)
  have w3 := Y (kfh w2)
  have w4 := klE (klB z w3 w2 x1) x2
  have w5 := Y (k8g x2)
  have w6 := Y (klu z (k7E x1) w5 w1)
  have w7 := k19 z w1 x2 (Y (fun rc => kbC rc (Y (k1d z x1 w1 w5 w6)))) w4
  have w8 := Y (k71 x2)
  have w9 := Y (klA z w2 w3)
  have w10 := Y (klD z w7 w2 w5 (Y (k8h x2)) (Y (kep w1)) x1 (k4V w4 (k4R w0)) w0 (Y (fun rl => ku z w2 w9 w8 rl (Y (kl6 z w2)))) (Y (kl5 z w9 w8 w6)))
  k5g (k5c w0) w10 w7

lemma klG (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → d+h+j<=b+f → g+i<=c+e → False := fun x0 x1 x2 =>
  ku z x1 (Y (klA z x1 (Y (kfh x1)))) x2 x0 (Y (kl6 z x1))

lemma klH (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬c+e<=a+g+i → False := fun x0 x1 =>
  have w0 := Y (fun r1 => klm z x0 r1 x1)
  have w1 := Y (fun r2 => klF z x0 r2 x1)
  have w2 := fun r7 => klG z (k13 z x1 (Y (kfv (Y (kkX z)))) w1) r7 (Y (k71 x1))
  have w3 := k7z x1
  have w4 := Y (k10 z w3 w1)
  have w5 := Y (fun rf => k19 z w0 x1 w4 rf (Y (klx z (Y (kjF z w1 w2 (Y (ken w0)) x0 (kad (Y (kln z w3 w0 w1)) w2))) x1 x0 w2)))
  k3g x1 w5 (fun rk => k3b w5 rk (kM z (Y (klr z (kly z w2 x0 x1 w4) x1 w2 x0 w1)) w2 (k7P x1) w5))

lemma klI : d+f<=b+h+j → ¬d+h+j<=b+f → h+j<=f → False := fun x0 x1 x2 =>
  kad (Y (fun r1 => kac x0 r1 x2)) x1 x2

lemma klJ (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → c+i<=a+e+g → ¬d+f+h<=b+j → ¬h+j<=b+d+f → j<=f+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjK z)
  have w1 := Y (kbI x4)
  have w2 := k2z z (fun r2 => kfl r2 x3) w0 x2 (Y (kcO (klb x2 x3) w0)) x4 (k2h z w1 x3)
  kk0 z (Y (klm z x1 x2)) x1 w2 x2 x4 (kj5 z w2 x3 w1) x0

lemma klK (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬f<=d+j → False := fun x0 x1 =>
  kcO (fun r1 => kcN x0 r1 x1) (Y (kjK z)) x1

lemma klL (z : Gap a b c d e f g h i j) : d+f+j<=b+h → ¬d<=b → False := fun x0 x1 =>
  kb5 x1 (Y (kkX z)) (fun r1 => kaZ x1 r1 x0)

lemma klM (z : Gap a b c d e f g h i j) : c+g<=a+e+i → h+j<=b+d+f → ¬e+g+i<=a+c → d+f+j<=b+h → c+i<=a+e → ¬h<=b → ¬h<=f → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (k5j x0 x7)
  have w1 := Y (k5p x7 w0)
  kdd (kd8 (Y (klL z x3)) x5) (Y (k2v z x1 x5 (Y (kdW x5 x1)) x0 w1 x2 w0)) (fun r7 => k9 z w1 x2 x6 x3 x1 x7 r7 (k4P x2 (Y (k5k x7 x4))))

lemma klN (z : Gap a b c d e f g h i j) : c+g<=a+e+i → c+i<=a+e+g → d+f+j<=b+h → ¬d+f+h<=b+j → ¬c+e<=a → ¬e<=c → ¬c+e+g<=a+i → ¬h<=b → h+j<=b+d+f → e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kkX z)
  have w1 := Y (keG x2)
  have w2 := Y (kjK z)
  have w3 := fun r4 => k1g z w2 x9 w1 r4 x5
  have w4 := k5A x5 w3
  have w5 := fun r8 => k2 z w3 (Y (k1i z x1 w2 x2 (Y (kk4 x3 x2)))) w2 w1 r8 x5 w4
  have w6 := Y (k5F x9 x5)
  have w7 := kr z w0 w5 (kcB x7 w5) x9 (Y (keK x2)) w6 x6
  have w8 := Y (fun rl => k5H x5 rl (Y (fun rk => k2r z (kcd (kc6 w0 x7) x7) x9 (Y (k2v z x8 x7 (Y (kdW x7 x8)) x0 x9 (fun ri => k5E x5 ri w4) w6)) rk x5)))
  k1K z x0 (k2Z x4 w7) x1 x2 (Y (k2D w7)) x3 w8 (Y (klL z x2))

lemma klO (z : Gap a b c d e f g h i j) : ¬h<=b → ¬h<=f → c+i<=a+e+g → ¬d+f+h<=b+j → ¬c+e<=a → h+j<=b+d+f → ¬c+e+g<=a+i → d+f+j<=b+h → c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (klm z x2 x3)
  have w1 := klN z x8 x2 x7 x3 x4 (klM z x8 x5 (kk1 z w0 x5 (Y (keD x7)) x6) x7 (Y (k1i z x2 (Y (kjK z)) x7 (Y (kk4 x3 x7)))) x0 x1) x6 x0 x5
  have w2 := Y (kkX z)
  have w3 := fun rd => k2n z x8 (kcd (kc6 w2 x0) x0) x5 rd (Y (kaV x5 x1)) w1
  have w4 := Y (k6p (fun rh => k1K z x8 (k2Z x4 w3) x2 x7 (Y (k2D w3)) x3 rh (Y (klL z x7))) (Y (k1c z (Y (k8X x2)) (k38 w3 (k37 w3 w1)) w2 x1 x7)))
  k6g w4 (Y (k6f w4 w0)) w1

lemma klP : ¬c+g<=a+e+i → c+e<=a+g+i → g<=e → False := fun x0 x1 x2 =>
  k3v x2 (Y (k3s x2 x1)) x0

lemma klQ (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+e<=a+g+i → ¬d+f+h<=b+j → g+i<=a+c+e → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 =>
  klL z x0 (fun r3 => kz z x0 x1 x2 (klP x4 x1) x3 r3 (Y (kiZ x3 x4)))

lemma klR (z : Gap a b c d e f g h i j) : d<=b+f+h → c+i<=a+e+g → ¬c+e+g<=a+i → d+f+j<=b+h → ¬d+f+h<=b+j → ¬h<=f → ¬c+e<=a → h+j<=b+d+f → ¬h<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := klO z x8 x5 x1 x4 x6 x7 x2 x3
  have w1 := kei x8
  have w2 := fun r4 => klQ z x3 (Y (kla z w0 x1 w1 x7)) x4 r4 w0
  have w3 := Y (k1D z x2 w2 w1 (Y (keC x3)))
  have w4 := Y (fun rb => kcB x8 rb (Y (fun ra => k1F z (Y (keK x3)) ra (k4h w3 (k4i w3 w2)) w2)))
  kch x8 w4 (Y (kY z x1 (Y (kjK z)) w0 (Y (kjM x1 w0)) w4 x0))

lemma klS (z : Gap a b c d e f g h i j) : d<=b+f+h → c+i<=a+e+g → h<=b → ¬d+h+j<=b+f → c<=a+e → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := k1G z x3 x5 x4 x2
  kcw (fun r4 => kY z x1 (Y (kjK z)) x5 (Y (fun r1 => k32 x4 r1 x5)) r4 x0 w0) w0 x2

lemma klT (z : Gap a b c d e f g h i j) : ¬e<=c → ¬c+e+g<=a+i → h+j<=b+d+f → ¬d+f+h<=b+j → c+i<=a+e+g → d+f+j<=b+h → c+g<=a+e+i → ¬d+h+j<=b+f → f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  kk5 z (Y (keG x5)) (Y (k1i z x4 (Y (kjK z)) x5 (Y (kk4 x3 x5)))) x8 (kM z x2 x7 x1 (Y (kkT z (Y (klL z x5)) x3 x4 x6 x5 (Y (klm z x4 x3)) x8))) x0

lemma klU (z : Gap a b c d e f g h i j) : g+i<=a+c+e → d+j<=b+f → e<=c+g+i → ¬f<=d → c+e<=a+g+i → d+f+j<=b+h → ¬d+f+h<=b+j → ¬d+h+j<=b+f → i<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r2 => kz z x5 x4 x6 r2 x0 (Y (klL z x5)) x8)
  k3o w0 x8 (fun r4 => k20 z x7 x3 (kcv x3 x7) w0 r4 x2 x1)

lemma klV (z : Gap a b c d e f g h i j) : d+j<=b+f → ¬d+h+j<=b+f → e<=c+g+i → ¬f<=d → h<=b+j → c+e<=a+g+i → d+f+j<=b+h → ¬d+f+h<=b+j → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := klU z x8 x0 x2 x3 x5 x6 x7 x1
  have w1 := Y (fun r4 => k5 z (Y (kfy x0)) x4 (Y (kjK z)) x8 w0 r4 x3)
  k3E (fun r6 => k20 z x1 x3 (kcv x3 x1) r6 w1 x2 x0) w0 w1

lemma klW (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬d+h+j<=b+f → h<=b+j → d+f+j<=b+h → ¬d+f+h<=b+j → c+g<=a+e+i → h+j<=b+d+f → j<=b → c+i<=a+e+g → i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := kk9 x1 x3
  have w1 := kka z x3 x8 x6 x5 w0 x9
  have w2 := klT z w1 x0 x6 x4 x8 x3 x5 x1
  have w3 := Y (k2n z x5 (kcA w2 (kcv w2 x1)) x6 x9 (Y (kaV x6 w0)))
  have w4 := klV z (Y (kcy w2 x7)) x1 (Y (k65 (fun rb => k1g z (Y (kjK z)) w3 (Y (keG x3)) rb w1))) w2 x2 (Y (klm z x8 x4)) x3 x4
  have w5 := Y (k1D z x0 w4 (kee x4) (Y (keC x3)))
  k4h w5 (k4i w5 w4) w3

lemma klX (z : Gap a b c d e f g h i j) : j<=f+h → h+j<=b+d+f → ¬d+f+h<=b+j → c+i<=a+e+g → ¬d+h+j<=b+f → ¬c+e<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (klm z x3 x2)
  have w1 := Y (kjY w0 x3)
  have w2 := Y (kjK z)
  have w3 := k2z z x4 w2 x2 (Y (klK z x4)) x0 (fun r5 => k7J r5 x5)
  have w4 := Y (kjZ z x0 w0 x3 x5 w3 x2)
  have w5 := Y (kk0 z w0 x3 w3 x2 x0 x5)
  have w6 := kk9 x4 w5
  have w7 := Y (klR z w4 x3 w3 w5 x2 w6 x5 x1)
  have w8 := Y (kk4 x2 w5)
  have w9 := Y (k1i z x3 w2 w5 w8)
  have w10 := Y (klS z w4 x3 w7 x4 (Y (k8R w9)))
  have w11 := klW z w3 x4 (Y (fun rf => kfT rf w7)) w5 x2 w10 x1 (Y (k9O w8 w7)) x3
  have w12 := k2Z x5 w11
  have w13 := fun rl => k1K z w10 w12 x3 w5 (Y (k2D w11)) x2 rl (Y (klL z w5))
  have w14 := Y (k3M w13 (Y (k8T w9)))
  have w15 := fun rq => k5m x3 rq w13
  have w16 := k5H w15 w13
  have w17 := klT z w15 w3 x1 x2 x3 w5 w10 x4
  k1P z (Y (k3B w14 (Y (k1c z (Y (k8X x3)) w16 (Y (kkX z)) w6 w5)))) (Y (keK w5)) (k6D w1 w13) (k1q z (Y (k31 w11 w1)) w0 w12 w7 (kcA w17 (kcv w17 x4)) w14) w16

lemma klY (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬f+h+j<=b+d → c+e<=a → False := fun x0 x1 x2 =>
  have w0 := Y (fun r2 => k2t z x0 (Y (fun r1 => khe z x2 x0 r1 x1)) r2 x2 x1)
  k24 z x0 w0 (Y (k2L x2 w0)) x2 x1

lemma klZ : ¬d+h+j<=b+f → f+h+j<=b+d → ¬f<=d → False := fun x0 x1 x2 =>
  kcA x2 (kcv x2 x0) x1

lemma km0 (z : Gap a b c d e f g h i j) : i<=g → c<=a → h+j<=b+d+f → ¬d+h+j<=b+f → c+i<=a+e+g → f<=d → d+f+j<=b+h → c+g<=a+e+i → c+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := kka z x6 x4 x2 x7 (kk9 x3 x6) x0
  have w1 := fun r5 => kkc z (ke9 x3) (Y (kgn x2)) x2 x1 x3 r5 w0 x0
  k5A w0 w1 (Y (k2 z w1 x8 (Y (kjK z)) (Y (keG x6)) x5 w0))

lemma km1 (z : Gap a b c d e f g h i j) : d+j<=b+f+h → f<=d → ¬d+f+h<=b+j → f+h+j<=b+d → ¬d+f+h+j<=b → c+e<=a → c+i<=a+e → f<=b → ¬i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := k2W x8 (fun r5 => ki z x2 (Y (k4C (Y (k2B z x4 (Y (k82 x5)) (Y (k2Y x5 x8)) x3)))) r5 x3 x7)
  kk5 z x0 x6 x1 (fun rb => k1g z (Y (kjK z)) (Y (k6s (Y (k2H x8)) (Y (k85 x5)))) x0 rb w0) w0

lemma km2 (z : Gap a b c d e f g h i j) : c+e<=a → h+j<=b+d+f → ¬d+h+j<=b+f → c+i<=a+e+g → ¬d+f+h<=b+j → d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (fun r1 => klY z x1 r1 x0)
  have w1 := Y (klZ x2 w0)
  have w2 := Y (k1i z x3 (Y (kjK z)) x5 (Y (kk4 x4 x5)))
  have w3 := Y (km1 z (Y (keG x5)) w1 x4 w0 (ke9 x2) x0 w2 (Y (kce w1 (Y (klL z x5)))))
  have w4 := Y (k82 x0)
  have w5 := Y (kkb z w4 x2 w1 x3 x1 x4 x5 w3)
  kch (fun rf => k1G z x2 (fun rd => km0 z w3 w4 x1 x2 x3 w1 x5 rd w2) (Y (k84 x0)) rf w5) w1 w5

lemma km3 (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+i<=a+e+g → h+j<=b+d+f → c+e<=a → i<=g → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (k2L x3 x4)
  have w1 := ke8 x5
  have w2 := Y (k24 z x2 x4 w0 x3)
  have w3 := Y (k82 x3)
  have w4 := Y (k3W w3 (Y (k2d z w1 w2 w3 w0)))
  have w5 := Y (kg2 w2)
  have w6 := Y (fun ra => kkc z w1 (Y (kgn x2)) x2 w3 x0 (Y (fun r8 => kkd z w5 w4 x5 r8 w0)) ra x4)
  have w7 := Y (k2e z w5 w4 w0 x5)
  have w8 := Y (kkw z x3 x2 w5 w4 w6 x4)
  klI w8 x0 (Y (fun rj => k25 z x1 x0 w8 x5 (Y (fun rg => k5o w6 rg (Y (k6A (Y (k48 (Y (k2C w7 x4)) w6)) (Y (k3p w7 x3)))))) w6 rj (Y (kis x5 x2))))

lemma km4 (z : Gap a b c d e f g h i j) : ¬i<=g → j<=b+d+f+h → f<=d → ¬d+f+h<=b+j → f+h+j<=b+d → c+e<=a → ¬d+f+h+j<=b → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (fun r3 => k2g z x7 x1 r3 (fun r2 => kR z x7 x6 (Y (k82 x5)) r2 x4))
  have w1 := Y (kjK z)
  have w2 := kbZ (Y (kbP (Y (k8 z (Y (kg2 x4)) w1 w0 (Y (fun r7 => k8G r7 x7)) (Y (k2Y x5 x0)) (Y (kcF x2)) x0)))) (fun rc => km1 z w0 x2 x3 x4 x6 x5 (Y (k8E x7)) rc x0)
  ks z x7 w0 (Y (k5t (Y (k1g z w1 (Y (k6s (Y (k2H x0)) (Y (k85 x5)))) w0 x7)))) w2

lemma km5 (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬d+h+j<=b+f → c+i<=a+e+g → h+j<=b+d+f → j<=f+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := ke6 x0
  have w1 := Y (klX z x4 x3 x0 x2 x1)
  have w2 := Y (fun r3 => klY z x3 r3 w1)
  have w3 := km2 z w1 x3 x1 x2 x0
  have w4 := fun r6 => km3 z x1 x2 x3 w1 r6 w3
  have w5 := Y (k2Y w1 w4)
  have w6 := Y (k4t (Y (fun rb => k2z z x1 (Y (kjK z)) x0 (Y (klK z x1)) x4 rb w5)) (Y (k2B z w0 (Y (k82 w1)) w5 w2)))
  have w7 := km4 z w4 (Y (kbI x4)) (Y (klZ x1 w2)) x0 w2 w1 w0
  k3G (k3t w6 w7) (kkd z (Y (kg2 w2)) (Y (fun rh => kjM x2 rh w4)) w3 w7) w6

lemma km6 (z : Gap a b c d e f g h i j) : ¬d+j<=b+f+h → ¬d+h+j<=b+f → c+i<=a+e+g → f+h+j<=b+d → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r3 => kX z x2 (Y (kkX z)) r3 (Y (klZ x1 x3)) x0)
  have w1 := Y (k2g z w0 (Y (kg6 x3)) x0)
  k3a (Y (klH z x2)) (fun r8 => kR z w0 (keb x0) r8 w1 x3) w1

lemma km7 (z : Gap a b c d e f g h i j) : c+i<=a+e+g → h+j<=b+d+f → ¬d+h+j<=b+f → ¬d+f+h<=b+j → False := fun x0 x1 x2 x3 =>
  have w0 := km5 z x3 x2 x0 x1
  have w1 := kbD x3 w0
  have w2 := kbF w0 w1
  have w3 := k7x (klY z x1 (km6 z w2 x2 x0))
  have w4 := fun ra => kX z x0 (Y (kkX z)) (k8I (fun r7 => kle z x3 w3 r7 w0)) ra w2
  have w5 := kcD w4 (kcz w4 w2)
  have w6 := Y (klm z x0 x3)
  have w7 := k26 z x3 w5 (fun rh => kh z w1 w3 w2 rh w0) (k9V w0)
  k2w z (Y (fun rj => k2u z w5 (Y (k8k w6)) rj w7)) (fun rk => k8d rk w7) w6 w5 (Y (kij x1 w5))

lemma km8 (z : Gap a b c d e f g h i j) : ¬c+e<=a → c+e<=a+g+i → d+f+h<=b+j → h+j<=b+d+f → i<=a+c+e+g → ¬f<=d → ¬d+j<=b+f+h → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := kcD x5 (kcz x5 x6)
  have w1 := Y (ken x2)
  have w2 := Y (fun r5 => k2w z w1 r5 x1 w0 (Y (kij x3 w0)))
  have w3 := k7x x0
  have w4 := Y (fun ra => k29 z (fun r9 => k9A x5 r9 (Y (fun r8 => kc0 r8 x6))) w0 x4 ra (kZ z w0 w2 w3))
  have w5 := fun rc => k2K x0 rc (Y (fun rb => k2Z x0 rb w2))
  k1d z (kk1 z x1 x3 w1 w5) x2 w4 (Y (klu z w3 w4 x2)) (kbC (k1j z x2 (Y (k8d w2)) x1 x0 w5 (Y (k8b w2))))

lemma km9 (z : Gap a b c d e f g h i j) : c+e+i<=a+g → ¬c+g+i<=a+e → ¬d+f+j<=b+h → c+i<=a+e+g → d+f+h<=b+j → ¬d+h+j<=b+f → d<=b+f+h → ¬e+g+i<=a+c → j<=b+d+f → ¬c+e<=a → j<=b+f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := k1j z x4 (Y (k8d x0)) (Y (fun r3 => k87 r3 x0)) x9 (fun r5 => k2K x9 r5 (Y (fun r4 => k2Z x9 r4 x0))) (Y (k8b x0))
  have w1 := fun r9 => kkd z r9 (Y (klw z x3 x6 x5 x4 (Y (ke4 w0 x8)))) x2 x1 x0
  k29 z (k9Y w0) w1 (Y (k8e x0)) (fun rf => k1d z x7 x4 rf (Y (ke2 w0 x10)) (kbC w0)) (kZ z w1 x0 (k7B x1))

lemma kma (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → d+f+h<=b+j → j<=b+h → c+e<=a+g+i → i<=a+c+e+g → e+i<=a+c+g → ¬c+e<=a → ¬c+e+i<=a+g → ¬d+f+j<=b+h → d<=b → ¬c+g+i<=a+e → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := k1j z x1 x5 x3 x6 x11 (Y (k7a (k1t z x10 x3 x7 (k3j x0) x9 x1 x8)))
  k1l z x4 x0 (k9Y w0) x1 (Y (ke1 w0 x2))

lemma kmb (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → d+f+h<=b+j → c+e<=a+g+i → ¬c+e<=a → j<=d+f+h → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := fun r1 => k1j z x1 x5 x2 x3 x0 r1 x4
  k6z (Y (k6W w0 x5)) x2 w0

lemma kmc : ¬c+g+i<=a+e → c+e<=a+g+i → g+i<=e → False := fun x0 x1 x2 =>
  k3b (Y (fun r1 => k3a x1 r1 x2)) x2 x0

lemma kmd (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → ¬c+g+i<=a+e → ¬c+e+g+i<=a → c+e<=a+g+i → d+f+h<=b+j → ¬d+f+j<=b+h → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := k1t z x1 x3 x0 (kmc x1 x3) (Y (klu z x2 x6 x4)) x4 x5
  k7h w0 (k7e w0 x0) x6

lemma kme (z : Gap a b c d e f g h i j) : d<=b → j<=b+h → d+f+h<=b+j → ¬c+e<=a → ¬c+e+i<=a+g → ¬c+g+i<=a+e → ¬d+h+j<=b+f → d<=b+f → c+i<=a+e+g → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (klH z x8)
  have w1 := fun r3 => kk9 x6 r3 x9
  have w2 := k1t z x5 w0 x4 (kmc x5 w0) x0 x2 w1
  have w3 := Y (k5X w2)
  have w4 := kas x9 x6
  have w5 := Y (fun ra => k2w z (Y (kaf x0 (kad x0 x6))) x4 w0 ra x9)
  have w6 := Y (kcY w4 (Y (k1n z w5 x9 w0 (Y (kaD x9 w5)) x4 (k3F w2))))
  have w7 := Y (kma z (kmd z x4 x5 (k7x x3) w0 x2 w1) x2 x1 w0 (Y (k1s z x2 (Y (kfY x1)))) (Y (fun rl => k1x z (Y (kkX z)) w5 (k7e w2 x4) rl x9 w3 w6)) x3 x4 w1 x0 x5)
  k2K x3 w7 (Y (klq z x6 x4 x5 w1 x7 w6 x8 w3 w4))

lemma kmf : d+j<=b+f+h → d+f+h<=b+j → ¬d<=b → False := fun x0 x1 x2 =>
  kbF (kbt x2 x1) x2 x0

lemma kmg (z : Gap a b c d e f g h i j) : d+f<=b+h+j → c+e<=a+g+i → h+j<=b+d+f → ¬c+e+i<=a+g → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 =>
  kij x2 x4 (k2w z x0 x3 x1 x4)

lemma kmh (z : Gap a b c d e f g h i j) : ¬e+i<=a+c+g → ¬f+h+j<=b+d → j<=b+d → h+j<=b+d+f → i<=g → False := fun x0 x1 x2 x3 x4 =>
  k2S x4 (Y (k2n z (Y (k8L x0)) x1 x3 x4 x2)) (k2T x4 x0)

lemma kmi (z : Gap a b c d e f g h i j) : i<=a+c+e+g → ¬g+i<=a+c+e → j<=b+h → ¬j<=d+f+h → False := fun x0 x1 x2 x3 =>
  k1l z x0 x1 (k9Y x3) (Y (kdZ x3)) (Y (ke1 x3 x2))

lemma kmj (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬f<=b+d → False := fun x0 x1 =>
  ka8 (fun r2 => k9Q (Y (kjK z)) r2 x1) x1 x0

lemma kmk (z : Gap a b c d e f g h i j) : d+j<=b+f+h → c+i<=a+e+g → c+e+g<=a+i → ¬f+h<=d → ¬c+e<=a → f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 =>
  kmj z x5 (fun r3 => k8 z x5 (Y (kjK z)) x0 x1 x2 r3 (k2K x4 x2) x3)

lemma kml : ¬e+i<=a+c+g → ¬g+i<=a+c+e → i<=a+c → False := fun x0 x1 x2 =>
  k3P x2 (fun r1 => k3B r1 x2 x1) x0

lemma kmm (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → ¬c+g+i<=a+e → ¬d+h+j<=b+f → c+i<=a+e+g → h+j<=b+d+f → ¬f<=d → ¬c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (km7 z x3 x4 x2)
  have w1 := Y (fun r3 => k8g r3 x0)
  have w2 := Y (kmg z (Y (ken w0)) w1 x4 x6)
  have w3 := fun r5 => klZ x2 r5 x5
  have w4 := klY z x4 w3
  have w5 := Y (k8X x3)
  have w6 := Y (km8 z w4 w1 w0 x4 w5 x5)
  have w7 := Y (fun rb => kcD x5 rb w2)
  have w8 := kmb z (fun ra => kmk z w6 x3 ra (fun r9 => kbQ r9 x5) w4 w2) w0 w1 w4 (Y (kmi z w5 x0 w7))
  have w9 := Y (kmf w6 w0)
  have w10 := Y (kcj x5)
  have w11 := kme z w9 w7 w0 w4 x6 x1 x2 w10 x3
  have w12 := fun rl => k1c z w5 w8 (Y (kkX z)) w11 rl (kml w8 x0)
  k5X (k1t z x1 w1 x6 (k3j x0) w9 w0 w12) (fun ro => klq z x2 x6 x1 w12 w10 (Y (kal w11)) x3 ro (kaK w11 w12) (kmh z w8 w3 (Y (kaV x4 w11)) x4))

lemma kmn (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → ¬g+i<=a+c+e → h+j<=b+d+f → ¬f<=d → False := fun x0 x1 x2 x3 x4 =>
  have w0 := klY z x3 (kcA x4 (kcv x4 x1))
  have w1 := Y (km7 z x0 x3 x1)
  have w2 := k8I x2
  have w3 := Y (kmm z x2 w2 x1 x0 x3 x4)
  kfF (Y (km8 z w0 (Y (fun r4 => k8g r4 x2)) w1 x3 (Y (k8X x0)) x4)) (km9 z w3 w2 (k1 z (Y (kgl x3)) w3 x2) x0 w1 x1 (Y (kcm x4)) (fun rd => k9o rd x2) (Y (kgm x3)) w0)

lemma kmo (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → g+i<=a+c+e → d<=b → d+f+h<=b+j → c+e<=a+g+i → e+i<=a+c+g → ¬c+e<=a → h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k1d z (kk1 z x4 x7 (Y (ken x3)) x0) x3 x1 x2 (kbC (fun r3 => kmb z x0 x3 x4 x6 r3 x5))

lemma kmp (z : Gap a b c d e f g h i j) : h+j<=b+d+f → d+j<=b+f+h → ¬f+h<=d → c+i<=a+e+g → c+e+g<=a+i → ¬c+e<=a → d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kmg z x6 (Y (fun r4 => k7P r4 x4)) x0 (k2Z x5 (k2K x5 x4)) (kmk z x1 x3 x4 x2 x5)

lemma kmq (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬d+h+j<=b+f → c+e<=a+g+i → h+j<=b+d+f → c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 =>
  have w0 := fun r1 => kM z x3 x1 x0 r1 x4
  k3a x2 w0 (Y (fun r2 => k3h w0 r2 x4))

lemma kmr (z : Gap a b c d e f g h i j) : h<=b → g<=e → ¬d+h+j<=b+f → e<=c+g+i → ¬f<=d → g+i<=a+c+e → ¬f+h<=d+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := fun r3 => k20 z x2 x4 (kcv x4 x2) x1 r3 x3 (Y (kc3 x6 x0))
  k3o x1 (Y (fun r7 => k5 z (Y (kc0 x6)) (Y (fun r5 => kfT r5 x0)) (Y (kjK z)) x5 r7 w0 x4)) w0

lemma kms : d+f+h<=b+j → h+j<=b+d+f → ¬h<=b → False := fun x0 x1 x2 =>
  kdW x2 x1 (kdP x0 x2)

lemma kmt (z : Gap a b c d e f g h i j) : j<=h → ¬d+h+j<=b+f → h<=b → e<=c+g+i → g+i<=a+c+e → g<=e → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  kmr z x2 x5 x1 x3 x6 x4 (k9A x6 x0)

lemma kmu (z : Gap a b c d e f g h i j) : d+j<=b+f+h → c+i<=a+e+g → ¬c+g+i<=a+e → ¬d+h+j<=b+f → g+i<=a+c+e → h+j<=b+d+f → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (km7 z x1 x5 x3)
  have w1 := k7G x6
  have w2 := Y (fun r7 => klz z (fun r6 => k9l r6 x6) x1 r7 x3)
  have w3 := Y (fun r8 => kmd z (fun r5 => k8d r5 x6) x2 w1 w2 w0 r8 x4)
  have w4 := Y (k1c z (Y (k8X x1)) x6 (Y (kkX z)) (kk9 x3 w3) w3)
  have w5 := Y (ka z x0 w0 (Y (klu z w1 x4 w0)) (kmc x2 w2) x4 w2 (Y (k7g (k9a x6) w4)))
  have w6 := Y (k1i z x1 (Y (kjK z)) w3 w5)
  have w7 := Y (kk5 z x0 w6 (Y (kmt z w5 x3 (Y (kms w0 x5)) (Y (k65 x2)) x4 (Y (fun rk => k3P w4 rk x6)))) x2)
  k5q w7 (Y (k5k w7 w6)) (k9r x6)

lemma kmv (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+h+j<=b+f → c+i<=a+e+g → ¬c+e+g<=a+i → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (km7 z x2 x0 x1)
  have w1 := Y (klH z x2)
  have w2 := Y (klu z (k7w x3) x4 w0)
  have w3 := Y (k1d z (kk1 z w1 x0 (Y (ken w0)) x3) w0 x4 w2)
  have w4 := Y (fun rc => kmb z x3 w0 w1 rc (Y (fun rb => kbC rb w3)) (Y (kmu z (Y (kbw w3 w2)) x2 (kmq z x3 x1 w1 x0) x1 x4 x0)))
  have w5 := Y (fun rd => k2Y w4 rd x3)
  have w6 := Y (km3 z x1 x2 x0 w4 w5)
  have w7 := Y (klw z x2 (Y (kf5 w2)) x1 w0 (Y (kms w0 x0)))
  have w8 := Y (k2L w4 w5)
  k5C (kka z w6 x2 x0 w7 (kk9 x1 w6) w5) (km0 z w5 (Y (k82 w4)) x0 x1 x2 (Y (klZ x1 (Y (khe z w4 x0 x3)))) w6 w7) (Y (k78 (Y (k4 z (Y (k9w x4)) w8 w6 (Y (kgl x0)))) w8))

lemma kmw (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → c+i<=a+e+g → h+j<=b+d+f → ¬d+h+j<=b+f → c+e<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r2 => k2Y x4 r2 x0)
  k1 z (Y (kgl x2)) (Y (k2L x4 w0)) (kmv z x2 x3 x1 x0) (Y (km3 z x3 x1 x2 x4 w0))

lemma kmx (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → h+j<=b+d+f → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 =>
  have w0 := Y (klH z x0)
  have w1 := kmq z x3 x1 w0 x2
  have w2 := Y (km7 z x0 x2 x1)
  have w3 := kmv z x2 x1 x0 x3
  have w4 := Y (kmn z x0 x1 w3 x2)
  have w5 := Y (kkX z)
  have w6 := Y (kX z x0 w5 w1 w4)
  have w7 := Y (kcl w4 w6)
  have w8 := Y (k7O x3)
  have w9 := kmw z x3 x0 x2 x1
  have w10 := kmb z x3 w2 w0 w9 (Y (kmi z w8 w3 w7))
  have w11 := fun rd => k8d rd w10
  have w12 := Y (kmf w6 w2)
  have w13 := Y (kf4 w12)
  have w14 := kme z w12 w7 w2 w9 w11 w1 x1 w13 x0
  have w15 := fun rj => k1c z w8 w10 w5 w14 rj (kml w10 w3)
  have w16 := Y (k5X (k1t z w1 w0 w11 (k3j w3) w12 w2 w15))
  have w17 := Y (kct w4)
  have w18 := kaK w14 w15
  have w19 := Y (klw z x0 (Y (kfE w6)) x1 w2 (Y (kms w2 x2)))
  k2O w19 (Y (klq z x1 w11 w1 w15 w13 w17 x0 w16 w18)) (k1A z w11 w19 w1 (Y (k3Y w10)) w17 w15 x1 w5 w13 w18 w16)

lemma kmy (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → ¬d+h+j<=b+f → c+i<=a+e+g → h+j<=b+d+f → i<=g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r2 => k2K r2 (Y (kmx z x2 x1 x3)) x4)
  k1 z (Y (kgl x3)) (Y (k2L w0 x4)) x0 (Y (km3 z x1 x2 x3 w0 x4))

lemma kmz (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬g+i<=a+c+e → c+e+i<=a+g → c+g<=a+e+i → False := fun x0 x1 x2 x3 =>
  k1 z (Y (kgb (Y (kjK z)))) x2 x1 (Y (fun r4 => kkd z x0 x3 r4 (k8I x1) x2))

lemma kmA (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+g<=a+e+i → ¬c+g+i<=a+e → ¬c+e+i<=a+g → g<=e+i → c+e<=a+g+i → d+f+h<=b+j → ¬g+i<=e → ¬d+f+j<=b+h → c<=a+e → f<=d+h → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  have w0 := Y (fun r5 => k1A z x3 x1 x2 x4 x10 x8 x0 (Y (kkX z)) (Y (kf4 x11)) r5 (Y (k5X (k1t z x2 x5 x3 x7 x11 x6 x8))) x9)
  kaK (fun r6 => kas r6 x0 w0) x8 w0

lemma kmB (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → d+f+h<=b+j → i<=a+c+e+g → ¬j<=h → d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 =>
  ka0 (k1l z x2 x0 x3 x1) x3 x4

lemma kmC (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → ¬g+i<=a+c+e → h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kmn z x0 x1 x2 x3)
  have w1 := k8I x2
  have w2 := Y (km7 z x0 x3 x1)
  have w3 := kmy z x2 x1 x0 x3
  have w4 := Y (fun r7 => kjM x0 r7 w3)
  have w5 := Y (kX z x0 (Y (kkX z)) w1 w0)
  have w6 := Y (kcq (Y (kcl w0 w5)) w0)
  have w7 := Y (fun ri => kmA z x1 w4 w1 (fun rc => kmz z w6 x2 rc w4) (Y (k2D w3)) (Y (fun rf => k8g rf x2)) w2 (k3j x2) ri (Y (k33 w3 x0)) (Y (kct w0)) (Y (kmf w5 w2)))
  have w8 := Y (kjK z)
  have w9 := Y (k1i z x0 w8 w7 (Y (fun rj => kmB z x2 w2 (Y (k8X x0)) rj w7)))
  have w10 := k9f x2
  have w11 := Y (kmx z x0 x1 x3)
  k9 z (Y (k7W w11)) (fun rr => k9o rr x2) (kk9 x1 w7) w7 x3 (Y (fun rn => k2 z w1 w9 w8 w5 w0 rn w10)) (Y (kbM w5 (Y (k8 z w6 w8 w5 x0 w11 (Y (kcF w0)) w3)))) (k4N w9 w10)

lemma kmD (z : Gap a b c d e f g h i j) : j<=b → ¬e+g+i<=a+c → h+j<=b+d+f → e+g<=a+c+i → d+f+j<=b+h → d+j<=b+f+h → f<=d → ¬c+g+i<=a+e → c+i<=a+e → ¬h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (k9 z x3 x1 x9 x4 x2 (Y (kk5 z x5 x8 x6 x7)) x0)
  k4O (Y (k8S x8)) w0 (fun r4 => k4P x1 r4 w0)

lemma kmE : ¬c+e+i<=a+g → g+i<=a+c+e → ¬g<=c+e → False := fun x0 x1 x2 =>
  k7h x2 (k7e x2 x0) x1

lemma kmF (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+i<=a+e+g → h+j<=b+d+f → ¬h<=f → d+f+h<=b+j → g+i<=a+c+e → c+e+g<=a+i → f+j<=b+d+h → e<=c → g<=c+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kjK z)
  have w1 := Y (keG x0)
  have w2 := Y (k8 z x7 w0 w1 x1 x6 (Y (kmj z x7)) (fun r5 => kka z x0 x1 x2 (Y (k7S x6)) x3 r5 x8))
  have w3 := k15 z x6 (Y (keM x0)) x4
  have w4 := fun rd => k5i x8 rd (k5o x8 w3)
  have w5 := Y (klH z x1)
  k1i z x1 w0 x0 (Y (ka z w1 x4 (Y (klL z x0)) (kmc w4 w5) x5 w5 x9)) (fun re => kmD z (Y (kbM w1 w2)) w3 x2 (Y (k7W x6)) x0 w1 (Y (kbQ w2)) w4 re x3)

lemma kmG (z : Gap a b c d e f g h i j) : f+j<=b+d+h → c+i<=a+e+g → h+j<=b+d+f → ¬d+h+j<=b+f → ¬f<=d → False := fun x0 x1 x2 x3 x4 =>
  have w0 := klY z x2 (kcA x4 (kcv x4 x3))
  kmk z (Y (km8 z w0 (Y (klH z x1)) (Y (km7 z x1 x2 x3)) x2 (Y (k8X x1)) x4)) x1 (Y (fun r2 => kmv z x2 x3 x1 r2 (Y (fun r1 => kmn z x1 x3 r1 x2 x4)))) (fun ra => kbQ ra x4) w0 x0

lemma kmH (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬c+g+i<=a+e → c+g<=a+e+i → c+e<=a+g+i → d+f+h<=b+j → ¬c+e+g+i<=a → g+i<=a+c+e → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  kmd z (kkd z x0 x2 x7 x1) x1 x5 x3 x4 x7 x6

lemma kmI (z : Gap a b c d e f g h i j) : f+j<=b+d+h → h+j<=b+d+f → c+i<=a+e+g → ¬d+h+j<=b+f → e<=c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kmx z x2 x3 x1)
  have w1 := Y (km7 z x2 x1 x3)
  have w2 := k15 z w0 (Y (kgf x0)) w1
  have w3 := fun r7 => k5i x4 r7 (k5o x4 w2)
  have w4 := Y (fun r9 => k1E z x2 x3 w1 r9 (Y (kms w1 x1)) x4)
  have w5 := Y (fun rb => kmC z x2 x3 rb x1)
  have w6 := Y (kmH z x0 w3 w4 (Y (klH z x2)) w1 (k7E w2) w5)
  have w7 := kk9 x3 w6
  have w8 := Y (kX z x2 (Y (kkX z)) w3 (Y (kmG z x0 x2 x1 x3)))
  have w9 := Y (k9 z (Y (k7W w0)) w2 w7 w6 x1 x4 (Y (kbM w8 (Y (k8 z x0 (Y (kjK z)) w8 x2 w0 (Y (kmj z x0)) (fun rk => kka z w6 x2 x1 w4 w7 rk x4))))))
  k4U w9 (kmF z w6 x2 x1 w7 w1 w5 w0 x0 x4)

lemma kmJ (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+i<=a+e+g → ¬f+j<=b+d+h → h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  have w0 := klY z x3 (fun r5 => kg2 r5 x2)
  k2w z (Y (ken (Y (km7 z x1 x3 x0)))) (k2Z w0 (k2K w0 (Y (kmx z x1 x0 x3)))) (Y (klH z x1)) x2 (Y (kij x3 x2))

lemma kmK (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+i<=a+e+g → h+j<=b+d+f → False := fun x0 x1 x2 =>
  have w0 := Y (fun r1 => kmJ z x0 x1 r1 x2)
  have w1 := kmI z w0 x2 x1 x0
  have w2 := Y (fun r4 => kmC z x1 x0 r4 x2)
  have w3 := Y (kmx z x1 x0 x2)
  have w4 := Y (km7 z x1 x2 x0)
  have w5 := k15 z w3 (Y (kgn x2)) w4
  have w6 := k7E w5
  have w7 := Y (klu z w6 w2 w4)
  have w8 := Y (kbw (Y (k1d z w5 w4 w2 w7)) w7)
  have w9 := Y (kjK z)
  have w10 := fun rf => k1g z w9 (Y (k7W w3)) w8 rf w1
  have w11 := fun rg => kk5 z w8 rg (Y (kmG z w0 x1 x2 x0)) w10 w1
  have w12 := Y (klH z x1)
  k7h (fun rm => ka z w8 w4 w7 (kmc w10 w12) w2 w12 rm (fun rk => k1i z x1 w9 (Y (kmH z w0 w10 (Y (k7S w3)) w12 w4 w6 w2)) rk w11)) (k5C w1 w11) w2

lemma kmL : ¬e+i<=a+c+g → c+e<=a+g+i → i<=c → False := fun x0 x1 x2 =>
  k6H x2 (Y (k6z x2 x1)) x0

lemma kmM (z : Gap a b c d e f g h i j) : ¬c<=a → ¬f+h+j<=b+d → ¬c+e+i<=a+g → d+f+j<=b+h → ¬h<=f → ¬c+g+i<=a+e → d+f+h<=b+j → ¬c+e+g<=a+i → ¬c+e<=a → c+i<=a+e+g → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (keG x3)
  have w1 := Y (klH z x9)
  have w2 := Y (ka z w0 x6 (Y (klL z x3)) (k3a w1 x0) x10 w1 (Y (kmE x2 x10)))
  have w3 := kmb z x7 x6 w1 x8 (Y (fun r7 => k9Y r7 w2))
  have w4 := kmL w3 w1
  have w5 := Y (fun rb => k1P z x10 (Y (keK x3)) w4 rb w3)
  have w6 := Y (fun rf => k3P (Y (k1c z (Y (k9x x10)) w3 (Y (kkX z)) x4 x3)) rf w3)
  have w7 := Y (kjK z)
  have w8 := Y (k1i z x9 w7 x3 w2)
  k2 z x5 w8 w7 w0 (Y (fun ri => kcB (fun rh => k1q z (Y (k3s w6 w1)) w1 x2 rh x1 w6 w5) ri w5)) (fun rm => k48 (Y (k4l x0 w8)) rm w4) (k6P w4 (k8p x0))

lemma kmN (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → ¬h<=f → d+f+j<=b+h → ¬c+g+i<=a+e → c+i<=a+e+g → ¬h+j<=b+d+f → d+f+h<=b+j → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (k8X x4)
  have w1 := k2m z x6 (k7y x0) x5
  have w2 := kj5 z w1 x5 (Y (keM x2))
  have w3 := kmM z (fun r6 => klv z x5 x4 w1 r6 (Y (fun r5 => keJ r5 x2)) x0) (kg5 x5) x0 x2 x1 x3 x6 w1 w2 x4
  have w4 := kmb z w1 x6 (Y (klH z x4)) w2 (Y (kmi z w0 w3 (Y (keI x2))))
  kml w4 w3 (Y (k1c z w0 w4 (Y (kkX z)) x1 x2))

lemma kmO (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → d+f+j<=b+h → c+i<=a+e+g → ¬h+j<=b+d+f → i<=e+g → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := klb x0 x3
  have w1 := fun r2 => k9l r2 x5
  have w2 := Y (klj z w0 x2 x0 w1)
  have w3 := Y (keK x1)
  have w4 := kcB w0 (fun rd => kkT z (Y (klL z x1)) x0 x2 (Y (k8L x5)) x1 w2 rd (fun ra => k1L z x4 x3 x2 (Y (fun r9 => keJ r9 x1)) ra (Y (k3Y x5))))
  k1P z (Y (k1F z w3 w4 (k2j z x0 x3 w1 (kkS z x3)))) w3 (kmL x5 w2) w4 x5

lemma kmP : e+i<=a+c+g → c+i<=a+e+g → ¬i<=a+g → False := fun x0 x1 x2 =>
  k5H (fun r1 => k5m x1 r1 x2) x2 x0

lemma kmQ (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → c+i<=a+e+g → ¬d+f+h<=b+j → d+f+j<=b+h → i<=a+g → c+g<=a+e+i → ¬c<=a → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  klL z x3 (k1K z x5 x0 x1 x3 (Y (k46 x5 x6)) x2 x4)

lemma kmR (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → ¬d+h+j<=b+f → c+i<=a+e+g → ¬c+e+i<=a+g → d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := kmK z x1 x2
  have w1 := kmN z x3 (kk9 x1 x4) x4 x0 x2 w0
  have w2 := klb w1 w0
  have w3 := Y (kjK z)
  have w4 := fun rd => klv z w0 x2 (k2z z x1 w3 w1 (Y (klK z x1)) (Y (fun r9 => kbD w1 r9 (Y (klL z x4)))) (k2h z (Y (keM x4)) w0)) rd (Y (fun r5 => keJ r5 x4)) x3
  have w5 := Y (k1i z x2 w3 x4 (Y (kk4 w1 x4)))
  have w6 := Y (k4l w4 w5)
  have w7 := fun rk => kmQ z x3 x2 w1 x4 (Y (kmP (Y (kmO z w1 x4 x2 w0 (Y (k4F w4 x2)))) x2)) rk w4
  have w8 := fun rm => klQ z x4 (Y (klH z x2)) w1 rm w7
  have w9 := Y (fun rr => kcB w2 rr (Y (fun rq => k1F z (Y (keK x4)) rq (k4h w6 (k4i w6 w8)) w8)))
  kch w2 w9 (Y (kY z x2 w3 w7 (Y (fun rt => k32 (Y (k8R w5)) rt w7)) w9 (Y (keH x4))))

lemma kmS (z : Gap a b c d e f g h i j) : g<=c+e → c+e<=a+g+i → ¬g+i<=e → g+i<=a+c+e → d+f+j<=b+h → ¬h+j<=b+d+f → ¬c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r2 => klQ z x4 x1 r2 x3 x6)
  have w1 := fun r9 => k7S r9 x6
  k9Y (k1j z w0 (Y (fun r6 => k8L r6 x6)) x1 (kj5 z w1 x5 (Y (keM x4))) w1 (Y (k6z (Y (kiZ x3 x6)) x1))) (Y (ka z (Y (keG x4)) w0 (Y (klu z (k7C x6) x3 w0)) x2 x3 x1 x0))

lemma kmT (z : Gap a b c d e f g h i j) : e+i<=a+c+g → c+e<=a+g+i → ¬h+j<=b+d+f → j<=b+d+f+h → g<=c+e → d+j<=b+f+h → ¬g+i<=e → d<=b → g+i<=a+c+e → d+f+h<=b+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := k2m z x9 (k7v (k2h z x3 x2)) x2
  kmb z w0 x9 x1 (kj5 z w0 x2 x3) (Y (fun r5 => k9Y r5 (Y (ka z x5 x9 x7 x6 x8 x1 x4)))) x0

lemma kmU : c+g<=a+e+i → c+e+i<=a+g → ¬c<=a → False := fun x0 x1 x2 =>
  k46 x0 x2 (fun r1 => k3V x2 r1 x1)

lemma kmV (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+i<=a+e+g → ¬d+h+j<=b+f → ¬c+g+i<=a+e → False := fun x0 x1 x2 x3 =>
  have w0 := Y (klL z x0)
  have w1 := Y (fun r2 => kmR z x3 x2 x1 r2 x0)
  have w2 := Y (klH z x1)
  have w3 := kmK z x2 x1
  have w4 := Y (keM x0)
  have w5 := Y (kgb (Y (kjK z)))
  have w6 := Y (fun r9 => k1 z w5 w1 r9 x0)
  have w7 := Y (k4 z (Y (k9w w6)) w1 x0 w5)
  have w8 := kmc x3 w2
  have w9 := k1L z (Y (k4p (fun ri => k1W z (Y (fun rh => k7t (k2h z w4 w3) rh (Y (k78 w7 w1)))) ri w3 x0))) w3 x1 (Y (fun rm => keJ rm x0)) (Y (kmU (Y (kmS z w7 w2 w8 w6 x0 w3)) w1))
  kz z x0 w2 (kmT z (Y (k8d w1)) w2 w3 w4 w7 (Y (keG x0)) w8 w0 w6) (fun ro => k3C ro w9) w6 w0 (Y (k41 w7 w9))

lemma kmW (z : Gap a b c d e f g h i j) : c<=a → c+i<=a+e+g → d+f+j<=b+h → ¬d+h+j<=b+f → ¬d+f+h<=b+j → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjK z)
  have w1 := fun r6 => km7 z x1 r6 x3 x4
  have w2 := k2z z x3 w0 x4 (Y (klK z x3)) (Y (fun r5 => k9V r5 (Y (kk4 x4 x2)))) (k2h z (Y (kel x4)) w1)
  have w3 := Y (fun rb => keJ rb x2)
  have w4 := k1L z (Y (k4D x0 w2)) w1 x1 w3 x0
  have w5 := Y (kmV z x2 x1 x3)
  kz z x2 (Y (klm z x1 x4)) x4 (fun rd => k3C rd w4) (Y (fun rl => k8I rl w5)) (Y (klL z x2)) (Y (k41 (Y (k4 z (Y (k8J w5)) (Y (klv z w1 x1 w2 x0 w3)) x2 (Y (kgb w0)))) w4))

lemma kmX (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+i<=a+e+g → ¬d+h+j<=b+f → c<=a → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kmW z x3 x1 x0 x2)
  have w1 := kmK z x2 x1
  have w2 := Y (fun r3 => keJ r3 x0)
  have w3 := Y (keM x0)
  have w4 := k2m z w0 (k7v (k2h z w3 w1)) w1
  have w5 := Y (klv z w1 x1 w4 x3 w2)
  have w6 := Y (kmV z x0 x1 x2)
  kmT z (Y (k8d w5)) (Y (klH z x1)) w1 w3 (Y (k4 z (Y (k8J w6)) w5 x0 (Y (kgb (Y (kjK z)))))) (Y (keG x0)) (k3e (k1L z (Y (k4D x3 w4)) w1 x1 w2 x3)) (Y (klL z x0)) (Y (fun rl => k8I rl w6)) w0

lemma kmY (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d+f+j<=b+h → ¬d+h+j<=b+f → False := fun x0 x1 x2 =>
  have w0 := kmX z x1 x0 x2
  k3a (Y (klH z x0)) w0 (Y (fun r3 => k3h w0 r3 (Y (kmV z x1 x0 x2))))

lemma kmZ (z : Gap a b c d e f g h i j) : ¬j<=f+h → d+f+h<=b+j → ¬c+e+g+i<=a → g+i<=a+c+e → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  klu z x2 x3 x1 (fun r1 => k1d z x4 x1 x3 r1 x0)

lemma kn0 (z : Gap a b c d e f g h i j) : ¬j<=b+h → c+i<=a+e+g → ¬c+g+i<=a+e → f<=d → False := fun x0 x1 x2 x3 =>
  kcl x3 (Y (kX z x1 (Y (kkX z)) x2 x3)) x0

lemma kn1 (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → c+i<=a+e+g → ¬c+g+i<=a+e → ¬c+e+g<=a+i → d+f+h<=b+j → c+e+i<=a+g → ¬c+e<=a → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := k1j z x4 (Y (k8d x5)) (Y (fun r3 => k87 r3 x5)) x6 x3 (Y (k8b x5))
  have w1 := Y (k8e x5)
  have w2 := fun r8 => kmZ z (kbC w0) x4 x0 r8 (fun r7 => k10 z x0 r7 w0)
  have w3 := fun r9 => kmi z w1 w2 r9 w0
  have w4 := kcD (kn0 z w3 x1 x2) w3
  k29 z (k9Y w0) w4 w1 w2 (kZ z w4 x5 x0)

lemma kn2 (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → ¬c+e+g+i<=a → ¬d+f+j<=b+h → ¬c+e+g<=a+i → ¬c+e<=a → c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (fun r1 => k8a r1 x5)
  have w1 := fun r4 => kn1 z x1 w0 x0 x3 r4 x5 x4
  have w2 := fun r5 => kk0 z (Y (fun r3 => k87 r3 x5)) w0 x3 w1 r5 x4 x2
  have w3 := kbD w1 w2
  have w4 := kbF w2 w3
  have w5 := fun r8 => kX z w0 (Y (kkX z)) x0 r8 w4
  kcD w5 (kcz w5 w4) (Y (fun rd => k26 z w1 rd (kku z x1 w3 w2) (k9V w2) (Y (k8d x5))))

lemma kn3 (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → c+i<=a+e+g → ¬c+g+i<=a+e → ¬h+j<=b+d+f → ¬d+f+j<=b+h → ¬d+f+h<=b+j → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := klJ z x4 x1 x5 x3
  have w1 := kbF w0 (kbD x5 w0)
  have w2 := fun r6 => kX z x1 (Y (kkX z)) x2 r6 w1
  have w3 := k2j z x5 x3 (fun ra => k9o ra x0) (kkS z x3)
  have w4 := fun rc => k7W rc w3
  kaE (fun rl => k1F z rl (kcB (klb x5 x3) w2) w3 x0) (k2w z (Y (keQ x3)) (kn2 z x2 (k7H x0) x4 w4 (kj5 z w4 x3 (Y (kel x5)))) (Y (klm z x1 x5)) (kcD w2 (kcz w2 w1)))

lemma kn4 : ¬g+i<=a+c+e → e+g<=a+c+i → i<=e → False := fun x0 x1 x2 =>
  k4i x2 x0 (Y (fun r1 => k4h x2 r1 x1))

lemma kn5 (z : Gap a b c d e f g h i j) : h<=b+d+f → ¬h+j<=b+d+f → ¬h<=b → e+g<=a+c+i → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 =>
  k2x z x1 (Y (k8L x4)) (fun r3 => k9l r3 x4) x3 x0 x2 (k5h x4)

lemma kn6 : ¬e+g+i<=a+c → c+i<=a+e+g → e+g<=c → False := fun x0 x1 x2 =>
  k4P x0 (Y (k4O x1 x2)) x2

lemma kn7 (z : Gap a b c d e f g h i j) : e+g<=a+c+i → ¬d+h+j<=b+f → ¬c+e+i<=a+g → ¬c+g+i<=a+e → c+i<=a+e+g → ¬j<=h → ¬g+i<=a+c+e → ¬c+i<=a+e → ¬d+f<=b+h → ¬h<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := kmC z x4 x1 x6
  have w1 := Y (kn5 z (Y (keN x8)) w0 x9 x0)
  have w2 := kmR z x3 x1 x4 x2
  have w3 := kdU (kdP (Y (kn3 z x6 x4 x3 w0 w2)) x9) x8
  have w4 := kn0 z w3 x4 x3
  have w5 := kcD w4 w3
  k2S (Y (klq z x1 x2 x3 w2 (Y (kcj w4)) (Y (kd1 x9 (Y (k29 z x5 w5 (Y (k8X x4)) x6)))) x4 (Y (k63 (Y (kmP w1 x4)) x7)) (ka1 x5 (keU x9)))) x0 (fun ro => kL z w0 w1 x0 x4 w2 ro (k2w z (Y (keQ w0)) x2 (Y (klH z x4)) w5) (kn6 (fun rm => k9o rm x6) x4))

lemma kn8 (z : Gap a b c d e f g h i j) : ¬j<=h → ¬d+h+j<=b+f → c+i<=a+e+g → ¬g+i<=a+c+e → ¬c<=a → e+g<=a+c+i → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := kmC z x2 x1 x3
  have w1 := k8I x3
  have w2 := fun r6 => kmY z x2 r6 x1
  have w3 := k4u (Y (k4F x4 x2)) x4
  have w4 := kn2 z w1 (k7H x3) w2 w3 (fun r3 => k82 r3 x4)
  have w5 := kn4 x3 x5
  have w6 := fun rg => k1D z w3 x3 (kef (k1l z (Y (k8X x2)) x3 x0 (Y (kn3 z x3 x2 w1 w0 w2)))) rg w5
  have w7 := Y (kn7 z x5 x1 w4 w1 x2 x0 x3 (fun rb => k4l x4 rb w5) w6)
  have w8 := kdU (kdR w0 w7) w6
  have w9 := kn0 z w8 x2 w1
  have w10 := k2w z (Y (keQ w0)) w4 (Y (klH z x2)) (kcD w9 w8)
  kaO w10 (fun ro => kaL ro w6 w10) (Y (fun rp => kcw w9 rp w7))

lemma kn9 (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → ¬g+i<=a+c+e → ¬d+f+h<=b → c+e<=a+g+i → ¬d+f+j<=b+h → ¬c+e+i<=a+g → ¬c+g+i<=a+e → ¬g+i<=e → d+f+h<=b+j → ¬c+e+g<=a+i → ¬f<=d → d+f<=b+h+j → h<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  have w0 := k2w z x11 x5 x3 x0
  have w1 := Y (kcu x10 (Y (kaQ w0 x12)))
  k4d (Y (k1D z x9 x1 x2 (Y (fun r4 => kaL w1 r4 w0)))) (Y (k79 (k1t z x6 x3 x5 x7 w1 x8 x4))) (k1N z x0 x5 (Y (kaz w0)))

lemma kna (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → d+f<=b+h+j → c+e<=a+g+i → ¬f<=b+d+h → False := fun x0 x1 x2 x3 =>
  k2w z x1 x0 x2 (fun r2 => kgd r2 x3) (Y (kaE x3))

lemma knb (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → j<=h → False := fun x0 x1 =>
  k9R x1 (Y (k9Q (Y (kjK z)) x1)) x0

lemma knc (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → ¬f+j<=b+d+h → ¬d+h+j<=b+f → c+i<=a+e+g → ¬c<=a → ¬f<=d → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := knb z x1
  have w1 := k8I x0
  have w2 := fun r4 => kmn z x3 x2 x0 r4 x5
  have w3 := keJ x1
  have w4 := Y (kn3 z x0 x3 w1 w2 w3)
  have w5 := Y (fun r9 => k8g r9 x0)
  have w6 := k4u (Y (k4F x4 x3)) x4
  have w7 := fun re => kn1 z (k7H x0) x3 w1 w6 w4 re (fun rd => k82 rd x4)
  have w8 := Y (keQ w2)
  kcB (kn9 z x1 x0 (kef (k1l z (Y (k8X x3)) x0 w0 w4)) w5 w3 w7 w1 (k3j x0) w4 w6 x5 w8) x5 (Y (fun rk => k1F z (Y (kna z w7 w8 w5)) rk (kn8 z w0 x2 x3 x0 x4) x0))

lemma knd (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → ¬h+j<=b+d+f → c+i<=a+e+g → ¬d+f+j<=b+h → ¬c+e+i<=a+g → ¬c+g+i<=a+e → g+i<=a+c+e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := fun r2 => kmd z x4 x5 x0 (Y (klH z x2)) r2 x3 x6
  klJ z x3 x2 w0 x1 (Y (kle z w0 x0 x6))

lemma kne (z : Gap a b c d e f g h i j) : ¬c<=a → ¬d+h+j<=b+f → c+i<=a+e+g → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 =>
  have w0 := k7A x0
  have w1 := kmJ z x1 x2 x3
  have w2 := keJ x3
  have w3 := k3h x0 (k3a (Y (klt z x3 w1 x1 x2)) x0)
  have w4 := Y (knc z (knd z w0 w1 x2 w2 (kn2 z w3 w0 w2 (k4u (Y (k4F x0 x2)) x0) (fun r4 => k82 r4 x0)) w3) x3 x1 x2 x0)
  kcq (Y (kcl w4 (Y (kX z x2 (Y (kkX z)) w3 w4)))) w4 x3

lemma knf (z : Gap a b c d e f g h i j) : ¬c+g+i<=a+e → ¬d+h+j<=b+f → ¬c+e+i<=a+g → c+i<=a+e+g → ¬c+e<=a → ¬g+i<=a+c+e → ¬c+e+g<=a+i → ¬g+i<=e → f<=d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kX z x3 (Y (kkX z)) x0 x8)
  have w1 := kmR z x0 x1 x3 x2
  have w2 := Y (kn3 z x5 x3 x0 (fun r3 => kmx z x3 x1 r3 x6) w1)
  have w3 := Y (kmf w0 w2)
  have w4 := Y (kcl x8 w0)
  have w5 := Y (kf4 w3)
  have w6 := Y (klH z x3)
  have w7 := kmb z x6 w2 w6 x4 (Y (kmi z (Y (k8X x3)) x5 w4))
  have w8 := Y (k8L w7)
  have w9 := Y (kct x8)
  have w10 := Y (fun rl => klq z x1 x2 x0 w1 w5 w9 x3 (Y (k5X (k1t z x0 w6 x2 x7 w3 w2 w1))) rl (fun ri => k2O w8 ri (fun rh => kmA z x1 w8 x0 x2 (Y (k3Y w7)) w6 w2 x7 w1 rh w9 w3)))
  kaK (kme z w3 w4 w2 x4 x2 x0 x1 w5 x3) w1 w10

lemma kng (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+i<=a+e+g → ¬c<=a → False := fun x0 x1 x2 =>
  have w0 := k4u (Y (k4F x2 x1)) x2
  have w1 := k7A x2
  have w2 := kmK z x0 x1
  have w3 := fun r5 => kmY z x1 r5 x0
  have w4 := fun r6 => k82 r6 x2
  have w5 := Y (klH z x1)
  have w6 := k3a w5 x2
  have w7 := k3h x2 w6
  have w8 := kn2 z w7 w1 w3 w0 w4
  have w9 := knd z w1 w2 x1 w3 w8 w7
  have w10 := Y (kn3 z w9 x1 w7 w2 w3)
  have w11 := knf z w7 x0 w8 x1 w4 w9 w0 w6
  have w12 := Y (fun rf => kcD w11 rf (Y (kne z x2 x0 x1)))
  have w13 := kmb z w0 w10 w5 w4 (Y (kmi z (Y (k8X x1)) w9 w12))
  have w14 := Y (k8L w13)
  have w15 := Y (kmf (Y (fun rk => kcz w11 rk w12)) w10)
  have w16 := Y (k5X (k1t z w7 w5 w8 w6 w15 w10 w3))
  have w17 := Y (kcj w11)
  have w18 := kme z w15 w12 w10 w4 w8 w7 x0 w17 x1
  have w19 := Y (kal w18)
  have w20 := kaK w18 w3
  klq z x0 w8 w7 w3 w17 w19 x1 w16 w20 (fun rv => k2O w14 rv (k1A z w8 w14 w7 (Y (k3Y w13)) w19 w3 x0 (Y (kkX z)) w17 w20 w16))

lemma knh (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → ¬c+g+i<=a+e → ¬d+h+j<=b+f → d+f+h<=b+j → ¬g+i<=e → c+i<=a+e+g → ¬c+e+g<=a+i → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (kng z x2 x5)
  have w1 := Y (fun r6 => k3g r6 w0 x4)
  kal (k2w z (Y (kaf x7 (kad x7 x2))) x0 w1 (fun r5 => klv z (fun r4 => kmx z x5 x2 r4 x6) x5 x6 w0 r5 x0)) (fun rc => kmA z x2 (Y (kkY w0 x0)) x1 x0 (Y (fun rb => k44 w0 rb x0)) w1 x3 x4 (kmR z x1 x2 x5 x0) (Y (k8w w0)) rc x7)

lemma kni (z : Gap a b c d e f g h i j) : d+f+h<=b+j → c+e+i<=a+g → ¬g+i<=a+c+e → ¬h+j<=b+d+f → False := fun x0 x1 x2 x3 =>
  have w0 := k7H x2
  have w1 := k2m z x0 w0 x3
  have w2 := fun r6 => kj5 z w1 x3 r6 (Y (kn1 z w0 (Y (fun r2 => k8a r2 x1)) (k8I x2) w1 x0 x1))
  have w3 := fun r7 => kgf r7 w2
  kZ z w3 x1 w0 (Y (k29 z (fun r8 => kaa r8 w2) w3 (Y (k8e x1)) x2))

lemma knj (z : Gap a b c d e f g h i j) : d+f+h<=b+j → c+i<=a+e+g → ¬g+i<=a+c+e → ¬d+h+j<=b+f → False := fun x0 x1 x2 x3 =>
  have w0 := kmC z x1 x3 x2
  have w1 := fun r2 => kni z x0 r2 x2 w0
  have w2 := Y (ken x0)
  have w3 := Y (fun r4 => k8g r4 x2)
  have w4 := k8I x2
  have w5 := Y (kkX z)
  have w6 := k3j x2
  have w7 := k2m z x0 (k7H x2) w0
  have w8 := knh z w1 w4 x3 x0 w6 x1 w7
  have w9 := kbF (kbt w8 x0) w8
  have w10 := fun re => kX z x1 w5 w4 re w9
  have w11 := Y (kng z x3 x1)
  have w12 := fun rg => klv z w0 x1 w7 w11 rg w1
  have w13 := keg w8
  have w14 := kmR z w4 x3 x1 w1
  have w15 := kn9 z w12 x2 w13 w3 w14 w1 w4 w6 x0 w7 w10 w2
  have w16 := Y (fun rl => k1F z (Y (kna z w1 w2 w3)) (kcB w15 w10) rl x2)
  have w17 := Y (kkY w11 w1)
  have w18 := fun rx => k1A z w1 w17 w4 (Y (fun rp => k44 w11 rp w1)) (Y (kal (k2w z w2 w1 w3 w12))) w14 x3 w5 (Y (kW z (Y (k8X x1)) x2 (k9H w8 (Y (keo x0))) w9)) (keX w8) rx (Y (k8w w11))
  k1D z w7 x2 w13 (Y (fun rB => keN rB (fun rA => k2x z w0 w17 (fun rz => k9o rz x2) w16 rA w15 (k5e w18)))) (kn4 x2 w16)

lemma knk (z : Gap a b c d e f g h i j) : ¬c+e+g+i<=a → g+i<=a+c+e → ¬j<=b+d+f+h → False := fun x0 x1 x2 =>
  kmZ z (fun r1 => kbI r1 x2) (Y (fun r2 => kel r2 x2)) x0 x1 (fun r4 => k10 z x0 r4 (ke5 x2))

lemma knl (z : Gap a b c d e f g h i j) : g+i<=a+c+e → c+e<=a+g+i → d+f+h<=b+j → ¬h+j<=b+d+f → ¬c+e+g<=a+i → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := k7w x4
  have w1 := fun r4 => kmb z x4 x2 x1 (kj5 z x4 x3 (Y (knk z w0 x0))) r4 x5
  k1d z (fun r5 => k10 z w0 r5 w1) x2 x0 (Y (klu z w0 x0 x2)) (kbC w1)

lemma knm (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → d+f+h<=b+j → ¬d+h+j<=b+f → c+e+i<=a+g → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k8a r1 x3)
  have w1 := kmJ z x2 w0 x0
  have w2 := Y (fun r6 => knl z (Y (fun r4 => kni z x1 x3 r4 w1)) (Y (fun r5 => k87 r5 x3)) x1 w1 r6 (Y (k8d x3)))
  have w3 := Y (fun r7 => k2m z x1 r7 w1 w2)
  have w4 := Y (fun r8 => k7E r8 w3)
  have w5 := Y (ken x1)
  klo z w4 x0 w0 w1 x2 (fun rf => k25 z w0 x2 w5 (keJ x0) w4 rf (klI w5 x2) (Y (fun rb => kO z (Y (kgc x0)) w1 w2 (Y (fun ra => k7x ra w3)) rb x3)))

lemma knn (z : Gap a b c d e f g h i j) : g+i<=a+c+e → d+f+h<=b+j → c+e<=a+g+i → ¬h+j<=b+d+f → ¬d+h+j<=b+f → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := knm z x5 x1 x4
  have w1 := k7y w0
  have w2 := knl z x0 x2 x1 x3 (k2m z x1 w1 x3)
  have w3 := Y (ken x1)
  kbz (Y (k1d z (fun r5 => k9l r5 w2) x1 x0 (Y (klu z w1 x0 x1)))) (kaU (k2w z w3 w0 x2 x5) x5) (Y (fun rb => k1P z x0 (Y (kna z w0 w3 x2)) (kmL w2 x2) rb w2))

lemma kno (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d+f+h<=b+j → ¬d+h+j<=b+f → False := fun x0 x1 x2 =>
  have w0 := kmK z x2 x0
  have w1 := Y (fun r3 => knj z x1 x0 r3 x2)
  have w2 := Y (klH z x0)
  have w3 := Y (knn z w1 x1 w2 w0 x2)
  have w4 := k2m z x1 (k7v (k2h z (Y (kgf w3)) w0)) w0
  k8d (Y (klv z w0 x0 w4 (Y (kng z x2 x0)) w3)) (knl z w1 w2 x1 w0 w4)

lemma knp (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+h+j<=b+f → False := fun x0 x1 =>
  have w0 := fun r1 => kno z x0 r1 x1
  have w1 := kmK z x1 x0
  have w2 := fun r3 => kmY z x0 r3 x1
  have w3 := fun r8 => kle z w0 (k7v (k2h z (Y (kel w0)) w1)) r8 (klJ z w2 x0 w0 w1)
  kn3 z w3 x0 (k8I w3) w1 w2 w0

lemma knq : ¬d+f+h<=b+j → d+j<=b+f+h → ¬j<=f+h → False := fun x0 x1 x2 =>
  kbF x2 (kbD x0 x2) x1

lemma knr (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬d+f+h<=b+j → ¬c+e+g<=a+i → ¬g+i<=a+c+e → c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r2 => k8a r2 x4)
  have w1 := kmz z x0 x3 x4
  have w2 := Y (fun rc => kn2 z (k8I x3) (k7w x2) (k1 z (Y (kgb (Y (kjK z)))) x4 x3) x2 rc x4)
  k2d z (ke6 x1) (Y (k24 z (Y (kfl (Y (knp z w0)))) (Y (kjM w0 w1)) x4 w2)) (Y (k82 w2)) x4 (k3U w2 (k8r w1))

lemma kns : ¬c+e+i<=a+g → ¬c+e+g<=a+i → c+e<=a → False := fun x0 x1 x2 =>
  k2Y x2 (fun r1 => k2L x2 r1 x0) x1

lemma knt : ¬c+e+i<=a+g → ¬g+i<=a+c+e → i<=a → False := fun x0 x1 x2 =>
  k7e (k7b x2 x1) x0 x2

lemma knu (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → c+i<=a+e+g → ¬g+i<=a+c+e → ¬d+f+h<=b+j → f+j<=b+d+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (knp z x1)
  have w1 := Y (kfh w0)
  have w2 := Y (klm z x1 x3)
  have w3 := knr z x4 x3 x0 x2
  have w4 := Y (kk0 z w2 x1 x0 x3 (Y (knq x3 w1)) (kns w3 x0))
  have w5 := Y (kk4 x3 w4)
  have w6 := Y (kjK z)
  have w7 := Y (k1i z x1 w6 w4 w5)
  have w8 := knt w3 x2
  have w9 := fun rc => k5k rc w7 w8
  have w10 := Y (k1D z x0 x2 (kee x3) (Y (keC w4)))
  have w11 := Y (kl6 z w0)
  have w12 := k1k z (k4f w10 w8) (k5G w9 w8) (Y (k9W w5)) w6 (Y (kkX z)) x4 (Y (fun rn => kfT rn w11))
  have w13 := fun rs => k1K z (Y (k8L w12)) w3 x1 w4 (Y (k3Y w12)) x3 rs (Y (klL z w4))
  have w14 := Y (fun rC => k1q z (Y (k8x (kml w12 x2))) w2 w3 w11 rC (Y (k3M w13 (Y (k4n w10)))) (Y (fun rx => k1F z (Y (kgd x4)) rx (fun rv => kn4 x2 rv w10) x2)))
  kcA (fun re => kk5 z w1 w7 re (k8I x2) w9) (kb z (Y (k9v x2)) w12 w0 w14 (k5Z w7 w13)) w14

lemma knv (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+f+h<=b+j → ¬c+e+g<=a+i → ¬g+i<=a+c+e → False := fun x0 x1 x2 x3 =>
  have w0 := knu z x2 x0 x3 x1
  have w1 := k26 z x1 w0 (fun r4 => k9o r4 x3) (knb z w0)
  k8d (Y (fun ra => kmg z (Y (fun r6 => k2u z w0 (Y (k9v x3)) r6 w1)) (Y (klm z x0 x1)) (Y (kfl (Y (knp z x0)))) ra w0)) w1

lemma knw (z : Gap a b c d e f g h i j) : f<=d+h → c+g<=a+e+i → d+h+j<=b+f → ¬c+g+i<=a+e → i<=a+g → ¬i<=g → ¬d+f+h<=b+j → f<=d → c+e<=a → i<=c+e+g → f<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := Y (kcn (Y (kcg x2 x7)) x7)
  kc z x2 x1 (Y (fun r9 => kcS x2 r9 x0)) (k2W x5 (fun r3 => ki z x6 x9 r3 w0 x10)) x0 x3 (Y (k63 x4 (fun r7 => km1 z (Y (kfh x2)) x7 x6 w0 (ke6 x6) x8 r7 x10 x5)))

lemma knx (z : Gap a b c d e f g h i j) : d+h+j<=b+f → j<=b → c+g<=a+e+i → f<=d+h → f<=d → ¬e<=c → i<=a+g → ¬c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k2 z x7 (Y (fun r2 => k63 x6 r2 (kc z x0 x2 x1 x5 x3 x7))) (Y (kjK z)) (Y (kfh x0)) x4 x5 (k5A x5 x7)

lemma kny (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → c+i<=a+e+g → ¬g+i<=a+c+e → c+e<=a → False := fun x0 x1 x2 x3 =>
  have w0 := Y (knp z x1)
  have w1 := Y (fun r3 => klY z (Y (kfl w0)) r3 x3)
  have w2 := Y (kg2 w1)
  have w3 := Y (kfh w0)
  have w4 := Y (fun r8 => knv z x1 x0 r8 x2)
  have w5 := Y (k7S w4)
  have w6 := fun ra => kmz z w2 x2 ra w5
  have w7 := fun rb => k2L x3 rb w6
  have w8 := Y (k8 z w2 (Y (kjK z)) w3 x1 w4 (Y (kg1 w1)) w7)
  have w9 := Y (kbR w8)
  have w10 := k8I x2
  have w11 := Y (k82 x3)
  have w12 := Y (k2B z (ke6 x0) w11 w4 w1)
  have w13 := Y (k4y w12 (Y (k85 x3)))
  have w14 := Y (kbQ w8)
  have w15 := Y (fun rt => knx z w0 (Y (kkF w1 w3)) w5 w9 w14 rt w13 w10)
  kf z w3 (Y (kkX z)) w2 (Y (kfg w0)) (Y (fun rv => k44 w11 rv w6)) x1 (Y (k5r w15 w13)) w5 w13 (Y (k5u w15)) w9 (Y (kb7 (knw z w9 w5 w0 w10 w13 w7 x0 w14 x3 (Y (k4C w12))) (Y (fun ro => kfT ro (Y (kl6 z w0))))))

lemma knz (z : Gap a b c d e f g h i j) : f+h+j<=b+d → ¬d+f+h<=b+j → g<=e+i → c+i<=a+e+g → f<=d+h → c+g<=a+e+i → ¬c+e<=a → ¬i<=g → e<=c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (fun r2 => km7 z x3 (Y (fun r1 => kg5 r1 x0)) r2 x1)
  have w1 := Y (k5m x3 x8)
  kb6 (kf z (Y (kfh w0)) (Y (kkX z)) (Y (kg2 x0)) (Y (kfg w0)) x2 x3 (Y (k5r x8 w1)) x5 w1 (Y (k5u x8)) x4) (kfM (ki z x1 (Y (k7u x6 w1)) (Y (fun rb => k2W x7 rb x8)) x0)) (Y (kl6 z w0))

lemma knA (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → c+i<=a+e+g → ¬c+e<=a → c+e+g<=a+i → f+h+j<=b+d → ¬c+g+i<=a+e → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (fun r2 => km7 z x1 (Y (fun r1 => kg5 r1 x4)) r2 x0)
  have w1 := k2K x2 x3
  have w2 := Y (kfh w0)
  have w3 := Y (k8 z (Y (kg2 x4)) (Y (kjK z)) w2 x1 x3 (Y (kg1 x4)) w1)
  have w4 := Y (kbR w3)
  have w5 := Y (k7S x3)
  have w6 := knz z x4 x0 (Y (k2D w1)) x1 w4 w5 x2 w1
  have w7 := Y (kbM w2 w3)
  kb z (Y (k8C x5)) (k5H w6 (fun rh => knx z w0 w7 w5 w4 (Y (kbQ w3)) w6 rh x5)) w0 x4 (kc z w0 w5 w7 w6 w4 x5) (Y (kbL w3 (Y (kff w0))))

lemma knB (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → ¬e+g+i<=a+c → c+e+g<=a+i → ¬c+e<=a → c+i<=a+e+g → ¬f+h<=d → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (knp z x4)
  have w1 := Y (kfh w0)
  have w2 := kmk z w1 x4 x2 x5 x3
  k26 z x0 w2 x1 (knb z w2) (Y (k2u z w2 (Y (k7X x2)) (kmp z (Y (kfl w0)) w1 x5 x4 x2 x3)))

lemma knC (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬g+i<=a+c+e → ¬d+f+h<=b+j → False := fun x0 x1 x2 =>
  have w0 := Y (fun r2 => knv z x0 x2 r2 x1)
  have w1 := kny z x2 x0 x1
  have w2 := Y (knB z x2 (fun r1 => k9o r1 x1) w0 w1 x0)
  kbM (Y (kfh (Y (knp z x0)))) w2 (fun r9 => kbN w2 r9 (fun r8 => knA z x2 x0 w1 w0 r8 (k8I x1)))

lemma knD (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → ¬g+i<=a+c+e → c+e<=a+g+i → d+f+h<=b+j → ¬c+e+i<=a+g → d<=b → h<=b → c<=a+i → ¬f+h+j<=b+d → ¬e<=c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := k1q z x7 x2 x4 x6 x8 (Y (fun r3 => k3m r3 x9))
  k1D z x0 x1 (kej w0) (Y (keC (Y (fun ra => k1t z (k8I x1) x2 x4 (k3j x1) x5 x3 ra (Y (fun r7 => k5X r7 x9)))))) (kn4 x1 (Y (fun r5 => k1F z (Y (kna z x4 (Y (ken x3)) x2)) w0 r5 x1)))

lemma knE (z : Gap a b c d e f g h i j) : j<=b → ¬g+i<=a+c+e → c+i<=a+e+g → ¬c+e<=a → ¬f+h+j<=b+d → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (knC z x2 x1)
  have w1 := Y (knj z w0 x2 x1)
  have w2 := Y (kfl w1)
  have w3 := fun r5 => kbN r5 x0 x4
  have w4 := Y (fun r6 => kbX w3 r6 x0)
  have w5 := fun r7 => kmp z w2 w4 w3 x2 r7 x3 (Y (ken w0))
  have w6 := Y (fun r8 => k8g r8 x1)
  have w7 := k8I x1
  have w8 := kmb z w5 w0 w6 x3 (Y (kmi z (Y (k8X x2)) x1 (Y (kfW x0))))
  have w9 := Y (knD z w5 x1 w6 w0 (fun rb => kn1 z (k7H x1) x2 w7 w5 w0 rb x3) (Y (kmf w4 w0)) (Y (kl6 z w1)) (Y (k31 (kmh z w8 x4 (Y (kfX x0)) w2) (Y (kjY w6 x2)))) x4)
  have w10 := Y (fun rr => kc z w1 (Y (k8L w8)) x0 rr (Y (k1w z (Y (kgK z)) w1 w8 x1 (kml w8 x1))) w7 w9)
  k5r w10 (Y (k5m x2 w10)) w8

lemma knF (z : Gap a b c d e f g h i j) : d+f<=b+h+j → c+e<=a+g+i → i<=a+c+e+g → ¬g+i<=a+c+e → d+h+j<=b+f → ¬j<=b → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := kd2 x5 (kcS x4 x5)
  k29 z (knb z w0) w0 x2 x3 (kZ z w0 (Y (fun r5 => k2w z x0 r5 x1 w0 (Y (fun r4 => kaN r4 x4 (kf1 x5))))) (k7H x3))

lemma knG : ¬e+i<=a+c+g → c+i<=a+e+g → e<=c → False := fun x0 x1 x2 =>
  k5r x2 (Y (k5m x1 x2)) x0

lemma knH (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → c+i<=a+e+g → ¬g+i<=a+c+e → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => knv z x1 r1 x3 x2)
  have w1 := Y (knj z w0 x1 x2)
  have w2 := Y (fun r4 => k8g r4 x2)
  have w3 := Y (k7O x3)
  have w4 := Y (knF z (Y (ken w0)) w2 w3 x2 w1)
  have w5 := kns x0 x3
  have w6 := kmb z x3 w0 w2 w5 (Y (kmi z w3 x2 (Y (kfW w4))))
  have w7 := Y (knE z w4 x2 x1 w5)
  have w8 := kb z (Y (k9v x2)) w6 w1 w7 (kc z w1 (Y (k8L w6)) w4 (knG w6 x1) (Y (k1w z (Y (kgK z)) w1 w6 x2 (kml w6 x2))) (k8I x2))
  kcA (fun rl => kcg w1 rl w8) w8 w7

lemma knI (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬e+i<=a+c+g → ¬g+i<=a+c+e → False := fun x0 x1 x2 =>
  have w0 := Y (knC z x0 x2)
  have w1 := Y (knj z w0 x0 x2)
  have w2 := Y (k1w z (Y (kgK z)) w1 x1 x2 (kml x1 x2))
  have w3 := Y (knF z (Y (ken w0)) (Y (fun ra => k8g ra x2)) (Y (k8X x0)) x2 w1)
  have w4 := kc z w1 (Y (k8L x1)) w3 (knG x1 x0) w2 (k8I x2)
  have w5 := Y (knH z (fun rj => k8d rj x1) x0 x2)
  have w6 := Y (k8 z (Y (kcV w3 w2)) (Y (kjK z)) (Y (kfh w1)) x0 w5 (Y (kcU w2 (Y (kms w0 (Y (fun rl => k2m z w0 (k7G x1) rl w5)))))) (fun rr => k2C (Y (fun ro => k3m ro w4)) rr (kn4 x2 (Y (k7W w5)))))
  kb z (Y (k9v x2)) x1 w1 (Y (kbN w6 w3)) w4 (Y (kbL w6 (Y (kff w1))))

lemma knJ (z : Gap a b c d e f g h i j) : ¬c+e+i<=a+g → e<=c+g → c+i<=a+e+g → ¬g+i<=a+c+e → ¬e<=c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (knp z x2)
  have w1 := Y (knH z x0 x2 x3)
  have w2 := Y (knC z x2 x3)
  have w3 := Y (ken w2)
  have w4 := Y (klH z x2)
  have w5 := fun rc => kbR rc (fun rb => kc z w0 (Y (k7S w1)) (Y (knF z w3 w4 (Y (k8X x2)) x3 w0)) x4 rb (k5Y x1 (knt x0 x3)) x1)
  have w6 := Y (kmg z w3 w4 (Y (fun re => k2m z w2 (k7y x0) re w1)) x0)
  have w7 := Y (kfh w0)
  k2L (Y (fun rk => kmk z w7 x2 w1 w5 rk w6)) (Y (fun rj => k8 z w6 (Y (kjK z)) w7 x2 w1 (Y (kmj z w6)) rj w5)) x0

lemma knK (z : Gap a b c d e f g h i j) : c+e+i<=a+g → i<=a+c+e+g → ¬g+i<=a+c+e → ¬f+j<=b+d+h → False := fun x0 x1 x2 x3 =>
  kZ z x3 x0 (k7H x2) (Y (k29 z (knb z x3) x3 x1 x2))

lemma knL (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → c+e+i<=a+g → False := fun x0 x1 =>
  have w0 := Y (fun r5 => k8a r5 x1)
  have w1 := Y (knC z w0 x0)
  have w2 := kmz z (Y (knK z x1 (Y (k8e x1)) x0)) x0 x1
  have w3 := Y (kn1 z (k7H x0) w0 (k8I x0) (fun re => k7S re w2) w1 x1)
  k2d z (ke8 (k1 z (Y (kgb (Y (kjK z)))) x1 x0)) (Y (k24 z (Y (kni z w1 x1 x0)) (Y (kjM w0 w2)) x1 w3)) (Y (k82 w3)) x1 (k3U w3 (k8r w2))

lemma knM (z : Gap a b c d e f g h i j) : ¬c+i<=a+e → c+i<=a+e+g → d<=b → ¬h<=f+j → False := fun x0 x1 x2 x3 =>
  k1i z x1 (Y (kjK z)) (Y (kb3 x2 x3)) (Y (k9z x3)) x0

lemma knN (z : Gap a b c d e f g h i j) : e+i<=a+c+g → f+j<=b+d+h → e<=c+g → c+i<=a+e+g → h<=f+j → c+e+g<=a+i → ¬c+e+i<=a+g → c+e<=a → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := Y (knp z x3)
  have w1 := Y (kfh w0)
  have w2 := fun r5 => k2L x7 r5 x6
  have w3 := fun rd => kf z w1 (Y (kkX z)) x1 (Y (kfg w0)) (Y (fun ra => k44 (Y (k82 x7)) ra x6)) x3 x0 (Y (fun rb => kjM x3 rb w2)) (Y (kmP x0 x3)) x2 rd x4
  kbR (Y (k8 z x1 (Y (kjK z)) w1 x3 x5 (Y (kmj z x1)) w2)) w3

lemma knO (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬g+i<=a+c+e → False := fun x0 x1 =>
  have w0 := knL z x1
  have w1 := Y (knH z w0 x0 x1)
  have w2 := Y (knC z x0 x1)
  have w3 := Y (kmg z (Y (ken w2)) (Y (fun r5 => k8g r5 x1)) (Y (fun r7 => k2m z w2 (k7H x1) r7 w1)) w0)
  have w4 := Y (knj z w2 x0 x1)
  have w5 := Y (kfh w4)
  have w6 := Y (fun rb => knI z x0 rb x1)
  have w7 := knt w0 x1
  have w8 := Y (k64 w7 w6)
  have w9 := Y (knM z (fun rf => k5k (Y (knJ z w0 w8 x0 x1)) rf w7) x0 (Y (kmf w5 w2)))
  have w10 := knN z w6 w3 w8 x0 w9 w1 w0
  kbR (Y (fun rj => kmk z w5 x0 w1 rj w10 w3)) (fun rq => kf z w5 (Y (kkX z)) w3 (Y (kfg w4)) (Y (fun rn => k43 (Y (k7Q w1)) rn w10)) x0 w6 (Y (k7S w1)) (Y (kmP w6 x0)) w8 rq w9)

lemma knP (z : Gap a b c d e f g h i j) : e+i<=a+c+g → f<=d+h → c+i<=a+e+g → c+e+g<=a+i → f+j<=b+d+h → d<=b → ¬c+e+i<=a+g → g<=e+i → j<=b → e<=c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (knp z x2)
  have w1 := Y (kfh w0)
  have w2 := Y (k7S x3)
  have w3 := Y (kmP x0 x2)
  have w4 := kf z w1 (Y (kkX z)) x4 (Y (kf4 x5)) x7 x2 x0 w2 w3 x9 x1
  have w5 := Y (kb3 x5 w4)
  have w6 := Y (knO z x2)
  have w7 := fun re => kmF z w5 x2 (Y (kfl w0)) (kaG w4) (Y (fun rb => k1K z w2 x6 x2 w5 x7 rb w3 x5)) w6 x3 x4 re (Y (kmE x6 w6))
  k1g z (Y (kjK z)) (Y (k7W x3)) w1 (Y (fun rg => kc z w0 w2 x8 w7 x1 rg x9)) w7

lemma knQ (z : Gap a b c d e f g h i j) : e+i<=a+c+g → f<=d → f<=d+h → c+i<=a+e+g → c+e+g<=a+i → f+j<=b+d+h → j<=b → ¬c+e+i<=a+g → g<=e+i → d<=b → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := fun r2 => k5u r2 (knP z x0 x2 x3 x4 x5 x9 x7 x8 x6)
  have w1 := Y (knp z x3)
  k1g z (Y (kjK z)) (Y (k7W x4)) (Y (kfh w1)) (Y (knx z w1 x6 (Y (k7S x4)) x2 x1 w0 (Y (kmP x0 x3)))) w0

lemma knR (z : Gap a b c d e f g h i j) : j<=b → c+i<=a+e+g → f+h+j<=b+d → h+j<=b → f<=d+h → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (knp z x1)
  have w1 := fun r3 => k9l r3 x5
  klB z (Y (kfh w0)) w0 w1 (Y (fun r8 => kc z w0 (Y (k8L x5)) x0 (knG x5 x1) x4 r8 (Y (fun r6 => kb z (Y (k8k (Y (klF z x1 w1)))) x5 w0 x2 r6 x3))))

lemma knS (z : Gap a b c d e f g h i j) : c+e+g<=a+i → c+i<=a+e+g → f+j<=b+d+h → ¬c+e+i<=a+g → ¬c+e<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kjK z)
  have w1 := Y (knp z x1)
  have w2 := Y (kfh w1)
  have w3 := k2K x4 x0
  have w4 := Y (k8 z x2 w0 w2 x1 x0 (Y (kmj z x2)) w3)
  have w5 := Y (kbM w2 w4)
  have w6 := Y (kbN w4 w5)
  have w7 := Y (kbR w4)
  have w8 := Y (k2D w3)
  have w9 := fun ri => klu z (k7x x4) (Y (knO z x1)) ri (knQ z (Y (knR z w5 x1 w6 (Y (kbL w4 (Y (kff w1)))) w7)) (Y (kbQ w4)) w7 x1 x0 x2 w5 x3 w8)
  k1g z w0 (Y (k7W x0)) w2 (Y (knA z w9 x1 x4 x0 w6)) (knz z w6 w9 w8 x1 w7 (Y (k7S x0)) x4 w3)

lemma knT (z : Gap a b c d e f g h i j) : c+i<=a+e+g → f+j<=b+d+h → c+e+g<=a+i → ¬c+e+i<=a+g → False := fun x0 x1 x2 x3 =>
  have w0 := Y (knp z x0)
  have w1 := Y (kfh w0)
  have w2 := Y (knS z x2 x0 x1 x3)
  have w3 := fun r6 => k2L w2 r6 x3
  have w4 := Y (k8 z x1 (Y (kjK z)) w1 x0 x2 (Y (kmj z x1)) w3)
  have w5 := Y (kbM w1 w4)
  have w6 := Y (kbR w4)
  have w7 := Y (k2t z (Y (kfl w0)) x2 w3 w2)
  have w8 := Y (knR z w5 x0 w7 (Y (kbL w4 (Y (kff w0)))) w6)
  have w9 := Y (kbQ w4)
  have w10 := Y (k2D w3)
  have w11 := knQ z w8 w9 w6 x0 x2 x1 w5 x3 w10
  have w12 := Y (kkX z)
  have w13 := fun rn => kf z w1 w12 x1 (Y (kfg w0)) w10 x0 w8 (Y (k7S x2)) (Y (kmP w8 x0)) rn w6 (Y (kb5 w11 w12))
  have w14 := k7y x3
  k64 (fun ru => k62 (km4 z w3 (Y (kgf x1)) w9 (fun rr => klu z w14 (Y (knO z x0)) rr w11) w7 w2 (k7 z x2 w14)) ru w13) w8 w13

lemma knU (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬c+e+i<=a+g → ¬c+e+g<=a+i → ¬d+f+h<=b+j → i<=a+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (knv z x0 x3 x2)
  have w1 := Y (klm z x0 x3)
  have w2 := Y (kk0 z w1 x0 x2 x3 (Y (kle z x3 (k7y x1) w0)) (kns x1 x2))
  have w3 := Y (klQ z w2 w1 x3 w0)
  k44 (Y (kmQ z x1 x0 x3 w2 x4 w3)) (fun r9 => k1K z w3 x1 x0 w2 r9 x3 x4 (Y (klL z w2))) x1

lemma knV (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → c+i<=a+e+g → ¬c+e+i<=a+g → e+i<=a+c+g → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => knH z x2 x1 r1 x0)
  have w1 := Y (klH z x1)
  have w2 := Y (fun r4 => knU z x1 x2 x0 r4 (Y (kmP x3 x1)))
  knl z w0 w1 w2 (kmo z x0 w0 (Y (klu z (k7w x0) w0 w2)) w2 w1 x3 (kns x2 x0)) x0 x3

lemma knW (z : Gap a b c d e f g h i j) : d+f+h<=b+j → d<=b → c+i<=a+e+g → ¬e+i<=a+c+g → ¬c+e+i<=a+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (klH z x2)
  have w1 := Y (kno z x2 x0)
  have w2 := Y (kfh w1)
  have w3 := Y (knI z x2 x3)
  have w4 := klB z w2 w1 (fun r6 => k9l r6 x3)
  have w5 := Y (ka z w2 x0 x1 (kmc w4 w0) w3 w0 (Y (kmE x4 w3)))
  have w6 := Y (kl6 z w1)
  have w7 := knG x3 x2
  have w8 := Y (kjK z)
  have w9 := fun rj => k2 z w4 (Y (k1i z x2 w8 (Y (fun rg => kmd z x4 w4 (k7G x3) w0 x0 rg w3)) w5)) w8 w2 rj w7 (k5A w7 w4)
  have w10 := Y (fun rl => k5 z w2 (Y (kes x0)) w8 w3 (kmL x3 w0) rl w9)
  have w11 := Y (fun rn => ku z w1 (Y (klA z w1 w2)) w10 rn w6)
  have w12 := Y (fun ro => kcA w9 ro w11)
  k1r z x0 w0 (Y (kcH (fun rq => k9B w5 rq (fun rp => knR z (Y (k9O w5 w6)) x2 w11 w12 rp x3)))) (k70 w10 (fun ru => k60 (Y (fun rt => kb z (Y (k8k w0)) x3 w1 w11 rt w12)) ru x3))

lemma knX (z : Gap a b c d e f g h i j) : f+h<=b+d → ¬c+e+i<=a+g → c+i<=a+e+g → ¬c+e+g<=a+i → ¬d+f+h<=b+j → False := fun x0 x1 x2 x3 x4 =>
  have w0 := knV z x3 x2 x1
  have w1 := Y (knp z x2)
  have w2 := Y (kfh w1)
  have w3 := knU z x2 x1 x3 x4
  have w4 := Y (klm z x2 x4)
  have w5 := Y (kk0 z w4 x2 x3 x4 (Y (kle z x4 (k7y x1) (Y (knv z x2 x4 x3)))) (kns x1 x3))
  have w6 := Y (kjK z)
  have w7 := Y (k1i z x2 w6 w5 (Y (kk4 x4 w5)))
  have w8 := Y (fun rr => k1q z (Y (k31 (fun ro => k36 ro w3) (Y (kjY w4 x2)))) w4 x1 (Y (kl6 z w1)) rr (Y (k3K (k8A w3) w7)) x0)
  kcA (fun ri => k2 z (klB z w2 w1 (fun r2 => k9l r2 w0)) w7 w6 w2 ri (fun r7 => k5m x2 r7 w3) (k9c w3)) (kb z (Y (k8k w4)) w0 w1 w8 (k5Z w7 w3)) w8

lemma knY (z : Gap a b c d e f g h i j) : f+j<=b+d+h → c+i<=a+e+g → ¬c+e+i<=a+g → False := fun x0 x1 x2 =>
  have w0 := fun r1 => knT z x1 x0 r1 x2
  have w1 := knV z w0 x1 x2
  have w2 := Y (knX z (Y (fun r7 => k1P z (Y (fun r5 => knH z x2 x1 r5 w0)) (Y (kgd x0)) (kmL w1 (Y (klH z x1))) r7 w1)) x2 x1 w0)
  knW z w2 (Y (kmf (Y (kfh (Y (knp z x1)))) w2)) x1 w1 x2

lemma knZ (z : Gap a b c d e f g h i j) : g<=a → d<=b+j → h+j<=b+d+f → d+f<=b+h+j → ¬e+g+i<=a+c → i<=c → False := fun x0 x1 x2 x3 x4 x5 =>
  khX z x4 (Y (kkX z)) x1 (k6G x5 x4) x3 x2 x5 x0

lemma ko0 : ¬c+g+i<=a+e → c+e+i<=a+g → g<=e → False := fun x0 x1 x2 =>
  k3t (Y (k3q x2 x1)) x0 x2

lemma ko1 (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬e+g+i<=a+c → d+f+h<=b+j → d+f+j<=b+h → c+e<=a → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (keG x3)
  have w1 := Y (klL z x3)
  have w2 := Y (knO z x0)
  have w3 := Y (fun r5 => keJ r5 x3)
  have w4 := Y (knY z w3 x0)
  have w5 := Y (k4 z (Y (k9w w2)) w4 x3 (Y (kev x2)))
  have w6 := Y (kmY z x0 x3)
  have w7 := klB z w0 w6 x1
  have w8 := Y (k81 x4)
  have w9 := Y (kjK z)
  have w10 := Y (kfl w6)
  have w11 := Y (k77 w5 x4)
  have w12 := knZ z w11 (Y (kep x2)) w10 (Y (keD x3)) x1
  have w13 := Y (k5 z w0 (Y (kes x2)) w9 w2 w12 (k3E (ko0 w7 w4) w12))
  have w14 := Y (kmD z (Y (kkF (Y (fun rh => klY z w10 rh x4)) w0)) x1 w10 (Y (fun rk => kjs w7 rk w11)) x3 w0 w13 w7 (Y (k1i z x0 w9 x3 (Y (ka z w0 x2 w1 (kmc w7 w8) w2 w8 w5)))))
  have w15 := kf z w0 (Y (kkX z)) w3 (Y (kf4 w1)) (Y (fun ry => k41 w5 ry w12)) x0 (Y (k8d w4)) (Y (k5g (k5b w11 x1) w11)) (Y (k8c w4)) (Y (k62 w7 (Y (k78 w5 w4)))) (Y (kct w13))
  kaG w15 w14

lemma ko2 (z : Gap a b c d e f g h i j) : d+f+h<=b+j → f+j<=b+d+h → c+i<=a+e+g → d<=b → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (knY z x1 x2)
  have w1 := Y (klH z x2)
  have w2 := Y (kno z x2 x0)
  have w3 := Y (kfl w2)
  have w4 := Y (fun r7 => kmo z x4 (Y (knO z x2)) x3 x0 w1 (Y (k8d w0)) r7 w3)
  have w5 := kk1 z w1 w3 (Y (ken x0)) x4
  have w6 := fun ra => ko1 z x2 w5 x0 ra w4
  have w7 := Y (k82 w4)
  k3W w7 (Y (k2d z (ke8 w6) (Y (khe z w4 w3 x4)) w7 w0)) (fun rh => kkd z x1 rh w6 (klB z (Y (kfh w2)) w2 w5) w0)

lemma ko3 (z : Gap a b c d e f g h i j) : d<=b → f+j<=b+d+h → c+i<=a+e+g → d+f+h<=b+j → False := fun x0 x1 x2 x3 =>
  have w0 := Y (ko2 z x3 x1 x2 x0)
  have w1 := Y (knT z x2 x1 w0)
  have w2 := k15 z w0 (Y (kgf x1)) x3
  have w3 := Y (kno z x2 x3)
  have w4 := ko1 z x2 w2 x3 (Y (fun r9 => kkd z x1 (Y (k7S w0)) r9 (klB z (Y (kfh w3)) w3 w2) w1))
  k2Z w4 (k2K w4 w0) w1

lemma ko4 (z : Gap a b c d e f g h i j) : c+i<=a+e+g → d+f+j<=b+h → ¬c+g+i<=a+e → False := fun x0 x1 x2 =>
  have w0 := Y (knO z x0)
  have w1 := Y (klL z x1)
  have w2 := Y (fun r3 => keJ r3 x1)
  have w3 := ko3 z w1 w2 x0
  have w4 := Y (knY z w2 x0)
  have w5 := ko0 x2 w4
  have w6 := Y (klH z x0)
  have w7 := kz z x1 w6 w3 w5 w0 w1
  have w8 := Y (keG x1)
  have w9 := Y (fun rb => kmV z x1 x0 rb x2)
  have w10 := Y (kjK z)
  have w11 := Y (k5 z w8 (Y (fun rd => kfT rd (Y (kl6 z w9)))) w10 w0 w7 (k3E w5 w7))
  have w12 := Y (k4 z (Y (k9w w0)) w4 x1 (Y (kgb w10)))
  have w13 := Y (klQ z x1 w6 w3 w0)
  have w14 := kf z w8 (Y (kkX z)) w2 (Y (kf4 w1)) (Y (fun ro => k41 w12 ro w7)) x0 (Y (k8d w4)) w13 (Y (k8c w4)) (Y (k62 x2 (Y (k78 w12 w4)))) (Y (kct w11))
  have w15 := Y (k1i z x0 w10 x1 (Y (kk4 w3 x1)))
  have w16 := Y (kk5 z w8 w15 w11 x2)
  have w17 := fun rA => kd z (Y (kfl w9)) w16 x0 (kaG w14) x1 rA (Y (k5p w16 (Y (k5j w13 w16))))
  km1 z w8 w11 w3 (Y (kcn (Y (kcg w9 w11)) w11)) (ke6 w3) (Y (fun rF => k2Z rF w17 w4)) w15 (Y (kce w11 w1)) w17

lemma ko5 (z : Gap a b c d e f g h i j) : ¬d+f+h<=b+j → c+i<=a+e+g → f+j<=b+d+h → ¬c+g+i<=a+e → False := fun x0 x1 x2 x3 =>
  have w0 := fun r2 => ko4 z x1 r2 x3
  have w1 := Y (kle z x0 (k7B x3) (Y (fun r3 => knC z x1 r3 x0)))
  have w2 := Y (knY z x2 x1)
  have w3 := fun r8 => kkd z x2 r8 w0 x3 w2
  have w4 := Y (fun rc => kk0 z (Y (klm z x1 x0)) x1 (fun rb => k7S rb w3) x0 w1 rc w0)
  k2d z (ke6 x0) (Y (k24 z (Y (fun r6 => klJ z w0 x1 x0 r6 w1)) (Y (kjM x1 w3)) w2 w4)) (Y (k82 w4)) w2 (k3U w4 (k8r w3))

lemma ko6 (z : Gap a b c d e f g h i j) : f+h+j<=b+d → e<=c+g+i → g<=c → c+e<=a+g+i → h+j<=b+d+f → e+g+i<=a+c → c+g<=a → ¬c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  k4a (Y (fun r1 => k4j x7 r1 x6)) x2 (kk z x1 x0 (fun r2 => kk1 z x3 x4 r2 x7 x5))

lemma ko7 (z : Gap a b c d e f g h i j) : ¬f+h<=d → f+j<=b+d+h → ¬d+f+h<=b+j → c+i<=a+e+g → g<=e → c+e<=a → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := Y (kjK z)
  have w1 := Y (knp z x3)
  have w2 := Y (kfh w1)
  have w3 := Y (kfl w1)
  have w4 := Y (fun r6 => klY z w3 r6 x5)
  have w5 := Y (ko5 z x2 x3 x1)
  have w6 := Y (k1g z w0 (Y (k1e z (Y (kgK z)) w1 w5)) w2 w5)
  have w7 := Y (k3k x4 w6)
  have w8 := Y (fun re => klB z w2 w1 re w5)
  have w9 := Y (fun rh => k8 z x1 w0 w2 x3 (Y (ko6 z w4 (Y (klA z w1 w2)) w7 (Y (k81 x5)) w3 w8 (Y (k3p x4 x5)))) (Y (kmj z x1)) rh x0)
  have w10 := Y (kkw z x5 w3 x1 (Y (k3v x4 (Y (k83 x5)))) w6 w9)
  have w11 := ki z x2 (Y (k2X w9)) (Y (k4H (Y (k1h z w8 (Y (kkX z)) (Y (kfk w1)) w3 w10 (Y (k2G w9 w7)))))) w4
  kd7 w11 w4 (fun rs => kd6 w11 rs w10)

lemma ko8 (z : Gap a b c d e f g h i j) : d<=b → f+j<=b+d+h → c+i<=a+e+g → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 =>
  have w0 := Y (knp z x2)
  have w1 := Y (kfh w0)
  have w2 := ko3 z x0 x1 x2
  have w3 := Y (ko5 z w2 x2 x1)
  have w4 := Y (k8D w3)
  have w5 := Y (knY z x1 x2)
  have w6 := Y (k2e z x1 w4 w5 x3)
  have w7 := fun rj => kf z w1 (Y (kkX z)) x1 (Y (kf4 x0)) (Y (k3C w6)) x2 (Y (k8d w5)) w4 (Y (k8c w5)) (Y (k5u (Y (k1g z (Y (kjK z)) (Y (k1e z (Y (kgK z)) w0 w3)) w1 w3)))) rj (Y (fun r1 => kb3 x0 r1 x3))
  have w8 := ko7 z (fun rk => kbR rk w7) x1 w2 x2 w6
  kkf z x3 x2 (Y (klm z x2 w2)) (Y (fun rn => kbD w2 rn x0)) w2 w8 (Y (fun ro => k2Z w8 ro w5))

lemma ko9 : c+e+i<=a+g → ¬c+e<=a → c+e+g<=a+i → False := fun x0 x1 x2 =>
  k2Z x1 (k2K x1 x2) x0

lemma koa (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+i<=a+e+g → ¬d+f+h<=b+j → f+j<=b+d+h → f+h<=d → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (ko4 z x1 x0)
  have w1 := Y (kmY z x1 x0)
  have w2 := Y (keG x0)
  have w3 := Y (kjK z)
  have w4 := Y (k1g z w3 (Y (k1e z (Y (kgK z)) w1 w0)) w2 w0)
  have w5 := Y (kbQ x4)
  have w6 := Y (kk4 x2 x0)
  have w7 := Y (kcg w1 w5)
  have w8 := Y (kcn w7 w5)
  have w9 := ke6 x2
  have w10 := Y (klm z x1 x2)
  have w11 := Y (kbS x4)
  have w12 := Y (kdc w11 (Y (kda w11 w2)))
  have w13 := Y (knY z x3 x1)
  have w14 := Y (km1 z w2 w5 x2 w8 w9 (Y (fun ro => ko9 w13 ro (Y (fun rm => kk1 z w10 w12 (Y (keD x0)) rm (Y (fun rg => klB z w2 w1 rg w0)))))) (Y (k1i z x1 w3 x0 w6)) (Y (fun re => kdg (Y (kbT x4)) re x0)))
  have w15 := Y (klQ z x0 w10 x2 (Y (fun rq => knC z x1 rq x2)))
  have w16 := Y (kbR x4)
  have w17 := Y (kkX z)
  have w18 := kf z w2 w17 x3 (Y (k9L w17 w6)) (Y (k2d z w9 w8 (Y (kkT z (Y (klL z x0)) x2 x1 w15 x0 w10 w5)) w13)) x1 (Y (knR z (Y (kdE x0 (Y (kbU x4)))) x1 w8 w7 w16)) w15 (Y (k8c w13)) (Y (k5u w4)) w16
  kaG w18 (Y (fun rs => kka z x0 x1 w12 w15 rs w14 w4))

lemma kob (z : Gap a b c d e f g h i j) : f+j<=b+d+h → c+i<=a+e+g → d<=b → False := fun x0 x1 x2 =>
  have w0 := ko3 z x2 x0 x1
  have w1 := Y (fun r2 => knC z x1 r2 w0)
  have w2 := Y (ko8 z x2 x0 x1)
  have w3 := Y (klm z x1 w0)
  have w4 := Y (ko5 z w0 x1 x0)
  have w5 := Y (keG w2)
  have w6 := Y (kmY z x1 w2)
  have w7 := Y (fun r8 => klB z w5 w6 r8 w4)
  have w8 := Y (keD w2)
  have w9 := Y (kfl w6)
  have w10 := Y (fun rc => k12 z w7 w9 rc w8 (Y (khg w3 w7)))
  have w11 := koa z w2 x1 w0 x0
  have w12 := Y (fun re => kmp z w9 w5 w11 x1 w10 re w8)
  have w13 := fun rf => ko7 z w11 x0 w0 x1 rf w12
  have w14 := kz z w2 w3 w0 w13 w1 x2
  have w15 := Y (kjK z)
  have w16 := Y (k1e z (Y (kgK z)) w6 w4)
  have w17 := Y (k1g z w15 w16 w5 w4)
  have w18 := Y (fun rq => k8 z x0 w15 w5 x1 w10 (Y (kmj z x0)) rq w11)
  have w19 := Y (knY z x0 x1)
  have w20 := Y (klQ z w2 w3 w0 w1)
  have w21 := fun rE => kf z w5 (Y (kkX z)) x0 (Y (kf4 x2)) (Y (k2d z (ke6 w0) (Y (k24 z w9 w18 w19 w12)) (Y (kmU w20 w19)) w19)) x1 (Y (k8d w19)) w20 (Y (k8c w19)) (Y (k5u w17)) rE (Y (fun rs => kaG rs (Y (fun rr => kd z w9 w17 x1 rr w2 w18 w16))))
  kct (Y (k5 z w5 (Y (fun rj => kfT rj (Y (kl6 z w6)))) w15 w1 w14 (k3E w13 w14))) w21

lemma koc (z : Gap a b c d e f g h i j) : c+i<=a+e+g → f+j<=b+d+h → False := fun x0 x1 =>
  have w0 := Y (knY z x1 x0)
  have w1 := kob z x1 x0
  have w2 := keT w1
  have w3 := Y (knp z x0)
  have w4 := fun r8 => kba (Y (kbl w2 w3)) r8 w2
  have w5 := Y (ko5 z w4 x0 x1)
  have w6 := Y (kfh w3)
  have w7 := Y (kjK z)
  have w8 := Y (k1g z w7 (Y (k1e z (Y (kgK z)) w3 w5)) w6 w5)
  have w9 := Y (k5t w8)
  have w10 := Y (kkX z)
  have w11 := Y (kb5 w1 w10)
  have w12 := Y (kfg w3)
  have w13 := kaZ w1 w11
  have w14 := Y (k8D w5)
  have w15 := Y (k2e z x1 w14 w0 w13)
  have w16 := kcX (fun rs => kf z w6 w10 x1 w12 (Y (k3C w15)) x0 (Y (k8d w0)) w14 (Y (k8c w0)) (Y (k5u w8)) rs w11) (fun rw => k9H w1 rw (Y (fun rv => kgv z w9 w6 w13 w12 (key w1) (Y (fun ru => klB z w6 w3 ru w5)) rv w1)))
  have w17 := ko7 z (kbK (Y (kf7 (Y (ks z w5 w6 w9)))) w16) x1 w4 x0 w15
  have w18 := k2K w17 (Y (fun rF => kU z x0 (Y (klH z x0)) (Y (kae (Y (kag w1 w3)))) w13 w7 w4 (Y (k89 w0)) w17 rF (Y (kdk (keX w1) (Y (kl6 z w3))))))
  k2Z w17 w18 w0

lemma kod (z : Gap a b c d e f g h i j) : c+i<=a+e+g → ¬d+f+h<=b+j → False := fun x0 x1 =>
  have w0 := Y (knp z x0)
  have w1 := koc z x0
  have w2 := fun r4 => kg2 r4 w1
  have w3 := Y (kfh w0)
  have w4 := Y (kfl w0)
  have w5 := klY z w4 w2
  have w6 := k75 (fun r7 => ku z w0 (Y (klA z w0 w3)) r7 w2 (Y (kl6 z w0))) w5
  have w7 := knb z w1
  have w8 := keJ w1
  have w9 := Y (klm z x0 x1)
  have w10 := Y (fun rl => k26 z x1 w1 rl w7 (Y (k2u z w1 (Y (k8k w9)) (fun ri => k2w z ri (k2Z w5 (kkf z w8 x0 w9 (Y (knq x1 w3)) x1 w5)) w9 w1 (Y (kij w4 w1))))))
  k5i (Y (fun rm => k5E rm w10 w6)) (Y (kq z w8 (k9Z w7 x1) w10 w7 (Y (kfg w0)))) w6

lemma koe (z : Gap a b c d e f g h i j) : c+i<=a+e+g → False := fun x0 =>
  have w0 := koc z x0
  have w1 := Y (knp z x0)
  have w2 := Y (kfl w1)
  have w3 := klY z w2 (fun r2 => kg2 r2 w0)
  have w4 := Y (kod z x0)
  have w5 := Y (klH z x0)
  have w6 := Y (fun r9 => kmg z (Y (ken w4)) w5 w2 r9 w0)
  kmo z (ko9 w6 w3) (Y (knO z x0)) (Y (kmf (Y (kfh w1)) w4)) w4 w5 (Y (k8d w6)) w3 w2

lemma kof (z : Gap a b c d e f g h i j) : d<=b → ¬c+e+g<=a+i → d+f+h<=b+j → ¬f+j<=b+d+h → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := koe z
  have w1 := k8G w0
  have w2 := k8a w0
  have w3 := keJ x3
  have w4 := kmd z w2 w1 (k7w x1) x4 x2 w3
  k1D z x1 w4 (kef (k1l z (Y (k7O x1)) w4 (knb z x3) x2)) (Y (fun re => kaL x0 re (k2w z (Y (ken x2)) w2 x4 x3))) (k4b (Y (k6r w0)) (k1t z w1 x4 w2 (k3a x4 (kkD x1 w0)) x0 x2 w3))

lemma kog (z : Gap a b c d e f g h i j) : g+i<=a+c+e → ¬j<=d+f+h → False := fun x0 x1 =>
  have w0 := k7D (koe z)
  k10 z w0 (Y (kmZ z (kbC x1) (Y (kdZ x1)) w0 x0)) x1

lemma koh (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → ¬c<=a → d<=b → ¬f+j<=b+d+h → d+f+h<=b+j → d<=b+f → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (kkX z)
  have w1 := Y (k8g x0)
  have w2 := Y (k1d z x6 x4 w1 x2)
  have w3 := Y (fun r6 => k18 z w0 x5 x6 r6 x0 (knb z x3))
  have w4 := k19 z x4 x0 (Y (kog z w1)) x1
  have w5 := Y (fun rf => kbz w2 rf (Y (fun re => kH z w0 w4 x0 (kcf (Y (kli z x2 x6 w2 x0)) (kfP x3)) re (kl0 w4 x0) (Y (fun r7 => kez r7 w3)))))
  have w6 := Y (fun rg => kaU rg x3 w5)
  kh6 z (Y (ken x4)) w0 (Y (kaF w6 w5)) x0 x1 x2 x6 (fun rm => kbs w2 rm (kas w6 (fun rk => klG z (fun ri => kg2 ri x3) rk (Y (k71 x0))))) (Y (fun rn => kew rn w3))

lemma koi (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → d+f+h<=b+j → ¬c+e+g<=a+i → d+j<=b+f+h → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kmf x3 x1)
  have w1 := kof z w0 x2 x1 x0
  have w2 := koe z
  have w3 := Y (kf4 w0)
  have w4 := Y (koh z w1 (kkD x2 w2) w0 x0 x1 w3)
  have w5 := Y (kdY (Y (k10 z (k7w x2) w4)) (Y (fun re => kC z w4 w2 re (Y (fun rd => kew rd (Y (fun rc => kq z (keJ x0) rc w4 (knb z x0) w3 (k8G w2))))))))
  kcZ (fun rg => kcV w5 rg x0) (fun rj => klG z (fun rh => kg2 rh x0) rj (Y (k71 w1))) w5

lemma koj : ¬f+j<=b+d+h → ¬d+j<=b+f+h → j<=b+h → False := fun x0 x1 x2 =>
  kcz (fun r1 => kcq x2 r1 x0) x1 x2

lemma kok (z : Gap a b c d e f g h i j) : ¬f+j<=b+d+h → d+f+h<=b+j → ¬c+e+g<=a+i → d<=b → False := fun x0 x1 x2 x3 =>
  have w0 := koe z
  have w1 := Y (kf4 x3)
  have w2 := Y (koh z (kof z x3 x2 x1 x0) (kkD x2 w0) x3 x0 x1 w1)
  k10 z (k7w x2) w2 (ke0 (Y (fun ra => kq z (keJ x0) ra w2 (knb z x0) w1 (k8G w0))) (koj x0 (koi z x0 x1 x2)))

lemma kol (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → d+f+h<=b+j → ¬f+j<=b+d+h → False := fun x0 x1 x2 =>
  have w0 := koe z
  have w1 := k8a w0
  have w2 := Y (ken x1)
  have w3 := Y (k7O x0)
  have w4 := kok z x2 x1 x0
  have w5 := k7w x0
  have w6 := fun r7 => klu z w5 r7 x1 w4
  have w7 := knb z x2
  have w8 := koi z x2 x1 x0
  have w9 := Y (kW z w3 w6 w7 w8)
  have w10 := Y (kkX z)
  have w11 := fun rd => kln z w5 x1 rd w4
  have w12 := Y (fun re => k18 z w10 w9 w11 (k1l z w3 w6 w7 x1) re w7)
  have w13 := Y (k8U w0)
  have w14 := kn4 w6 w13
  have w15 := k2w z w2 w1 w12 x2
  have w16 := keJ x2
  have w17 := k1y z w0 w11 w15 w4 w2 w16
  have w18 := Y (fun ro => kjN w13 ro w17)
  have w19 := Y (fun rq => k2x z (fun rf => kmg z w2 w12 rf w1 x2) w18 w11 w13 (Y (keN (fun rj => k1D z x0 w6 (keg w4) rj w14))) rq (k5c w17))
  have w20 := Y (fun rA => k3m rA (fun rz => k1A z w1 w18 (k8G w0) (Y (k40 w17 (Y (k6r w0)))) (Y (kal w15)) w16 (fun rx => kfh rx w8) w10 w9 (kf0 w8) rz (Y (k5l w17))))
  kcw (fun rE => kco w19 rE (k1q z (Y (k5y w17 (Y (k4g w14)))) w12 w1 w19 (fun rr => kg2 rr x2) w20)) (kaO w15 w4) w19

lemma kom (z : Gap a b c d e f g h i j) : ¬e+i<=a+c+g → ¬d+f+j<=b+h → ¬d<=b → ¬e+g+i<=a+c → f<=d+h → f+j<=b+d+h → ¬i<=a → ¬d+h+j<=b+f → d<=b+f → c+e<=a+g+i → ¬f+h+j<=b+d → ¬d+f<=b+h → d+f<=b+h+j → ¬h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 =>
  have w0 := koe z
  have w1 := Y (kkX z)
  have w2 := Y (k8L x0)
  have w3 := Y (fun r7 => k2x z x13 w2 x3 (Y (k8U w0)) (Y (keN x11)) r7 (k5h x0))
  have w4 := fun rc => k8d rc x0
  have w5 := Y (k3m (fun rf => k1q z (Y (k6C (kmL x0 x9))) x9 w4 w3 x10 rf (Y (kco w3 (Y (fun ra => kcD ra (kdU (kdR x13 w3) x11) x5))))))
  k5l (k1y z w0 x3 (fun rh => k1x z w1 x5 x6 x0 rh w5 x4) x2 x12 x1) (k1A z w4 w2 (k8G w0) (Y (k3Y x0)) x4 x1 x7 w1 x8 (keX x2) w5)

lemma kon (z : Gap a b c d e f g h i j) : ¬d<=b → ¬d+f+j<=b+h → ¬e+g+i<=a+c → ¬f+h<=b → ¬c+e<=a → d+f+h<=b+j → c+e<=a+g+i → ¬c+e+g<=a+i → e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := koe z
  have w1 := Y (kol z x7 x5)
  have w2 := Y (ken x5)
  have w3 := k1y z w0 x2 (fun r5 => kaD r5 w1 (ke3 (fun r3 => kmb z x7 x5 x6 x4 r3 x8) x3)) x0 w2 x1
  have w4 := k8a w0
  have w5 := kbt x0 x5
  have w6 := kbF w5 x0
  have w7 := fun rb => kK z x2 x0 w5 rb w6
  have w8 := kbG w5 x3
  have w9 := Y (k9t x8)
  have w10 := k1A z w4 (Y (fun rf => kjN (Y (k8U w0)) rf w3)) (k8G w0) (Y (k40 w3 (Y (k6r w0)))) (Y (fun rk => kd2 w8 rk w1)) x1 (fun rp => knF z w2 x6 w9 w7 rp w8) (Y (kkX z)) (Y (kW z w9 w7 (k9E x5 (key x0)) w6)) (keX x0) (Y (k64 (knt w4 w7) x8))
  k5l w3 w10

lemma koo (z : Gap a b c d e f g h i j) : ¬j<=h → d+f+h<=b+j → ¬c+e+g<=a+i → ¬g+i<=a+c+e → ¬c+e<=a → ¬d<=b → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := fun r1 => klL z r1 x5
  have w1 := fun r2 => k9o r2 x3
  have w2 := kbF (kbt x5 x1) x5
  have w3 := koe z
  have w4 := Y (k90 x3)
  have w5 := k1p z w2 w3 w4 (Y (ker x1))
  have w6 := Y (fun ra => k8g ra x3)
  have w7 := kon z x5 w0 w1 (kbV w5 x5) x4 x1 w6 x2
  have w8 := Y (kol z x2 x1)
  have w9 := Y (fun re => kd2 (kbX w5 w2) re w8)
  have w10 := Y (kkX z)
  have w11 := k1m z w4 w3 w2
  have w12 := knL z x3
  have w13 := knt w12 x3
  have w14 := fun rj => kfh rj w2
  have w15 := Y (k7O x2)
  have w16 := Y (kW z w15 x3 x0 w2)
  have w17 := fun rp => k1D z x2 x3 (keg x5) rp (kn4 x3 (Y (k8U w3)))
  have w18 := Y (ken x1)
  have w19 := Y (kom z w7 w0 x5 w1 w9 w8 w13 w14 w16 w6 w11 w17 w18)
  have w20 := Y (kms x1 w19)
  have w21 := Y (k3m (fun rx => k1q z (Y (k8x (kml w7 x3))) w6 w12 w20 w11 rx (Y (kco w20 (Y (fun rt => km8 z x4 w6 x1 w19 w15 rt w2))))))
  k5l (k1u z w18 w19 w3 w13 w1 (fun rz => k1x z w10 w8 w13 w7 rz w21 w9) (Y (kdF w17))) (k1A z w12 (Y (k8L w7)) (k8I x3) (Y (k3Y w7)) w9 w0 w14 w10 w16 (keX x5) w21)

lemma kop (z : Gap a b c d e f g h i j) : ¬g+i<=a+c+e → ¬c+e+g<=a+i → d+f+h<=b+j → ¬c+e<=a → ¬j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := koe z
  have w1 := Y (fun r4 => k8g r4 x0)
  have w2 := knL z x0
  have w3 := Y (koo z x4 x2 x1 x0 x3)
  have w4 := Y (k7O x1)
  have w5 := kmB z x0 x2 w4 x4
  have w6 := k1t z (k8I x0) w1 w2 (k3j x0) w3 x2 w5
  have w7 := Y (kaL w3 (fun re => k1D z x1 x0 (kef (k1l z w4 x0 x4 x2)) re (k4b (Y (k6r w0)) w6)))
  have w8 := Y (fun rg => kof z w3 x1 x2 rg w1)
  kaD w7 w8 (fun rk => k1n z w8 w7 w1 rk w2 (k3F w6) (k2y z w5 w1 w0 (kkD x1 w0)))

lemma koq (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → d+f+h<=b+j → ¬c+e<=a → ¬g+i<=a+c+e → False := fun x0 x1 x2 x3 =>
  have w0 := Y (fun r1 => k8g r1 x3)
  have w1 := Y (kop z x3 x0 x1 x2)
  have w2 := kmb z x0 x1 w0 x2 (Y (fun r4 => k9Y r4 w1))
  have w3 := kml w2 x3
  have w4 := Y (kkX z)
  have w5 := Y (fun ra => k1c z (Y (k7O x0)) w2 w4 ra (Y (k9F w1 (Y (fun r8 => k9E x1 r8 w1)))) w3)
  have w6 := koe z
  have w7 := Y (fun rp => kas w5 rp (Y (kbs (Y (fun ri => k9V ri w1)) (Y (fun rn => k1D z x0 x3 rn (Y (k9G w1 (Y (kem x1)))) (kn4 x3 (Y (k8U w6))))))))
  k3m (fun rg => k3r (kkD x0 w6) rg (Y (k1r z x1 w0 (Y (kan w5 (Y (k9W w1))))))) (fun ru => k1x z w4 (Y (kol z x0 x1)) (knt (knL z x3) x3) w2 w5 ru (Y (k1w z (Y (kgK z)) w7 w2 x3 w3)))

lemma kor (z : Gap a b c d e f g h i j) : ¬e+i<=a+c → ¬c<=a → c+e<=a+g+i → d+f+h<=b+j → g+i<=a+c+e → d+f+j<=b+h → h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (k1b z x4 (Y (ken x3)) (Y (fun r7 => kas x6 r7 (Y (fun r6 => kap x5 r6 x6)))) x6)
  k1r z x3 x2 (Y (k9D (Y (ka z (Y (keG x5)) x3 (Y (klu z (k7F x0) x4 x3)) (k3a x2 x1) x4 x2 (Y (k7f (k96 x0) w0)))) (Y (kaJ x6)))) (k3r x1 (Y (k3O x0 w0)))

lemma kos (z : Gap a b c d e f g h i j) : d+f+j<=b+h → ¬c+e+g<=a+i → d+f+h<=b+j → ¬c+e<=a → c+e<=a+g+i → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (klL z x0)
  have w1 := koe z
  have w2 := k8a w1
  have w3 := Y (koq z x1 x2 x3)
  have w4 := kkD x1 w1
  have w5 := Y (ka z (Y (keG x0)) x2 w0 (k3a x4 w4) w3 x4 (Y (kmE w2 w3)))
  have w6 := Y (fun rc => k1W z (Y (k7q x1)) (Y (k4Z w1)) rc x0)
  have w7 := Y (kms x2 w6)
  have w8 := Y (k9O w5 w7)
  have w9 := fun rf => kmo z x1 w3 w0 x2 x4 rf x3 w6
  have w10 := kmL w9 x4
  have w11 := kor z (k9r w9) w4 x4 x2 w3 x0
  have w12 := Y (fun rq => k1q z (Y (k6C w10)) x4 w2 w7 rq (Y (fun ro => k3P (Y (k1c z (Y (k7O x1)) w9 (Y (kkX z)) w11 x0)) ro w9)) (Y (fun ri => k1P z w3 (Y (keK x0)) w10 ri w9)))
  have w13 := Y (k11 z w5 w4 x1 x2)
  have w14 := Y (k8U w1)
  have w15 := Y (fun rt => ke z w8 w13 w14 x1 rt w12)
  have w16 := kc z w15 (Y (k8L w9)) w8 (fun rx => k9 z w14 (kk1 z x4 w6 (Y (keD x0)) x1) w11 x0 w6 rx w8 (fun ru => k4o w13 ru w10)) (Y (kal w11)) (k8G w1)
  have w17 := kb z (Y (k8k x4)) w9 w15 w12 w16
  kcA (fun rE => kcg w15 rE w17) w17 w12

lemma kot (z : Gap a b c d e f g h i j) : e<=c → d+f<=b+h+j → ¬c+e<=a+g+i → d+f+j<=b+h → e+i<=a+c+g → g+i<=a+c+e → d<=b+j → i<=c → d+h+j<=b+f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := fun r7 => k13 z x2 (Y (kfi x8)) r7 (Y (fun r6 => ku z x8 (Y (klA z x8 (Y (kfh x8)))) (Y (k71 x2)) r6 (Y (kl6 z x8))))
  have w1 := Y (kfl x8)
  have w2 := k1f z w0 (Y (kkX z)) x1 w1 x6 x7 (k6G x7 w0)
  have w3 := koe z
  have w4 := k6h (Y (kjh (Y (k8U w3)) x2)) w2
  kT z x4 w4 w3 (Y (kfm x8)) x3 (fun rh => k1u z x1 w1 w3 w4 w0 (fun rc => k1b z x5 x1 x8 rc w2) rh x0)

lemma kou (z : Gap a b c d e f g h i j) : d+f+j<=b+h → ¬d+h+j<=b+f → e<=c → h+j<=b+d+f → j<=d+f+h → ¬c<=a → ¬c+e<=a+g+i → d<=b → d+f<=b+h+j → ¬e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := Y (kdY x4 (Y (fun r3 => kh6 z x8 (Y (kkX z)) x3 x6 x5 x7 x9 r3 (Y (keC x0)))))
  have w1 := koe z
  k9 z (Y (k8U w1)) x9 (kk9 x1 x0) x0 x3 x2 w0 (fun r7 => k2b z x1 w0 x0 (Y (k8Y x9)) r7 w1)

lemma kov (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → d+f+h<=b+j → ¬c+e<=a → d+f+j<=b+h → False := fun x0 x1 x2 x3 =>
  have w0 := koe z
  have w1 := kkD x0 w0
  have w2 := kos z x3 x0 x1 x2
  have w3 := Y (koq z x0 x1 x2)
  have w4 := Y (kog z w3)
  have w5 := k19 z x1 w2 w4 w1
  have w6 := Y (kjN (Y (k8U w0)) w5)
  have w7 := Y (keD x3)
  have w8 := Y (fun ra => k8L ra w5)
  have w9 := kot z w6 w7 w2 x3 w8 w3 (Y (kep x1)) (Y (kiZ w3 w5))
  have w10 := Y (fun rg => k1W z (Y (k7q x0)) (Y (k4Z w0)) rg x3)
  have w11 := Y (kou z x3 w9 w6 w10 w4 w1 w2 (Y (klL z x3)) w7)
  have w12 := kD z w0 x1 (ke9 w9) (Y (fun rm => kef rm (Y (fun rl => kC z w11 w0 rl (Y (keC x3))))))
  kS z w11 (Y (kT z w8 w12 w0 (Y (kev x1)) x3)) w7 w10 (k9b w12)

lemma kow (z : Gap a b c d e f g h i j) : e+g+i<=a+c → d<=b+f → ¬d+f+j<=b+h → d+f+h<=b+j → ¬d+f<=b → False := fun x0 x1 x2 x3 x4 =>
  k8G (koe z) (Y (kq z x2 x4 x0 (k9E x3 x4) x1))

lemma kox (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → j<=d+f+h → d+f+h<=b+j → d<=b+f → e+g+i<=a+c → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kow z x4 x3 x0 x2)
  have w1 := koe z
  have w2 := Y (kdY x1 (Y (fun r4 => kC z x4 w1 r4 (Y (fun r2 => kew r2 w0)))))
  have w3 := Y (fun r6 => kdL x0 r6 w2)
  kdI (fun rb => kS z x4 w3 (Y (ken x2)) rb (k9b (kD z w1 x2 (ke8 x0) w0))) w3 w2

lemma koy : ¬h+j<=b+d+f → ¬d+f+j<=b+h → j<=b → False := fun x0 x1 x2 =>
  kdL x1 (fun r1 => kdI x0 r1 x2) x2

lemma koz (z : Gap a b c d e f g h i j) : f+j<=b+d+h → e<=c → ¬d+f+j<=b+h → d<=b+f → ¬c+e+g<=a+i → d+j<=b+f+h → ¬h+j<=b+d+f → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := koe z
  have w1 := koy x6 x2
  have w2 := Y (fun r7 => k1Y z w0 x1 x6 x2 (Y (k36 (Y (fun r5 => kp z (Y (kkX z)) x3 x2 x5 w0 x4 r5 (kf1 w1))))) r7 w1)
  kaF w2 (Y (kaD w2 x0)) x6

lemma koA (z : Gap a b c d e f g h i j) : ¬c+e<=a → d+f+h<=b+j → ¬c+e+g<=a+i → False := fun x0 x1 x2 =>
  have w0 := Y (koq z x2 x1 x0)
  have w1 := kov z x2 x1 x0
  have w2 := koe z
  have w3 := Y (k8U w2)
  have w4 := kkD x2 w2
  have w5 := k7w x2
  have w6 := fun ra => kmd z (k8a w2) (k8G w2) w5 ra x1 w1 w0
  have w7 := Y (kog z w0)
  have w8 := k19 z x1 w6 w7 w4
  have w9 := Y (kjN w3 w8)
  have w10 := Y (klu z w5 w0 x1)
  have w11 := Y (kf4 w10)
  have w12 := kox z w1 w7 x1 w11
  have w13 := Y (k1d z w12 x1 w0 w10)
  have w14 := Y (koz z (Y (kol z x2 x1)) w9 w1 w11 x2 (Y (kbw w13 w10)))
  have w15 := Y (ken x1)
  have w16 := Y (kiZ w0 w8)
  have w17 := Y (kkX z)
  have w18 := k1f z w12 w17 w15 w14 (Y (kep x1)) w16 (k6G w16 w12)
  have w19 := Y (fun rt => k1u z w15 w14 w2 (k6h (Y (kjh w3 w6)) w18) w12 rt (Y (kis w1 w14)) w9)
  have w20 := Y (fun rz => kas w19 rz (Y (kbs w13 (Y (fun rx => kh6 z w15 w17 w14 w6 w4 w10 w12 rx (Y (kl8 z (kl0 w8 w6) w6 (Y (k8Y w12)) w15 w10)))))))
  k1b z w0 w15 w20 w19 w18

lemma koB (z : Gap a b c d e f g h i j) : h<=f → ¬i<=g → ¬d+f+j<=b+h → d+f+h<=b+j → c+e+g<=a+i → d+f<=b+h → False := fun x0 x1 x2 x3 x4 x5 =>
  have w0 := koe z
  have w1 := k8G w0
  have w2 := Y (fun r3 => k7P r3 x4)
  have w3 := k8a w0
  have w4 := Y (fun ra => k2w z (Y (keO x5)) w3 w2 ra x0)
  have w5 := Y (k1n z w4 x0 w2 (Y (kaD x0 w4)) w3 (k3F (k1t z w1 w2 w3 (kmc w1 w2) (Y (fun r6 => kaq r6 x5 x0)) x3 x2)))
  have w6 := Y (fun rd => k2y z x2 w2 w0 rd w5)
  have w7 := fun rh => k2B z (ke8 x2) w6 x4 rh (k4x w0 w6)
  kbN (Y (k1v z w3 x4 x1 (Y (kmj z w4)) w7 (Y (kjK z)) w6)) (Y (kay x0 w5)) w7

lemma koC (z : Gap a b c d e f g h i j) : ¬d+f+j<=b+h → g<=e+i → c+g<=a+e+i → c+e<=a+g+i → c<=a+i → c<=a+e+g+i → d+f+h<=b+j → ¬e+g+i<=a+c → h+j<=b+d+f → ¬h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := koe z
  have w1 := k8a w0
  have w2 := k8G w0
  have w3 := fun r8 => kmH z (Y (fun r5 => kij x8 r5 x9)) w2 x2 x3 x6 (k7E x7) r8 x0
  have w4 := Y (k5l (k1u z (Y (ken x6)) x8 w0 (knt w1 w3) x7 x9 (Y (kis x0 x8))))
  have w5 := kaK x9 x0
  have w6 := fun rd => kaN x9 rd w5
  have w7 := Y (kal x9)
  have w8 := kmA z w6 x2 w2 w1 x1 x3 x6 (kmc w2 x3) x0 w4 w7
  have w9 := kbt w8 x6
  have w10 := kbF w9 w8
  k3m (fun rn => k1q z x4 x3 w1 (Y (kms x6 x8)) (k1m z x5 w0 w10) rn (Y (kbH w9 (Y (kaV x8 x9))))) (fun ru => k1A z w1 x2 w2 x1 w7 x0 w6 (Y (kkX z)) (Y (kW z (Y (k1s z x6 (Y (kgn x8)))) w3 (k9H w8 (Y (keo x6))) w10)) w5 ru w4)

lemma koD (z : Gap a b c d e f g h i j) : h<=f → d+f+h<=b+j → c+e+g<=a+i → ¬d<=b → False := fun x0 x1 x2 x3 =>
  have w0 := kbt x3 x1
  have w1 := kbF w0 x3
  have w2 := Y (k7T x2)
  have w3 := koe z
  have w4 := k8a w3
  have w5 := Y (fun rb => k7P rb x2)
  have w6 := Y (fun rc => k2w z (Y (ken x1)) w4 w5 rc x0)
  have w7 := Y (kaD x0 w6)
  k1q z (Y (k7R x2)) w5 w4 (Y (kms x1 (Y (fun r7 => k2m z x1 (k7D w3) r7 x2)))) (k1m z w2 w3 w1) (Y (fun rk => k1n z w6 x0 w5 w7 w4 rk (kds (fun ri => kaq x3 ri x0) (kbA w0 (k1p z w1 w3 w2 (Y (ker x1))))))) (Y (kbH w0 w7))

lemma koE (z : Gap a b c d e f g h i j) : c+e+g<=a+i → d+f+h<=b+j → ¬i<=g → g<=e+i → ¬d+f+j<=b+h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r3 => k7P r3 x0)
  have w1 := koe z
  have w2 := k8a w1
  have w3 := k8G w1
  have w4 := k7D w1
  have w5 := Y (fun rc => k2m z x1 w4 rc x0)
  have w6 := Y (koC z x4 x3 (Y (k7S x0)) w0 (Y (k7R x0)) (Y (k7T x0)) x1 (fun rb => k9o rb (kmd z w2 w3 w4 w0 x1 x4)) w5)
  have w7 := Y (kmg z (Y (ken x1)) w0 w5 w2)
  have w8 := Y (k1n z w7 w6 w0 (Y (kaD w6 w7)) w2 (k3F (k1t z w3 w0 w2 (kmc w3 w0) (Y (koD z w6 x1 x0)) x1 x4)))
  have w9 := Y (fun rn => kds (koB z w6 x2 x4 x1 x0) rn w8)
  have w10 := Y (fun rq => k2y z x4 w0 w1 rq w8)
  k2B z (ke8 x4) w10 x0 (Y (kdp w9 (Y (kdm w9 x1)))) (k4x w1 w10)

lemma koF : d+f+j<=b+h → d+f+h<=b+j → ¬d+f<=b → False := fun x0 x1 x2 =>
  ka0 x2 (k9E x1 x2) x0

lemma koG (z : Gap a b c d e f g h i j) : d+f+h<=b+j → ¬c+e<=a → False := fun x0 x1 =>
  have w0 := Y (koA z x1 x0)
  have w1 := k2K x1 w0
  have w2 := k7x x1
  have w3 := Y (kQ z (Y (koF (Y (koE z w0 x0 w1 (Y (k2D w1)))) x0)) x0 (k7 z w0 w2) w0 (Y (k1s z x0 (Y (kgn (Y (fun r8 => k2m z x0 w2 r8 w0)))))))
  k4x (koe z) (Y (fun rc => k4u w3 rc w0)) w3

lemma koH (z : Gap a b c d e f g h i j) : d+f+h<=b+j → False := fun x0 =>
  have w0 := Y (koG z x0)
  have w1 := koe z
  have w2 := fun r4 => k2L w0 r4 (k8a w1)
  have w3 := Y (k2Y w0 w2)
  have w4 := k7D w1
  k2B z (k7 z w3 w4) (Y (k82 w0)) w3 (Y (k2t z (Y (fun r8 => k2m z x0 w4 r8 w3)) w3 w2 w0)) (k4v w0 (k8z w1))

lemma koI (z : Gap a b c d e f g h i j) : d+j<=b+f+h → f<=b+d → c<=a → False := fun x0 x1 x2 =>
  have w0 := koe z
  have w1 := k4x w0 x2
  have w2 := Y (fun r4 => k4D x2 r4 w1)
  have w3 := fun r9 => k2B z (ke6 (koH z)) x2 w2 r9 w1
  have w4 := Y (k1v z (k8a w0) w2 (fun r6 => k2P r6 w0 (Y (k8w x2))) x1 w3 (Y (kjK z)) x2)
  kbM x0 w4 (fun rc => kbN w4 rc w3)

lemma koJ (z : Gap a b c d e f g h i j) : d+h+j<=b+f → f+j<=b+d+h → h<=f → ¬d+f<=b → d+f<=b+h+j → ¬g+i<=a+c+e → e<=c+g → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := knt (knL z x5) x5
  have w1 := fun r4 => k1z z x5 x3 x4 (koH z) r4 w0
  k1w z (Y (kgK z)) x0 w1 x5 (kml w1 x5) (k1x z (Y (kkX z)) x1 w0 w1 x2 x6)

lemma koK (z : Gap a b c d e f g h i j) : ¬g+i<=c+e → c+g<=a+e+i → c+e<=a+g+i → d+f+j<=b+h → h<=f → ¬d+f<=b → ¬g<=e → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := Y (fun r2 => kk9 r2 x3 x4)
  have w1 := Y (keD x3)
  have w2 := Y (fun r5 => koJ z w0 (Y (fun r3 => keJ r3 x3)) x4 x5 w1 r5 (Y (k3m x6)))
  have w3 := Y (keG x3)
  have w4 := Y (kjK z)
  have w5 := k2s z (ke7 x5) w0 x1 (koe z) (Y (k5x (koI z w3 (Y (k9Q w4 (Y (fun re => ka0 x5 re x3))))) (Y (fun ri => k76 x0 ri (Y (k1b z w2 w1 w0 x4))))))
  kcg w0 (Y (k5 z w3 (Y (fun rb => kfT rb (Y (kl6 z w0)))) w4 w2 (kz z x3 x2 (koH z) x6 w2 (Y (klL z x3))) x0)) w5

lemma koL (z : Gap a b c d e f g h i j) : h<=f → c+e+g<=a+i → d+f+j<=b+h → ¬f+h+j<=b+d → False := fun x0 x1 x2 x3 =>
  have w0 := koH z
  have w1 := Y (kk4 w0 x2)
  have w2 := Y (kjK z)
  have w3 := koI z (Y (keG x2)) (Y (k9Q w2 w1))
  have w4 := Y (fun ra => kas x0 ra (Y (fun r9 => kap x2 r9 x0)))
  have w5 := Y (kl6 z w4)
  have w6 := klG z x3 w4
  have w7 := Y (fun re => k7P re x1)
  have w8 := k2i z w3 w1 w0 x1
  have w9 := Y (koK z w6 (Y (k7S x1)) w7 x2 x0 w8)
  have w10 := k1q z (Y (k7R x1)) w7 (k8a (koe z)) w5 x3 w9
  have w11 := Y (keD x2)
  k4S (Y (fun rn => k4V w3 rn (Y (fun rm => k6 z x1 w2 rm (kc1 (Y (kdE x2 (Y (kaJ x0)))) w10))))) (koJ z w4 (Y (fun rs => keJ rs x2)) x0 w8 w11 (khZ z w3 w9 (fun ro => kco w5 ro w10) w10 (fun rp => k3o w9 rp w6) x0 w11 w7))

lemma koM (z : Gap a b c d e f g h i j) : d+h+j<=b+f → ¬c+g<=a → ¬f+h+j<=b+d → c+e+g<=a+i → d+f<=b+h+j → ¬h<=f → ¬e+g+i<=a+c → ¬i<=a → ¬d+f<=b → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := k1u z x4 (Y (kfl x0)) (koe z) x7 x6 x5 (Y (kdK x8 (Y (kl6 z x0))))
  k6 z x3 (Y (kjK z)) (k5w x1 w0) (kb8 (Y (kbk x8 (Y (kaN x5 x0)))) (kdb (Y (kaS x5 (Y (kfj x0)))) (fun rd => k2r z x2 (Y (k7W x3)) rd x9 w0)))

lemma koN (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → c+e+g<=a+i → j<=f+h → ¬c+e+g<=a → False := fun x0 x1 x2 x3 =>
  klK z x0 (fun r3 => k2z z x0 (Y (kjK z)) (koH z) r3 x2 x3 x1)

lemma koO (z : Gap a b c d e f g h i j) : ¬i<=a → d+h+j<=b+f → ¬c+g<=a → c+e+g<=a+i → d+f<=b+h+j → ¬h<=f → ¬e+g+i<=a+c → ¬d+f<=b → ¬f+h+j<=b+d → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  have w0 := Y (kfl x1)
  have w1 := koe z
  k5D w1 (Y (kin z x6 w0 x5 x0 (Y (fun r8 => kaK x5 r8 (Y (kaN x5 x1)))) (Y (koM z x1 x2 x8 x3 x4 x5 x6 x0 x7)) x4)) (k1u z x4 w0 w1 x0 x6 x5 (Y (kdK x7 (Y (kl6 z x1)))))

lemma koP (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → i<=a → False := fun x0 x1 =>
  k4W (k4P x0 x1) (koe z) x1

lemma koQ (z : Gap a b c d e f g h i j) : c+e+g<=a+i → j<=b → d+f<=b+h+j → ¬e+g+i<=a+c → ¬c+g<=a → d+h+j<=b+f → ¬d+f<=b → ¬h<=f → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := koP z x3
  have w1 := kc z x5 (Y (k7S x0)) x1 (k1u z x2 (Y (kfl x5)) (koe z) w0 x3 x7 (Y (kdK x6 (Y (kl6 z x5))))) (Y (kal x7)) (k4k (k4c x0 x4) x4)
  have w2 := Y (koO z w0 x5 x4 x0 x2 x7 x3 x6)
  have w3 := kb z (Y (k7X x0)) (fun rd => k64 w0 rd w1) x5 w2 w1
  kcg x5 (Y (fun rg => kcA rg w3 w2)) w3

lemma koR : f+h+j<=b+d → d+h+j<=b+f → ¬h+j<=b → False := fun x0 x1 x2 =>
  kcA (fun r1 => kcg x1 r1 x2) x2 x0

lemma koS (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+e+g<=a+i → d+h+j<=b+f → False := fun x0 x1 x2 =>
  have w0 := koH z
  have w1 := Y (kk4 w0 x0)
  have w2 := Y (kjK z)
  have w3 := koe z
  have w4 := fun rb => kC z rb w3 (kee w0) (Y (keC x0))
  have w5 := koI z (Y (kfh x2)) (Y (k9Q w2 w1))
  have w6 := k8p w5
  have w7 := Y (koQ z x1 (Y (k9O w1 (Y (kl6 z x2)))) (Y (keD x0)) w4 w6 x2 (k2i z w5 w1 w0 x1))
  have w8 := Y (koL z w7 x1 x0)
  have w9 := Y (koR w8 x2)
  have w10 := fun rl => k2s z (ke6 w0) x2 (Y (k7S x1)) w3 rl w9
  have w11 := k5H w10 (fun rp => k5D w3 rp w10)
  k9B w1 (Y (kc2 (Y (k6 z x1 w2 (k5w w6 w10))))) (k1x z (Y (kkX z)) (Y (fun rs => keJ rs x0)) (koP z w4) w11 w7 (Y (fun ru => kb z (Y (k7X x1)) w11 x2 w8 ru w9)))

lemma koT (z : Gap a b c d e f g h i j) : d+f+j<=b+h → ¬f<=b → False := fun x0 x1 =>
  kdl (Y (kjK z)) (fun r1 => kdg r1 x1 x0) x1

lemma koU (z : Gap a b c d e f g h i j) : d+f+j<=b+h → c+e+g<=a+i → False := fun x0 x1 =>
  have w0 := koS z x0 x1
  have w1 := koH z
  have w2 := Y (fun r5 => kbD w1 r5 (Y (klL z x0)))
  have w3 := koe z
  kkC z (Y (fun r7 => k2h z (Y (keM x0)) r7 (Y (koN z w0 x1 w2)))) (ke6 w1) (k7Z w3) (k8u w3) w1 w0 (Y (klK z w0)) w2 x1

lemma koV (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → d+f<=b+h → ¬g+i<=a+c+e → False := fun x0 x1 x2 =>
  k1D z x0 x2 (kee (koH z)) x1 (kn4 x2 (Y (k8U (koe z))))

lemma koW (z : Gap a b c d e f g h i j) : ¬g+i<=c+e → d+f+j<=b+h → i<=c → False := fun x0 x1 x2 =>
  koV z (koU z x1) (Y (keC x1)) (fun r5 => kz z x1 (Y (fun r4 => k71 r4 x0)) (koH z) (fun r3 => k3o r3 x2 x0) r5 (Y (klL z x1)) x2)

lemma koX (z : Gap a b c d e f g h i j) : d+f+j<=b+h → d+h+j<=b+f → False := fun x0 x1 =>
  have w0 := fun r1 => koS z x0 r1 x1
  have w1 := Y (kl6 z x1)
  have w2 := fun ra => ki z (koH z) (Y (k7q w0)) (Y (k4Z (koe z))) ra (Y (koT z x0))
  have w3 := Y (kfh x1)
  have w4 := fun rd => ku z x1 (Y (klA z x1 w3)) rd w2 w1
  have w5 := Y (k5 z w3 (Y (fun rf => kfT rf w1)) (Y (kjK z)) (Y (koV z w0 (Y (keC x0)))) (koW z w4 x0) w4)
  kcn (Y (kcg x1 w5)) w5 w2

lemma koY : ¬f+h+j<=b+d → ¬d+h+j<=b+f → h+j<=b → False := fun x0 x1 x2 =>
  kcv (fun r1 => kcn x2 r1 x0) x1 x2

lemma koZ (z : Gap a b c d e f g h i j) : c+g<=a+e+i → i<=g → False := fun x0 x1 =>
  k2P x1 (koe z) (Y (k2O x0 x1))

lemma kp0 : c+g<=a+e+i → c+e<=a+g+i → ¬c<=a+i → False := fun x0 x1 x2 =>
  k3J x2 (fun r1 => k3s r1 x1 x2) x0

lemma kp1 (z : Gap a b c d e f g h i j) : d+f+j<=b+h → e+i<=a+c+g → False := fun x0 x1 =>
  have w0 := kk9 (koX z x0) x0
  have w1 := koe z
  have w2 := fun r7 => kC z r7 w1 (kee (koH z)) (Y (keC x0))
  have w3 := koP z w2
  have w4 := Y (keD x0)
  have w5 := Y (fun rg => k1W z (Y (k7q (koU z x0))) (Y (k4Z w1)) rg x0)
  k5D w1 (Y (kin z w2 w5 w0 w3 x0 x1 w4)) (k1u z w4 w5 w1 w3 w2 w0 (Y (kT z x1 w3 w1 (Y (kgb (Y (kjK z)))) x0)))

lemma kp2 (z : Gap a b c d e f g h i j) : d+f+j<=b+h → False := fun x0 =>
  have w0 := kp1 z x0
  have w1 := Y (k8L w0)
  have w2 := koe z
  have w3 := koU z x0
  have w4 := koH z
  have w5 := fun ra => ki z w4 (Y (k7q w3)) (Y (k4Z w2)) ra (Y (koT z x0))
  have w6 := Y (kjK z)
  have w7 := Y (fun rf => kJ z (Y (fun rd => kbD w4 rd (Y (klL z x0)))) w6 w4 rf w1 (kkD w3 w2))
  have w8 := Y (fun rk => k1P z (Y (koV z w3 (Y (keC x0)))) (Y (keK x0)) (kmL w0 w7) rk w0)
  have w9 := Y (fun rq => k3P (Y (k1c z (Y (k7O w3)) w0 (Y (kkX z)) (kk9 (koX z x0) x0) x0)) rq w0)
  have w10 := fun rt => k1q z (Y (k3s w9 w7)) w7 (k8a w2) rt w5 w9 w8
  k1U z w2 w3 w6 w5 (koZ z w1) w10 (Y (fun ru => kcB w10 ru w8))

lemma kp3 (z : Gap a b c d e f g h i j) : h<=b → ¬f+h+j<=b+d → c<=a+i → c+e<=a+g+i → g<=e → f<=d → False := fun x0 x1 x2 x3 x4 x5 =>
  k8a (koe z) (Y (fun r2 => k1q z x2 x3 r2 x0 x1 x4 (Y (kco x0 x5))))

lemma kp4 (z : Gap a b c d e f g h i j) : ¬h<=b → ¬e+g+i<=a+c → c+g<=a+e+i → h+j<=b+d+f → ¬h+j<=b+d → False := fun x0 x1 x2 x3 x4 =>
  k2R (koZ z x2) (fun r5 => k2v z x3 x0 (Y (kdW x0 x3)) x2 (Y (k8U (koe z))) x1 r5 x4)

lemma kp5 (z : Gap a b c d e f g h i j) : c<=a+i → ¬d+h+j<=b+f → ¬c+e+g<=a → f+j<=b+d+h → ¬f+h+j<=b+d → h<=b → ¬d+j<=b → c+e<=a+g+i → g<=e → ¬i<=g → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  have w0 := kp3 z x5 x4 x0 x7 x8
  have w1 := Y (fun r5 => kcz w0 r5 (Y (fun r4 => kcD w0 r4 x3)))
  have w2 := koH z
  k2z z x1 (Y (kjK z)) w2 (Y (kcN x1 x5)) (Y (knq w2 w1)) x2 (Y (fun r8 => kp z (Y (kkX z)) (Y (kcj w0)) (kp2 z) w1 (koe z) r8 x9 x6))

lemma kp6 (z : Gap a b c d e f g h i j) : h<=b → c<=a+e+g+i → d+h<=b+j → ¬d<=b+f → False := fun x0 x1 x2 x3 =>
  keW x2 (fun r6 => k1p z (ka4 (fun r3 => k9L (Y (kkX z)) r3 x3) x3) (koe z) x1 r6 (Y (kbW x3 x0)))

lemma kp7 (z : Gap a b c d e f g h i j) : c+e<=a+g+i → ¬c+e+g<=a → ¬d+h+j<=b+f → f+j<=b+d+h → ¬f+h+j<=b+d → h<=b → ¬d+j<=b → g<=e → c+g<=a+e+i → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  koZ z x8 (Y (kp5 z (Y (k3s x7 x0)) x2 x1 x3 x4 x5 x6 x0 x7))

lemma kp8 (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬c+e<=a+g+i → c+g<=a+e+i → False := fun x0 x1 x2 =>
  have w0 := koH z
  kkD (k7P x1) (koe z) (Y (kJ z (Y (kjW z w0 x0 (Y (k8g x1)))) (Y (kjK z)) w0 x1 x2))

lemma kp9 (z : Gap a b c d e f g h i j) : c<=a+e → ¬d+j<=b → g<=e+i → ¬d+h+j<=b+f → f<=d+h → c+g<=a+e+i → h<=b → c+e<=a+g+i → c<=a+e+g+i → j<=d+h → ¬j<=f+h → False := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  have w0 := koH z
  have w1 := koe z
  k3m (fun r8 => kp3 z x6 (k1m z x8 w1 (kbF x10 (kbD w0 x10))) (Y (kp0 x5 x7)) x7 r8 (Y (kbB x10 x9))) (fun rg => k1A z (k8a w1) x5 (k8G w1) x2 x4 (kp2 z) x3 (Y (kkX z)) (Y (kp6 z x6 x8 (Y (kdt (kkB z w1 w0 x10) x6)))) x1 rg x0)

lemma kpa (z : Gap a b c d e f g h i j) : h<=b → ¬d+h+j<=b+f → ¬e+g+i<=a+c → ¬h<=f → ¬e+i<=a+c+g → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (kaQ x3 x0)
  have w1 := kp2 z
  have w2 := koH z
  have w3 := Y (fun r4 => klb w2 r4 x0)
  have w4 := koe z
  have w5 := Y (kkX z)
  have w6 := Y (k5l (k1u z (Y (kaM (Y (kaP x3 w5)) x3)) w3 w4 (koP z x2) x2 x3 (Y (kis w1 w3))))
  have w7 := kaK x3 w1
  have w8 := Y (k3Y x4)
  have w9 := Y (kal x3)
  have w10 := Y (k8L x4)
  have w11 := Y (fun rl => kp8 z x2 rl w10)
  have w12 := kkC z w3 (ke9 x1) (k80 x4) (k8u w4) w2 x1 (Y (kcN x1 x0)) (Y (kp9 z w6 w7 w8 x1 w9 w10 x0 w11 (Y (k8Z x4)) (Y (kaI x3 (Y (kdT w2 x0))))))
  have w13 := k9N w0 (k2y z w1 w11 w4 (kkD w12 w4))
  have w14 := fun rB => kp5 z (Y (kp0 w10 w11)) x1 (k7I w12) (Y (fun rx => kij w3 rx x3)) (fun rA => ki z w2 (Y (k7q w12)) (Y (k4Z w4)) rA w0) x0 w7 w11 rB (koZ z w10)
  have w15 := fun rF => k1A z (fun rD => k8d rD x4) w10 (k8G w4) w8 w9 w1 x1 w5 rF w7 (Y (k3m w14)) w6
  ka4 w13 w15 (Y (fun rJ => kW z (Y (k7O w12)) (fun rI => k3Q w14 rI (fun rH => k3P rH w14 x4)) w13 rJ w15))

lemma kpb (z : Gap a b c d e f g h i j) : c+g<=a+e+i → ¬e+g+i<=a+c → ¬h<=b → ¬j<=f+h → False := fun x0 x1 x2 x3 =>
  have w0 := koH z
  have w1 := koe z
  k2j z w0 (fun r6 => kp4 z x2 x1 x0 r6 (fun r5 => kdx x2 r5 (kkB z w1 w0 x3))) x1 (kbi x3) (Y (k8U w1))

lemma kpc (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬h+j<=b+d+f → False := fun x0 x1 =>
  k8U (koe z) (k2j z (koH z) x1 x0 (kkS z x1))

lemma kpd (z : Gap a b c d e f g h i j) : ¬h<=b → ¬d+h+j<=b+f → ¬e+g+i<=a+c → c+g<=a+e+i → False := fun x0 x1 x2 x3 =>
  have w0 := koe z
  have w1 := Y (kpc z x2)
  have w2 := Y (kjK z)
  have w3 := kkC z w1 (kec x0) (k7Z w0) (k8u w0) (koH z) x1 (Y (kcO x0 w2)) (Y (kpb z x3 x2 x0))
  have w4 := k1U z w0 w3 w2 (kcd (kc6 (Y (kkX z)) x0) x0) (koZ z x3) x0
  have w5 := Y (kp4 z x0 x2 x3 w1)
  have w6 := Y (fun rm => kp8 z x2 rm x3)
  k2A z x1 (Y (kbp (kcB x0 w4) w5)) (Y (kcE w4 w5)) (k8p (kkD w3 w0)) w6 x3 (k8G w0) (Y (kp0 x3 w6))

lemma kpe (z : Gap a b c d e f g h i j) : e+i<=c+g → e<=c → ¬h<=b → h+j<=b+d → False := fun x0 x1 x2 x3 =>
  kw z (kcd (kc6 (Y (kkX z)) x2) x2) x3 x0 (Y (k4Z (koe z))) x1 (Y (kdx x2 x3)) (kfJ x2)

lemma kpf (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬h<=f → e<=c → False := fun x0 x1 x2 =>
  have w0 := Y (kpc z x0)
  k1u z (Y (kaM (Y (kaP x1 (Y (kkX z)))) x1)) w0 (koe z) (koP z x0) x0 x1 (Y (kis (kp2 z) w0)) x2

lemma kpg (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬h<=b → False := fun x0 x1 =>
  have w0 := fun r2 => kl6 z r2 x1
  have w1 := kpd z x1 w0 x0
  have w2 := koe z
  have w3 := Y (kjN (Y (k8U w2)) w1)
  have w4 := fun r9 => kn z w2 w1 (Y (kpc z x0)) r9 (kpe z (Y (k5Q w1)) w3 x1)
  have w5 := fun ra => k7S ra w1
  have w6 := Y (kkX z)
  have w7 := k1U z w2 w5 (Y (kjK z)) (kcd (kc6 w6 x1) x1) w4 x1
  have w8 := Y (kcj w7)
  have w9 := fun rk => kp z w6 w8 (kp2 z) rk w2 w5 w4 (kas (Y (fun rh => kpf z x0 rh w3)) w0)
  kcD w7 (kcz w7 w9) (Y (fun rp => k26 z (koH z) rp x0 (fun rm => k9M w8 rm w9) (Y (fun ro => k8L ro w1))))

lemma kph (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬f+j<=b+h → c+e<=a+g+i → h<=f → ¬g<=e → False := fun x0 x1 x2 x3 x4 =>
  k8a (koe z) (Y (fun r2 => k1n z x0 x3 x2 (Y (kaD x3 x0)) r2 x4 x1))

lemma kpi (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → c+e<=a+g+i → ¬f+j<=b+d+h → False := fun x0 x1 x2 =>
  kmg z (Y (fun r7 => k2u z x2 (Y (k8k x1)) r7 (k26 z (koH z) x2 x0 (knb z x2)))) x1 (Y (kpc z x0)) (k8a (koe z)) x2

lemma kpj (z : Gap a b c d e f g h i j) : f+j<=b+d+h → h<=f → h+j<=b+d+f → h<=b → ¬d+h+j<=b+f → j<=b+d → c+e+g<=a+i → False := fun x0 x1 x2 x3 x4 x5 x6 =>
  have w0 := koe z
  have w1 := koH z
  have w2 := fun r7 => kkC z x2 (ke9 x4) (k7Z w0) (k8u w0) w1 x4 (Y (kcN x4 x3)) r7 x6
  have w3 := fun r8 => knq w1 r8 w2
  have w4 := Y (k7T x6)
  have w5 := k1m z w4 w0 w3
  have w6 := k8a w0
  have w7 := Y (fun re => k7P re x6)
  have w8 := k2y z (kp2 z) w7 w0 (fun ro => k1v z w6 x6 (koZ z (Y (k7S x6))) (Y (kmj z x0)) w5 (Y (kjK z)) ro (k1p z w3 w0 w4 (Y (kfv (Y (kkX z))))))
  k1n z x0 x1 w7 x5 w6 (fun rf => k1q z (Y (k7R x6)) w7 w6 x3 w5 rf (Y (kbH w2 x5))) w8

lemma kpk (z : Gap a b c d e f g h i j) : h<=f → ¬d+h+j<=b+f → ¬e+g+i<=a+c → c+e<=a+g+i → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kpi z x2 x3)
  have w1 := Y (kaD x0 w0)
  have w2 := Y (kpg z x2)
  have w3 := kpj z w0 x0 (Y (kaF x0 w1)) w2 x1 w1
  have w4 := koe z
  have w5 := kkD w3 w4
  have w6 := Y (fun rh => k1n z w0 x0 x3 w1 (k8a w4) rh (k2y z (kp2 z) x3 w4 w5))
  kp7 z x3 (k7I w3) x1 w0 (fun rc => kkG z x1 (Y (k7q w3)) w4 w5 (koH z) rc (Y (fun r7 => k8i r7 x3))) w2 (kas x0 x1) w6 (Y (k3v w6 (Y (k3s w6 x3))))

lemma kpl (z : Gap a b c d e f g h i j) : ¬c+e<=a+g+i → h<=f → ¬e+g+i<=a+c → ¬d<=b → False := fun x0 x1 x2 x3 =>
  k16 z (Y (kkX z)) (fun r6 => k1T z (Y (k8Y x2)) x0 (kl0 (kp8 z x2 x0) x0) x1 r6 (fun r5 => kaq x3 r5 x1)) x2 x3 (Y (k8g x0)) (k9b (koP z x2))

lemma kpm (z : Gap a b c d e f g h i j) : ¬e+g+i<=a+c → ¬d+h+j<=b+f → h<=f → False := fun x0 x1 x2 =>
  have w0 := kpk z x2 x1 x0
  have w1 := Y (kpl z w0 x2 x0)
  have w2 := Y (fun r3 => khi x1 r3 w1)
  have w3 := Y (kpc z x0)
  kl8 z (kl0 (kp8 z x0 w0) w0) w0 (Y (k8Y x0)) w2 w1 (kh6 z w2 (Y (kkX z)) w3 w0 (fun r8 => kjV z x1 w0 r8 w3) w1 x0 (kee (koH z)))

lemma kpn (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬e+g+i<=a+c → False := fun x0 x1 =>
  have w0 := kpm z x1 x0
  have w1 := kpf z x1 w0
  k5D (koe z) (Y (fun r6 => k5H w1 r6 (Y (kpa z (Y (kpg z x1)) x0 x1 w0)))) w1

lemma kpo (z : Gap a b c d e f g h i j) : ¬j<=h → h<=b → e+g+i<=a+c → c<=a+e+g+i → False := fun x0 x1 x2 x3 =>
  have w0 := koe z
  have w1 := fun r4 => khd z (koH z) x2 (k8G w0) r4 x0
  k1p z (ka4 x0 w1) w0 x3 (Y (kfv (Y (kkX z)))) (Y (kbW w1 x1))

lemma kpp (z : Gap a b c d e f g h i j) : ¬i<=g → ¬c+e+g<=a+i → ¬d+j<=b → j<=h → False := fun x0 x1 x2 x3 =>
  have w0 := Y (kkX z)
  have w1 := Y (k9L w0 x3)
  kp z w0 w1 (kp2 z) (Y (k9M w1 x3)) (koe z) x1 x0 x2

lemma kpq (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → ¬c+e+g<=a+i → ¬d+j<=b → f<=d+h → ¬c+g<=a+e+i → ¬d+h+j<=b+f → h<=b → d+f<=b+h+j → False := fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  have w0 := koH z
  have w1 := Y (kpn z x5)
  have w2 := koe z
  have w3 := kp2 z
  have w4 := Y (fun r8 => klb w0 r8 x6)
  have w5 := Y (kS z w1 (Y (kis w3 w4)) x7 w4)
  have w6 := fun rh => k8D rh x4
  have w7 := fun ri => kq z w3 (kew (kC z w1 w2 (kee w0))) w1 (kpp z (fun rf => k1V z x4 x3 (Y (kfU x6)) x0 x5 (Y (kkX z)) (koY x0 x5) rf (Y (k9d w5))) x1 x2) ri w6
  have w8 := Y (kle z w0 (k7w x1) (Y (k9o w1)))
  have w9 := Y (kby w8 x6)
  kw z x0 (Y (kbO (Y (kbW w7 x6)) w9)) (Y (k5Q x4)) (Y (k4Z w2)) (Y (fun rv => k5A rv w6 w5)) (Y (kdw w7 w9)) (kcb (kc7 x6 x0) (kbv w8 w7))

lemma kpr (z : Gap a b c d e f g h i j) : ¬h<=f → ¬d+h+j<=b+f → ¬c+e<=a+g+i → False := fun x0 x1 x2 =>
  have w0 := koH z
  have w1 := Y (kpn z x1)
  have w2 := koe z
  have w3 := k7P x2
  have w4 := Y (kjK z)
  have w5 := fun rd => kJ z (Y (kle z w0 (k7z x2) (Y (k8g x2)))) w4 w0 x2 rd (kkD w3 w2)
  have w6 := Y (kkX z)
  have w7 := k13 z x2 (Y (kfv w6)) w1
  have w8 := kp2 z
  have w9 := fun rn => kpq z w7 w3 (kaK x0 w8) (Y (kal x0)) w5 x1 rn (Y (kaM (Y (kaP x0 w6)) x0))
  have w10 := Y (fun rp => k1U z w2 w3 w4 w7 rp w9 (Y (klc z w5 x2 (Y (fun re => kaE re x0)) w9)))
  have w11 := Y (kjN (Y (k8U w2)) w5)
  have w12 := fun rv => kn z w2 w5 rv w10 (kpe z (Y (k5Q w5)) w11 w9)
  kdI w12 (Y (kdF (kC z w1 w2 (kee w0)))) (Y (k1Y z w2 w11 w12 w8 (Y (k36 w10)) x0))

lemma kps (z : Gap a b c d e f g h i j) : ¬h<=f → ¬h+j<=b+d+f → False := fun x0 x1 =>
  have w0 := koH z
  have w1 := Y (fun r3 => kpc z r3 x1)
  have w2 := koe z
  have w3 := fun r7 => kfl r7 x1
  have w4 := klb w0 x1
  have w5 := Y (kjK z)
  have w6 := k2z z w3 w5 w0 (Y (kcO w4 w5)) (Y (kle z w0 (k7D w2) (Y (k9o w1)))) (k2h z (Y (kel w0)) x1)
  have w7 := kp2 z
  have w8 := fun ro => k36 ro (fun rn => k1Y z w2 (Y (k5x (kkD w6 w2) (Y (khg (Y (kpr z x0 w3)) w1)))) x1 w7 rn x0 (koy x1 w7))
  kq z w7 (kew (kC z w1 w2 (kee w0))) w1 (kpp z w8 w6 (kaK x0 w7)) (Y (kcj (k1U z w2 w6 w5 (kg5 x1) w8 w4))) (k8G w2)

lemma kpt (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → ¬h<=f → False := fun x0 x1 =>
  have w0 := Y (kpn z x0)
  have w1 := Y (kps z x1)
  have w2 := koe z
  have w3 := koH z
  have w4 := fun re => kkC z w1 (ke9 x0) (k7Z w2) (k8u w2) w3 x0 (Y (klK z x0)) re (Y (fun r7 => kk1 z (Y (kpr z x1 x0)) w1 (Y (kaM (Y (kaP x1 (Y (kkX z)))) x1)) r7 w0))
  kle z w3 (k7D w2) (Y (k9o w0)) w4

lemma kpu (z : Gap a b c d e f g h i j) : ¬c+e+g<=a+i → e+g+i<=a+c → ¬d+j<=b → ¬i<=g → ¬h<=b → False := fun x0 x1 x2 x3 x4 =>
  have w0 := koe z
  kcj (k1U z w0 x0 (Y (kjK z)) (kcd (kc6 (Y (kkX z)) x4) x4) x3 x4) (fun ra => khd z (koH z) x1 (k8G w0) ra (kpp z x3 x0 x2))

lemma kpv (z : Gap a b c d e f g h i j) : i<=g → h+j<=b+d+f → e+g+i<=a+c → h<=b → ¬j<=h → False := fun x0 x1 x2 x3 x4 =>
  have w0 := koH z
  have w1 := koe z
  have w2 := Y (kbr (Y (kle z w0 (k7D w1) (Y (k9o x2)))) (Y (kbW (fun r7 => khd z w0 x2 (k8G w1) r7 x4) x3)))
  have w3 := kpo z x4 x3 x2
  have w4 := k13 z (k8i w3) (Y (kfv (Y (kkX z)))) x2
  kdp w2 (Y (kw z w4 (Y (kn z w1 (fun rf => koZ z rf x0) x1 x0)) (Y (k5R w3)) (Y (k4Z w1)) (Y (k5D w1 (Y (k36 x0)))) w2)) w4

lemma kpw (z : Gap a b c d e f g h i j) : h+j<=b+d+f → ¬d+h+j<=b+f → i<=g → False := fun x0 x1 x2 =>
  have w0 := koe z
  have w1 := fun r3 => koZ z r3 x2
  have w2 := Y (kn z w0 w1 x0 x2)
  have w3 := Y (k36 x2)
  have w4 := Y (k5W (k2P x2 w0) w3)
  have w5 := Y (k5D w0 w3)
  have w6 := Y (fun r9 => kpe z w4 w5 r9 w2)
  have w7 := Y (kpv z x2 x0 (Y (kpn z x1)) w6)
  have w8 := Y (k9O w7 w6)
  have w9 := Y (k2V x2)
  have w10 := k4u w9 (fun re => k4x w0 re w9)
  have w11 := ke z w8 w9 (Y (k8U w0)) w10 x1
  have w12 := Y (kpt z x1)
  kw z w11 w2 w4 (Y (k4Z w0)) w5 (Y (fun rn => kdu (khi x1 (kpq z w11 w10 (kas w12 x1) (Y (k9B w7 (Y (klK z x1)))) w1 x1 w6)) rn w8)) (kbd (Y (fun ro => k9y w12 ro w7)) (koY w11 x1))

lemma kpx (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → h+j<=b+d+f → False := fun x0 x1 =>
  have w0 := koH z
  have w1 := Y (kpn z x0)
  have w2 := koe z
  have w3 := kpw z x1 x0
  have w4 := Y (kle z w0 (k7D w2) (Y (k9o w1)))
  have w5 := kkC z x1 (ke9 x0) (k7Z w2) (k8u w2) w0 x0 (Y (klK z x0)) w4
  have w6 := kas (Y (kpt z x0)) x0
  have w7 := kpp z w3 w5 w6
  have w8 := fun rl => kq z (kp2 z) (kew (kC z w1 w2 (kee w0))) w1 w7 rl (k8G w2)
  have w9 := Y (kpu z w5 w1 w6 w3)
  have w10 := Y (kby w4 w9)
  have w11 := Y (kdw w8 w10)
  have w12 := kpo z w7 w9 w1
  have w13 := k13 z (k8i w12) (Y (kfv (Y (kkX z)))) w1
  kdp w11 (Y (kw z w13 (Y (kbO (Y (kbW w8 w9)) w10)) (Y (k5R w12)) (Y (k4Z w2)) (Y (k5n w12)) w11)) w13

lemma kpy (z : Gap a b c d e f g h i j) : ¬d+h+j<=b+f → False := fun x0 =>
  have w0 := Y (kpn z x0)
  have w1 := Y (kpt z x0)
  have w2 := kpx z x0
  have w3 := koH z
  have w4 := klb w3 w2
  have w5 := koe z
  have w6 := fun rd => kq z (kp2 z) (kdD (Y (kaJ w1)) w4) w0 (k9y w1 (kkS z w2)) rd (k8G w5)
  have w7 := Y (kle z w3 (k7D w5) (Y (k9o w0)))
  have w8 := fun ri => kaF w1 ri w2
  have w9 := Y (kjK z)
  have w10 := k2z z x0 w9 w3 (Y (klK z x0)) w7 (k2h z (Y (kel w3)) w2)
  have w11 := k1V z (fun rx => kJ z w7 w9 w3 (fun rw => k2w z (Y (keQ w2)) (k8a w5) rw (fun ru => kaD w1 ru w8) w1) rx (kkD w10 w5)) (Y (kcT w6)) (Y (kaT w1)) (kg5 w2) x0 (Y (kkX z)) (kfS w2) (Y (fun rz => kpu z w10 w0 (kas w1 x0) rz w4))
  k95 (Y (kF z w0 (kbz w7 w8) (kfp w6) (Y (khA w10 w0)) (Y (fun re => kcj re w6)))) w11

lemma kpz (z : Gap a b c d e f g h i j) : i<=c → f+j<=b+d+h → ¬c<=a → j<=b → ¬g+i<=c+e → False := fun x0 x1 x2 x3 x4 =>
  have w0 := Y (fun r3 => k71 r3 x4)
  have w1 := koe z
  have w2 := k2y z (kp2 z) w0 w1 x2
  k1n z x1 (Y (kaR w2 x3)) w0 (Y (kfX x3)) (k8a w1) (fun r1 => k3o r1 x0 x4) w2

lemma kpA (z : Gap a b c d e f g h i j) : e+g+i<=a+c → i<=g → False := fun x0 x1 =>
  have w0 := koH z
  have w1 := Y (kpy z)
  have w2 := Y (kl6 z w1)
  have w3 := koe z
  have w4 := Y (khd z w0 x0 (k8G w3) (Y (kfg w1)))
  have w5 := Y (kpz z (Y (kiZ (Y (k9o x0)) (fun r5 => koZ z r5 x1))) (Y (k9R w4 (Y (k9Q (Y (kjK z)) w4)))) (fun rf => k4x w3 rf (Y (k2V x1))) (Y (k9O w4 w2)))
  have w6 := Y (k67 w3)
  have w7 := Y (fun rj => ku z w1 w6 w5 rj w2)
  have w8 := ki z w0 (Y (k2X x1)) (Y (k4Z w3)) w7
  kd6 w8 (Y (kd7 w8 w7)) (Y (fun ro => kk z w6 w7 ro w5))

lemma kpB (z : Gap a b c d e f g h i j) : e+g+i<=a+c → ¬c+e+g<=a+i → False := fun x0 x1 =>
  have w0 := koe z
  have w1 := Y (k67 w0)
  have w2 := Y (khA x1 x0)
  have w3 := Y (kpy z)
  have w4 := Y (kfg w3)
  have w5 := koH z
  have w6 := Y (khd z w5 x0 (k8G w0) w4)
  have w7 := kkD x1 w0
  have w8 := Y (fun rl => keX rl (Y (kp z (Y (kkX z)) w4 (kp2 z) (Y (kfh w3)) w0 x1 (kpA z x0))))
  kk1 z (Y (kl7 z w8 w7 (kee w5) w2 w1 w3)) (Y (kfl w3)) (Y (kl5 z w1 (Y (kpz z w2 (Y (k9R w6 (Y (k9Q (Y (kjK z)) w6)))) w7 (Y (k9O w6 (Y (kl6 z w3)))))) w8)) x1 x0

lemma kpC (z : Gap a b c d e f g h i j) : e+g+i<=a+c → False := fun x0 =>
  have w0 := Y (kpy z)
  have w1 := koe z
  have w2 := koH z
  have w3 := Y (khd z w2 x0 (k8G w1) (Y (kfg w0)))
  have w4 := Y (kjK z)
  have w5 := Y (k9Q w4 w3)
  have w6 := Y (kfh w0)
  have w7 := koI z w6 w5
  have w8 := Y (kpB z x0)
  have w9 := Y (fun re => k7P re w8)
  have w10 := k2y z (kp2 z) w9 w1 w7
  have w11 := Y (kl6 z w0)
  have w12 := k2s z (ke6 w2) w0 (Y (k7S w8)) w1 (Y (k5x w7 (Y (khg w9 x0))))
  have w13 := fun rq => kcg w0 rq w12
  have w14 := fun rt => ku z w0 (Y (k67 w1)) rt (kcA w13 w12) w11
  k3o (Y (kph z (Y (k9R w3 w5)) w10 w9 (Y (kaR w10 (Y (k9O w3 w11)))))) (Y (fun rv => k5 z w6 (Y (fun ru => kfT ru w11)) w4 (Y (k9o x0)) rv w14 w13)) w14

lemma kpD (z : Gap a b c d e f g h i j) : i<=c → f+h+j<=b+d → False := fun x0 x1 =>
  have w0 := koe z
  have w1 := ki z (koH z) (Y (fun r4 => k6L r4 x0)) (Y (k4Z w0)) x1
  have w2 := Y (kpy z)
  kk z (Y (k67 w0)) x1 (kd6 w1 (Y (kd7 w1 x1))) (Y (kpz z x0 (Y (kg2 x1)) (koI z (Y (kfh w2)) (Y (kg1 x1))) (Y (kfR (Y (koR x1 w2))))))

lemma kpE (z : Gap a b c d e f g h i j) : i<=c → False := fun x0 =>
  have w0 := Y (kpy z)
  have w1 := klG z (kpD z x0) w0
  have w2 := Y (fun r4 => k71 r4 w1)
  have w3 := kpC z
  have w4 := Y (kpi z w3 w2)
  have w5 := k6B x0 (koP z w3)
  kaS (fun rd => kph z w4 (k2y z (kp2 z) w2 (koe z) w5) w2 rd (fun r7 => k3o r7 x0 w1)) (Y (kfj w0)) (fun re => kpz z x0 w4 w5 re w1)

lemma kpF (z : Gap a b c d e f g h i j) : f+j<=b+d+h → ¬j<=b → False := fun x0 x1 =>
  kd2 x1 (kcS (Y (kpy z)) x1) x0

lemma kpG (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → f+j<=b+d+h → False := fun x0 x1 =>
  have w0 := Y (kkX z)
  have w1 := Y (kpy z)
  have w2 := Y (kfh w1)
  have w3 := kp2 z
  have w4 := koI z w2 (Y (kmj z x1))
  have w5 := klG z x0 w1
  have w6 := Y (fun ra => k71 ra w5)
  have w7 := koe z
  have w8 := k2y z w3 w6 w7 w4
  have w9 := Y (kpF z x1)
  have w10 := Y (kaR w8 w9)
  have w11 := Y (kph z x1 w8 w6 w10)
  have w12 := kpE z
  have w13 := Y (kl6 z w1)
  have w14 := Y (k6C w12)
  have w15 := Y (kjK z)
  have w16 := fun rm => k5 z w2 (Y (fun rk => kfT rk w13)) w15 rm w12 w5 (kp3 z w13 x0 w14 w6 w11)
  have w17 := fun rn => k3B w11 rn w16
  have w18 := fun ro => k3A w11 ro w17
  have w19 := Y (k1w z (Y (kgK z)) w1 w18 w16 w17)
  k6 z (Y (fun rt => kp z w0 (Y (kfg w1)) w3 w2 w7 rt (koZ z (Y (k3v w11 w14))) (kcR w19 w8))) w15 (k4V w4 (fun rx => k4S rx (fun rw => k1x z w0 x1 (koP z (kpC z)) w18 w10 rw w19))) (kc1 w9 (k1q z w14 w6 (k8a w7) w13 x0 w11))

lemma kpH (z : Gap a b c d e f g h i j) : ¬f+h+j<=b+d → False := fun x0 =>
  k71 (fun r5 => kpi z (kpC z) r5 (kpG z x0)) (klG z x0 (Y (kpy z)))

lemma kpI (z : Gap a b c d e f g h i j) : ¬g+i<=c+e → False := fun x0 =>
  have w0 := Y (fun r1 => k71 r1 x0)
  have w1 := kpC z
  have w2 := Y (kpi z w1 w0)
  have w3 := Y (kpH z)
  have w4 := koe z
  have w5 := Y (fun r8 => k1m z (Y (k72 x0)) w4 r8 w3)
  have w6 := k2y z (kp2 z) w0 w4 (koI z w5 (Y (kg1 w3)))
  have w7 := Y (kaR w6 (Y (kkF w3 w5)))
  have w8 := Y (kph z w2 w6 w0 w7)
  have w9 := Y (kpy z)
  have w10 := Y (koR w3 w9)
  have w11 := kpE z
  have w12 := fun rm => k2s z (ke6 (koH z)) w9 (Y (k3v w8 (Y (k6C w11)))) w4 rm w10
  have w13 := k5H w12 (fun rn => k5D w4 rn w12)
  have w14 := k1x z (Y (kkX z)) w2 (koP z w1) w13 w7 (Y (fun rr => kb z (Y (k73 x0)) w13 w9 w3 rr w10))
  have w15 := fun rz => k5 z w5 (Y (fun rx => kfT rx (Y (kl6 z w9)))) (Y (kjK z)) rz w11 x0 (fun rv => kct rv w14)
  k3B w8 (Y (fun rA => k1w z (Y (kgK z)) w9 w13 w15 rA w14)) w15

lemma final_cover (z : Gap a b c d e f g h i j) : False :=
  have w0 := Y (kpH z)
  have w1 := koe z
  have w2 := Y (kpI z)
  have w3 := ki z (koH z) (Y (k74 w2)) (Y (k4Z w1)) w0
  kd7 w3 w0 (fun ra => kd6 w3 ra (Y (fun r5 => kk z (Y (k67 w1)) w0 r5 w2)))

end Cover

theorem all_slots : UpToTen := by
  intro a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ha hb
  by_contra bad
  exact Cover.final_cover ⟨ha,hb,bad⟩

end ShufTen

namespace ShufTen

/-- Even binary words with at most ten runs have a shuffle-square cut. -/
theorem ten_run_result (w : List (Fin 2)) (even : ∀ d, Even (w.count d))
    (runs : ∃ rs : List (List (Fin 2)), rs.length ≤ 10 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) :
    ∃ a b c, w = a ++ b ++ c ∧ ∃ z : List (Fin 2 × Bool),
      (z.map Prod.fst = b ++ a ++ c ∨ z.map Prod.fst = a ++ c ++ b ∨ z.map Prod.fst = c ++ b ++ a) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst :=
  cutSS_to_goal (at_most_ten all_slots w even runs)

end ShufTen

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1.H1 := by
  intro w even _ _ _ runs _ _ _ _ _
  exact ShufTen.ten_run_result w even runs
