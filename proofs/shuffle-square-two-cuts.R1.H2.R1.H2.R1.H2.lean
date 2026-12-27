import OMAReductions.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1

-- Step shuffle-square-two-cuts.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction shuffle-square-two-cuts.R1.H2.R1.H2.R1
-- Credit: @sturdy4days

/-!
Two cuts suffice for even binary words with at most twelve constant runs.
There is no length bound. Empty slots cover the eleven-run case and all
shorter presentations, including the empty word.

Normalize the two letters and the run list. We use two constructions.
The first rearranges three pieces and maintains at most two unmatched
constant blocks. A schedule prescribes how far to extend each trace.
The second constructs two equal four-run traces at prescribed prefix
counts. Both reduce to comparing subset sums of six lengths per letter.

Each region below verifies a sufficient list of comparisons, including
integer choices of the cuts. Reversing and exchanging letters supplies a
second region. If no cut works, each region supplies a disjunction saying
one of its comparisons must fail. Further clauses follow by addition of
inequalities. A resolution certificate combines them to give the empty
clause. All checks are by the Lean kernel.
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

def cntRuns : Fin 2 → List (Fin 2 × ℕ) → ℕ
  | _, [] => 0
  | ⟨0, _⟩, (⟨0, _⟩, k) :: ps => k + cntRuns 0 ps
  | ⟨0, _⟩, (⟨1, _⟩, _) :: ps => cntRuns 0 ps
  | ⟨1, _⟩, (⟨1, _⟩, k) :: ps => k + cntRuns 1 ps
  | ⟨1, _⟩, (⟨0, _⟩, _) :: ps => cntRuns 1 ps

lemma count_evalRuns (d : Fin 2) (ps : List (Fin 2 × ℕ)) :
    (evalRuns ps).count d = cntRuns d ps := by
  induction ps with
  | nil => fin_cases d <;> rfl
  | cons p ps ih =>
    rcases p with ⟨c, k⟩
    simp only [evalRuns, List.flatMap_cons, List.count_append]
    change (List.replicate k c).count d + (evalRuns ps).count d = cntRuns d ((c, k) :: ps)
    rw [ih]
    fin_cases d <;> fin_cases c <;> (dsimp only; simp [cntRuns, List.count_replicate])


end ShufTen
namespace ShufTen
/-- Sum the lengths in the positions selected by a mask, first slot at bit zero. -/
def pickSum : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, m => (if m.testBit 0 then x else 0) + pickSum xs (m >>> 1)

/-- Low six bits select the right side, next six bits the left side. -/
def FitsSign (xs : List ℕ) (v : ℕ) : Prop :=
  pickSum xs ((v >>> 6) % 64) ≤ pickSum xs (v % 64)

def FitsAll (xs : List ℕ) (vs : List ℕ) : Prop :=
  ∀ v ∈ vs, FitsSign xs v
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

/-- A tiling of the inner runs by pop-push pairs and single swaps.
The swaps occur in pairs, with any number of pop-push pairs in between.
The last two runs are reserved for closing both traces. -/
inductive Tiling where
  | done (x y : ℕ)
  | pair (x y : ℕ) (rest : Tiling)
  | twist (x : ℕ) (inside : List (ℕ × ℕ)) (z : ℕ) (rest : Tiling)

namespace Tiling

variable {w : List (Fin 2)} {f g : Fin 2} {a b : ℕ}

def total (i : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t::ts => i t + total i ts

def playPairs (f g : Fin 2) : List (ℕ × ℕ) → List (Fin 2) → List (Fin 2)
  | [], w => w
  | (x,y)::ts, w => playPairs f g ts (w ++ List.replicate x f ++ List.replicate y g)

lemma reindex {i j : ℕ} (h : Pending w f g a b) (ha : a = i) (hb : b = j) :
    Pending w f g i j :=
  ha ▸ hb ▸ h

lemma pairsSound : ∀ (ts : List (ℕ × ℕ)) {u : List (Fin 2)} {k : ℕ},
    Pending u f g (total Prod.fst ts + a) k →
    Pending (playPairs f g ts u) f g a (k + total Prod.snd ts)
  | [], _, _, h => reindex h (Nat.zero_add a) rfl
  | (x,y)::ts, _, k, h =>
    let pop := h.pop x (total Prod.fst ts + a) (Nat.add_assoc x _ a).symm
    let push := pop.push y (k+y) rfl
    reindex (pairsSound ts push) rfl (Nat.add_assoc k y _)

/-- The front length is read backwards from the closing runs. -/
def front : Tiling → ℕ
  | .done x _ => x
  | .pair x _ r => x + front r
  | .twist x ts _ r => x - (front r - total Prod.snd ts)

/-- The rear length is read forwards from the starting pair. -/
def fits : Tiling → ℕ → Prop
  | .done _ y, b => b ≤ y ∧ (b+y)%2 = 0
  | .pair _ y r, b => fits r (b+y)
  | .twist x ts z r, b =>
    total Prod.snd ts ≤ front r ∧ front r - total Prod.snd ts ≤ x ∧
    total Prod.fst ts ≤ b ∧ b - total Prod.fst ts ≤ z ∧
    fits r (z - (b - total Prod.fst ts))

def play (f g : Fin 2) : Tiling → List (Fin 2) → List (Fin 2)
  | .done x y, w => w ++ List.replicate x f ++ List.replicate y g
  | .pair x y r, w => play f g r (w ++ List.replicate x f ++ List.replicate y g)
  | .twist x ts z r, w =>
    play f g r (playPairs g f ts (w ++ List.replicate x f) ++ List.replicate z g)

lemma soundAux : ∀ (r : Tiling) {u : List (Fin 2)} {k : ℕ},
    Pending u f g r.front k → r.fits k → TaggedSS (r.play f g u)
  | .done _ y, _, _, h, ok => h.finish y ok.1 ok.2
  | .pair x y r, _, k, h, ok =>
    soundAux r ((h.pop x r.front rfl).push y (k+y) rfl) ok
  | .twist x ts z r, _, k, h, ok =>
    let c := total Prod.fst ts
    let d := total Prod.snd ts
    let first := h.swap x (r.front - d) (Nat.sub_add_cancel ok.2.1)
    let mid := pairsSound (a := k-c) ts (reindex first (Nat.add_sub_of_le ok.2.2.1).symm rfl)
    let mid2 := reindex mid rfl (Nat.sub_add_cancel ok.1)
    let last := mid2.swap z (z - (k - c)) (Nat.add_sub_of_le ok.2.2.2.1)
    soundAux r last ok.2.2.2.2

def word (r : Tiling) (f g : Fin 2) (x y : ℕ) : List (Fin 2) :=
  r.play f g (List.replicate x f ++ List.replicate y g)

def valid (r : Tiling) (x y : ℕ) : Prop :=
  r.front ≤ x ∧ (x+r.front)%2 = 0 ∧ r.fits y

theorem sound (r : Tiling) (f g : Fin 2) (x y : ℕ) (ok : r.valid x y) :
    TaggedSS (r.word f g x y) :=
  soundAux r (Pending.start f g x y r.front ok.1 ok.2.1) ok.2.2

/-- Unlike a sum with a leading zero, this reduces to the literal
left-associated expression used in the run lemmas. -/
def tally : List ℕ → ℕ
  | [] => 0
  | x::xs => xs.foldl (· + ·) x

lemma tally_eq (xs : List ℕ) : tally xs = xs.sum := by
  rw [List.sum_eq_foldl_nat]
  cases xs <;> simp [tally]

lemma total_eq (f : ℕ × ℕ → ℕ) : ∀ ts, (ts.map f).sum = total f ts
  | [] => rfl
  | t::ts => congrArg (f t + ·) (total_eq f ts)

/-- The original order in each of the two colour classes. -/
def sides : Tiling → List ℕ × List ℕ
  | .done x y => ([x],[y])
  | .pair x y r => (x :: (sides r).1, y :: (sides r).2)
  | .twist x ts z r =>
    (x :: (ts.map Prod.snd ++ (sides r).1),ts.map Prod.fst ++ z :: (sides r).2)

/-- The first length as a difference of two ordered subsums. -/
def forms : Tiling → List ℕ × List ℕ
  | .done x _ => ([x],[])
  | .pair x _ r => (x :: (forms r).1, (forms r).2)
  | .twist x ts _ r => (x :: (ts.map Prod.snd ++ (forms r).2), (forms r).1)

def inner (p n u v : List ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | t::ts =>
    tally ((t::ts).map Prod.snd ++ n) ≤ tally p ∧
      tally (v ++ (t::ts).map Prod.fst) ≤ tally u

lemma inner_le (p n u v : List ℕ) (ts : List (ℕ × ℕ))
    (hp : n.sum ≤ p.sum) (hu : v.sum ≤ u.sum) (h : inner p n u v ts) :
    total Prod.snd ts + n.sum ≤ p.sum ∧ v.sum + total Prod.fst ts ≤ u.sum := by
  cases ts with
  | nil => simpa [total] using And.intro hp hu
  | cons t ts => simpa only [inner,tally_eq,List.sum_append,total_eq] using h

def guards : Tiling → List ℕ → List ℕ → Prop
  | .done _ y, u, v => tally u ≤ tally (v ++ [y])
  | .pair _ y r, u, v => guards r (u ++ [y]) v
  | .twist x ts z r, u, v =>
    tally r.forms.1 ≤ tally (x :: (ts.map Prod.snd ++ r.forms.2)) ∧
    tally u ≤ tally (v ++ ts.map Prod.fst ++ [z]) ∧
    inner r.forms.1 r.forms.2 u v ts ∧
    guards r (v ++ ts.map Prod.fst ++ [z]) u

lemma interpret (r : Tiling) : ∀ (u v : List ℕ), v.sum ≤ u.sum → r.guards u v →
    r.forms.1.sum = r.front + r.forms.2.sum ∧
    r.sides.1.sum % 2 = r.front % 2 ∧
    ((u.sum - v.sum + r.sides.2.sum) % 2 = 0 → r.fits (u.sum - v.sum)) := by
  induction r with
  | done x y =>
    intro u v hu h
    simp [guards,tally_eq,sides,forms,fits,front] at h ⊢
    omega
  | pair x y r ih =>
    intro u v hu h
    obtain ⟨hf,he,hb⟩ := ih (u ++ [y]) v (by simp; omega) h
    simp [List.sum_append] at hb
    simp only [sides,forms,fits,front,List.sum_cons]
    refine ⟨by omega,by omega,?_⟩
    intro hpar
    rw [show u.sum - v.sum + y = u.sum + y - v.sum by omega]
    exact hb (by omega)
  | twist x ts z r ih =>
    intro u v hu h
    obtain ⟨hf,hb,hm,ht⟩ := h
    simp only [tally_eq,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,total_eq] at hf hb
    obtain ⟨ha,he,hk⟩ := ih (v ++ ts.map Prod.fst ++ [z]) u
      (by simpa only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,total_eq] using hb) ht
    obtain ⟨hd,hc⟩ := inner_le _ _ _ _ _ (by omega) hu hm
    simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,total_eq] at hk
    simp only [sides,forms,fits,front,List.sum_append,List.sum_cons,total_eq]
    refine ⟨by omega,by omega,?_⟩
    intro hpar
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    rw [show z - (u.sum - v.sum - total Prod.fst ts) =
      v.sum + total Prod.fst ts + z - u.sum by omega]
    exact hk (by omega)

theorem schedule (r : Tiling) (f g : Fin 2) (x y : ℕ)
    (he : Even (tally (x :: r.sides.1))) (ho : Even (tally (y :: r.sides.2)))
    (hx : tally r.forms.1 ≤ tally (x :: r.forms.2)) (h : r.guards [y] []) :
    TaggedSS (r.word f g x y) := by
  obtain ⟨ha,hb,hc⟩ := r.interpret [y] [] (by simp) h
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk⟩ := ho
  simp [tally_eq] at hj hk hx hc
  exact r.sound f g x y ⟨by omega,by omega,hc (by omega)⟩

lemma skip (p q t : List ℕ) : tally (p ++ t) ≤ tally (p ++ q ++ t) := by
  simp only [tally_eq,List.sum_append]
  omega

end Tiling

abbrev CutTag10 (c0 : Fin 2) (a b c d e f g h i j : ℕ) : Prop :=
  Even (a+c+e+g+i) → Even (b+d+f+h+j) →
    TaggedSS (List.replicate a c0 ++ List.replicate b (1-c0) ++
      List.replicate c c0 ++ List.replicate d (1-c0) ++
      List.replicate e c0 ++ List.replicate f (1-c0) ++
      List.replicate g c0 ++ List.replicate h (1-c0) ++
      List.replicate i c0 ++ List.replicate j (1-c0))

abbrev CutTag12 (c0 : Fin 2) (a b c d e f g h i j k l : ℕ) : Prop :=
  Even (a+c+e+g+i+k) → Even (b+d+f+h+j+l) →
    TaggedSS (List.replicate a c0 ++ List.replicate b (1-c0) ++
      List.replicate c c0 ++ List.replicate d (1-c0) ++
      List.replicate e c0 ++ List.replicate f (1-c0) ++
      List.replicate g c0 ++ List.replicate h (1-c0) ++
      List.replicate i c0 ++ List.replicate j (1-c0) ++
      List.replicate k c0 ++ List.replicate l (1-c0))

abbrev CutTag14 (c0 : Fin 2) (a b c d e f g h i j k l m n : ℕ) : Prop :=
  Even (a+c+e+g+i+k+m) → Even (b+d+f+h+j+l+n) →
    TaggedSS (List.replicate a c0 ++ List.replicate b (1-c0) ++
      List.replicate c c0 ++ List.replicate d (1-c0) ++
      List.replicate e c0 ++ List.replicate f (1-c0) ++
      List.replicate g c0 ++ List.replicate h (1-c0) ++
      List.replicate i c0 ++ List.replicate j (1-c0) ++
      List.replicate k c0 ++ List.replicate l (1-c0) ++
      List.replicate m c0 ++ List.replicate n (1-c0))

end ShufTen

namespace ShufTen.S12

/-- Six source slots and two distinguished labels for pieces of the split slot. -/
def val (xs : List ℕ) (p q i : ℕ) : ℕ :=
  if i = 6 then p else if i = 7 then q else xs[i]?.getD 0

end ShufTen.S12

namespace ShufTen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27307b8991a8e4a7daa16e68b6c65434e33a5562/reductions/shuffle-square-two-cuts.R1.H2.R1.H2.R1.lean#L21-L106
-- Credit: @justinehler for the colour exchange and reversal lemmas used here.


def twelve (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℕ) : List (Fin 2) :=
  List.replicate a0 0 ++ List.replicate b0 1 ++
  List.replicate a1 0 ++ List.replicate b1 1 ++
  List.replicate a2 0 ++ List.replicate b2 1 ++
  List.replicate a3 0 ++ List.replicate b3 1 ++
  List.replicate a4 0 ++ List.replicate b4 1 ++
  List.replicate a5 0 ++ List.replicate b5 1

/-- Reversing and exchanging colours simultaneously preserves the normal form. -/
lemma twelve_reverse_flip {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℕ}
    (h : CutSS (twelve b5 a5 b4 a4 b3 a3 b2 a2 b1 a1 b0 a0)) :
    CutSS (twelve a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5) := by
  apply cutSS_reverse
  apply cutSS_map_flip
  simpa only [twelve,List.reverse_append,List.reverse_replicate,List.map_append,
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

private lemma slots_expand {w : List (Fin 2)} (h : slots 0 12 w) :
    ∃ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℕ,
      w = twelve a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 := by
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
  obtain ⟨a5,u5,rfl,h⟩ := h
  obtain ⟨b5,v5,rfl,h⟩ := h
  change v5 = [] at h
  refine ⟨a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,?_⟩
  simp only [twelve,h,List.append_nil,List.append_assoc,fin2_sub_zero,fin2_sub_one]

/-- The alternating twelve-slot problem. Each slot may have length zero. -/
def UpToTwelve : Prop :=
  ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℕ,
    Even (a0+a1+a2+a3+a4+a5) → Even (b0+b1+b2+b3+b4+b5) →
    CutSS (twelve a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5)

/-- The normalized theorem implies the unrestricted result through twelve runs,
including the empty word, without bounds on the counts of either colour. -/
theorem at_most_twelve (solve : UpToTwelve) (w : List (Fin 2)) (even : ∀ d, Even (w.count d))
    (runs : ∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) : CutSS w := by
  have norm {v : List (Fin 2)} (alt : slots 0 12 v)
      (ev : ∀ d, Even (v.count d)) : CutSS v := by
    obtain ⟨a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,rfl⟩ := slots_expand alt
    refine solve a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 ?_ ?_
    · simpa [twelve,List.count_replicate,Nat.add_assoc] using ev 0
    · simpa [twelve,List.count_replicate,Nat.add_assoc] using ev 1
  obtain ⟨rs,le,rfl,mono⟩ := runs
  obtain ⟨d,h⟩ := slots_of_blocks rs 12 le mono
  fin_cases d
  · exact norm h even
  · apply cutSS_map_flip
    apply norm (slots_flip h)
    intro c
    rw [count_map_flip]
    exact even (1-c)

end ShufTen

namespace ShufTen
namespace Labels

/-- Labels 0 through 5 are original run lengths of the indicated colour.
Labels 6 and 7 are the two parts chosen by the cut on that colour. -/
abbrev Code := List (Fin 2 × List ℕ)

def input : Code :=
  [(0,[0]),(1,[0]),(0,[1]),(1,[1]),(0,[2]),(1,[2]),
   (0,[3]),(1,[3]),(0,[4]),(1,[4]),(0,[5]),(1,[5])]

variable (E : Fin 2 → ℕ → ℕ)

def val (z : Fin 2 × List ℕ) := (z.2.map (E z.1)).sum

def word (xs : Code) := evalRuns (xs.map fun z => (z.1,val E z))

lemma append (xs ys : Code) : word E (xs ++ ys) = word E xs ++ word E ys := by
  simp only [word,List.map_append,evalRuns_append]

def slot (xs : Code) (i : ℕ) := xs[i]?.getD (0,[])

def cut (xs : Code) (i : ℕ) : Code × Code :=
  (xs.take i ++ [((slot xs i).1,[6])], ((slot xs i).1,[7]) :: xs.drop (i+1))

def Split (xs : Code) (i : ℕ) : Prop :=
  E (slot xs i).1 6 + E (slot xs i).1 7 = val E (slot xs i)

lemma cut_eq (xs : Code) (i : ℕ) (h : Split E xs i) :
    word E xs = word E (cut xs i).1 ++ word E (cut xs i).2 := by
  induction xs generalizing i with
  | nil =>
    change E 0 6+E 0 7=0 at h
    simp [cut,word,val,slot,evalRuns,show E 0 6=0 by omega,show E 0 7=0 by omega]
  | cons z xs ih =>
    cases i with
    | zero =>
      change E z.1 6+E z.1 7=val E z at h
      change List.replicate (val E z) z.1 ++ word E xs =
        (List.replicate (E z.1 6) z.1 ++ []) ++ (List.replicate (E z.1 7) z.1 ++ word E xs)
      rw [← h,List.replicate_add,List.append_nil,List.append_assoc]
    | succ i =>
      change List.replicate (val E z) z.1 ++ word E xs =
        (List.replicate (val E z) z.1 ++ word E (cut xs i).1) ++ word E (cut xs i).2
      rw [ih i h,List.append_assoc]

def join (z : Fin 2 × List ℕ) : Code → Code
  | [] => [z]
  | x::xs => if z.1=x.1 then (z.1,z.2++x.2)::xs else z::x::xs

def collapse : Code → Code
  | [] => []
  | z::xs => join z (collapse xs)

lemma collapse_eq (xs : Code) : word E (collapse xs) = word E xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change word E (join z (collapse xs)) = List.replicate (val E z) z.1 ++ word E xs
    rw [← ih]
    cases collapse xs with
    | nil => rfl
    | cons x ys =>
      by_cases e : z.1=x.1
      · rw [join,if_pos e]
        simp only [word,val,List.map_cons,List.map_append,List.sum_append,evalRuns,List.flatMap_cons,List.replicate_add,List.append_assoc,e]
      · simp [join,e,word,evalRuns]

def pad (s : ℕ) (xs : Code) : Code :=
  match s with
  | 0 => xs
  | 1 => (0,[])::xs
  | 2 => (1,[])::xs
  | 3 => xs ++ [(0,[])]
  | _ => xs ++ [(1,[])]

lemma pad_eq (s : ℕ) (xs : Code) : word E (pad s xs) = word E xs := by
  rcases s with _|_|_|_|s <;> simp [pad,word,val,evalRuns]

def perm (k : ℕ) (a b c : Code) : Code :=
  match k with
  | 0 => b ++ a ++ c
  | 1 => a ++ c ++ b
  | _ => c ++ b ++ a

/-- s%3 chooses BAC, ACB or CBA. The quotient selects empty padding.
The first split is at slot i. The second is j slots further on. -/
def move (s i j : ℕ) : Code :=
  let ab := cut input i
  let bc := cut ab.2 j
  pad (s/3) (collapse (perm (s%3) ab.1 bc.1 bc.2))

lemma route (s i j : ℕ) (hp : Split E input i) (hu : Split E (cut input i).2 j)
    (tag : TaggedSS (word E (move s i j))) : CutSS (word E input) := by
  let ab := cut input i
  let bc := cut ab.2 j
  refine ⟨word E ab.1,word E bc.1,word E bc.2,?_,?_⟩
  · rw [List.append_assoc,cut_eq E input i hp]
    exact congrArg (word E ab.1 ++ ·) (cut_eq E ab.2 j hu)
  · change TaggedSS (word E (pad (s/3) (collapse (perm (s%3) ab.1 bc.1 bc.2)))) at tag
    rw [pad_eq,collapse_eq] at tag
    generalize s%3=k at tag
    rcases k with _|_|k
    · exact Or.inl (by simpa only [perm,append] using tag)
    · exact Or.inr (Or.inl (by simpa only [perm,append] using tag))
    · exact Or.inr (Or.inr (by simpa only [perm,append] using tag))

lemma normalized : word E input =
    twelve (E 0 0) (E 1 0) (E 0 1) (E 1 1) (E 0 2) (E 1 2)
      (E 0 3) (E 1 3) (E 0 4) (E 1 4) (E 0 5) (E 1 5) := by
  simp [word,val,input,evalRuns,List.append_assoc,twelve]

lemma counts (s i j : ℕ) (hp : Split E input i) (hu : Split E (cut input i).2 j)
    (d : Fin 2) : (word E (move s i j)).count d = (word E input).count d := by
  let ab := cut input i
  let bc := cut ab.2 j
  have h : word E input = word E ab.1 ++ word E bc.1 ++ word E bc.2 := by
    rw [List.append_assoc,cut_eq E input i hp]
    exact congrArg (word E ab.1 ++ ·) (cut_eq E ab.2 j hu)
  change (word E (pad (s/3) (collapse (perm (s%3) ab.1 bc.1 bc.2)))).count d = _
  rw [pad_eq,collapse_eq,h]
  generalize s%3=k
  rcases k with _|_|k <;> simp only [perm,append,List.count_append] <;> omega

def valid (i j r t : ℕ) : Bool :=
  let x := slot input i
  let y := slot (cut input i).2 j
  decide (r < 6 ∧ t < 6) &&
    ((x == (0,[r]) && y == (1,[t])) || (x == (1,[t]) && y == (0,[r])))

lemma checked (s i j r t : ℕ) (hv : valid i j r t)
    (hp : E 0 6+E 0 7=E 0 r) (hu : E 1 6+E 1 7=E 1 t)
    (even : ∀ d, Even ((word E input).count d))
    (tag : (∀ d, Even ((word E (move s i j)).count d)) → TaggedSS (word E (move s i j))) :
    CutSS (word E input) := by
  have hs : Split E input i ∧ Split E (cut input i).2 j := by
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hv
    unfold Split
    rcases hv.2 with ⟨h,k⟩|⟨h,k⟩
    · rw [h,k]
      exact ⟨hp,hu⟩
    · rw [h,k]
      exact ⟨hu,hp⟩
  apply route E s i j hs.1 hs.2
  apply tag
  intro d
  rw [counts E s i j hs.1 hs.2]
  exact even d

end Labels
end ShufTen

namespace ShufTen
namespace Labels

def eval (xs ys : List ℕ) (p q u v : ℕ) (d : Fin 2) :=
  if d=0 then S12.val xs p q else S12.val ys u v

lemma solve {a b c d e f g h i j k l : ℕ} (s x y r t p q u v : ℕ) (hv : valid x y r t)
    (ha : Even (a+c+e+g+i+k)) (hb : Even (b+d+f+h+j+l))
    (hp : p+q=[a,c,e,g,i,k][r]?.getD 0) (hu : u+v=[b,d,f,h,j,l][t]?.getD 0)
    (tag : let E := eval [a,c,e,g,i,k] [b,d,f,h,j,l] p q u v
           (∀ z, Even ((word E (move s x y)).count z)) → TaggedSS (word E (move s x y))) :
    CutSS (twelve a b c d e f g h i j k l) := by
  let E := eval [a,c,e,g,i,k] [b,d,f,h,j,l] p q u v
  have bounded : r<6 ∧ t<6 := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv.1
  have h0 : E 0 6+E 0 7=E 0 r := by
    simpa [E,eval,S12.val,show r≠6 by omega,show r≠7 by omega] using hp
  have h1 : E 1 6+E 1 7=E 1 t := by
    simpa [E,eval,S12.val,show t≠6 by omega,show t≠7 by omega] using hu
  have eq : word E input = twelve a b c d e f g h i j k l := normalized E
  rw [← eq]
  refine checked E s x y r t hv h0 h1 ?_ tag
  intro z
  rw [eq]
  fin_cases z
  · simpa [twelve,List.count_replicate,Nat.add_assoc] using ha
  · simpa [twelve,List.count_replicate,Nat.add_assoc] using hb

end Labels
end ShufTen

namespace ShufTen
namespace Tiling

/-- Instantiate symbolic positions in a schedule. The interior pairs in
a twist have the opposite orientation. -/
def mapPair (F G : ℕ → ℕ) : Tiling → Tiling
  | .done x y => .done (F x) (G y)
  | .pair x y r => .pair (F x) (G y) (mapPair F G r)
  | .twist x ts z r => .twist (F x) (ts.map fun p => (G p.1,F p.2)) (G z) (mapPair F G r)

private lemma counts_pairs {f g : Fin 2} (h : f ≠ g) (ts : List (ℕ × ℕ)) (w : List (Fin 2)) :
    (playPairs f g ts w).count f = w.count f + (ts.map Prod.fst).sum ∧
    (playPairs f g ts w).count g = w.count g + (ts.map Prod.snd).sum := by
  induction ts generalizing w with
  | nil => simp [playPairs]
  | cons p ts ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨a,b⟩ := ih (w ++ List.replicate x f ++ List.replicate y g)
    simp [playPairs,-List.append_assoc,a,b,List.count_replicate,h,h.symm,Nat.add_assoc]

private lemma counts_play {f g : Fin 2} (h : f ≠ g) (r : Tiling) (w : List (Fin 2)) :
    (r.play f g w).count f = w.count f + r.sides.1.sum ∧
    (r.play f g w).count g = w.count g + r.sides.2.sum := by
  induction r generalizing w with
  | done x y => simp [play,sides,List.count_replicate,h,h.symm]
  | pair x y r ih =>
    obtain ⟨a,b⟩ := ih (w ++ List.replicate x f ++ List.replicate y g)
    simp [play,sides,-List.append_assoc,a,b,List.count_replicate,h,h.symm,Nat.add_assoc]
  | twist x ts z r ih =>
    obtain ⟨a,b⟩ := ih (playPairs g f ts (w ++ List.replicate x f) ++ List.replicate z g)
    obtain ⟨c,d⟩ := counts_pairs h.symm ts (w ++ List.replicate x f)
    simp [play,sides,a,b,c,d,List.count_replicate,h,h.symm,Nat.add_assoc]

lemma counts_word {f g : Fin 2} (h : f ≠ g) (r : Tiling) (x y : ℕ) :
    (r.word f g x y).count f = tally (x :: r.sides.1) ∧
    (r.word f g x y).count g = tally (y :: r.sides.2) := by
  simpa [word,tally_eq,List.count_replicate,h,h.symm] using
    counts_play h r (List.replicate x f ++ List.replicate y g)

end Tiling

namespace Labels

def token (D : Code) (d : Fin 2) (i : ℕ) := (d,(slot D i).2)

def block (D : Code) (E : Fin 2 → ℕ → ℕ) (d : Fin 2) (i : ℕ) :=
  ((slot D i).2.map (E d)).sum

def entries (D : Code) (f g : Fin 2) : Tiling → Code
  | .done x y => [token D f x,token D g y]
  | .pair x y r => token D f x :: token D g y :: entries D f g r
  | .twist x ts z r => token D f x ::
      ((ts.flatMap fun p => [token D g p.1,token D f p.2]) ++ token D g z :: entries D f g r)

def layout (D : Code) (f : Fin 2) (r : Tiling) : Bool :=
  D == (token D f 0 :: token D (1-f) 1 :: entries D f (1-f) r)

variable (D : Code) (E : Fin 2 → ℕ → ℕ) (f g : Fin 2)

private lemma enter (i : ℕ) (xs : Code) :
    word E (token D f i :: xs) = List.replicate (block D E f i) f ++ word E xs := rfl

private lemma pairs_word (ts : List (ℕ × ℕ)) (w : List (Fin 2)) :
    Tiling.playPairs f g (ts.map fun p => (block D E f p.1,block D E g p.2)) w =
    w ++ word E (ts.flatMap fun p => [token D f p.1,token D g p.2]) := by
  induction ts generalizing w with
  | nil => exact (List.append_nil w).symm
  | cons p ts ih =>
    simp only [List.map_cons,Tiling.playPairs,ih,List.flatMap_cons,List.cons_append,
      List.nil_append,enter,List.append_assoc]

private lemma play_word (r : Tiling) (w : List (Fin 2)) :
    (r.mapPair (block D E f) (block D E g)).play f g w = w ++ word E (entries D f g r) := by
  induction r generalizing w with
  | done x y =>
    simp only [Tiling.mapPair,Tiling.play,entries,enter,List.append_assoc]
    change _ = _ ++ (_ ++ (_ ++ []))
    rw [List.append_nil]
  | pair x y r ih =>
    simp only [Tiling.mapPair,Tiling.play,ih,entries,enter,List.append_assoc]
  | twist x ts z r ih =>
    simp only [Tiling.mapPair,Tiling.play,ih,pairs_word,entries,enter,append,List.append_assoc]

private lemma layout_word (r : Tiling) (shape : layout D f r = true) :
    word E D = (r.mapPair (block D E f) (block D E (1-f))).word
      f (1-f) (block D E f 0) (block D E (1-f) 1) := by
  have h : D = token D f 0 :: token D (1-f) 1 :: entries D f (1-f) r :=
    beq_iff_eq.mp shape
  exact (congrArg (word E) h).trans (by
    simp only [Tiling.word,play_word,enter,List.append_assoc])

lemma assemble (D : Code) (f : Fin 2) (r : Tiling) (E : Fin 2 → ℕ → ℕ)
    (shape : layout D f r = true) (he : ∀ z, Even ((word E D).count z))
    (tag : let F := fun i => ((slot D i).2.map (E f)).sum
           let G := fun i => ((slot D i).2.map (E (1-f))).sum
           let s := r.mapPair F G
           Even (Tiling.tally (F 0 :: s.sides.1)) → Even (Tiling.tally (G 1 :: s.sides.2)) →
             TaggedSS (s.word f (1-f) (F 0) (G 1))) : TaggedSS (word E D) := by
  rw [layout_word D E f r shape] at he ⊢
  obtain ⟨a,b⟩ := Tiling.counts_word (fin2_other_ne f).symm
    (r.mapPair (block D E f) (block D E (1-f))) (block D E f 0) (block D E (1-f) 1)
  exact tag (a ▸ he f) (b ▸ he (1-f))

end Labels
end ShufTen

namespace ShufTen.Tiling

/-- Lists of comparisons, with positions on the left and right respectively. -/
abbrev Cl := List (List ℕ × List ℕ)

/-- A nonempty chain of inside pairs contributes an extra comparison
in each colour. An empty one contributes no comparison. -/
def inside : List (ℕ × ℕ) → List ℕ → List ℕ → Cl
  | [], _, _ => []
  | _::_, l, r => [(l,r)]

def rowsX : Tiling → Cl
  | .done _ _ => []
  | .pair _ _ r => rowsX r
  | .twist x ts _ r =>
    (r.forms.1,x :: (ts.map Prod.snd ++ r.forms.2)) ::
      (inside ts (ts.map Prod.snd ++ r.forms.2) r.forms.1 ++ rowsX r)

def rowsY : Tiling → List ℕ → List ℕ → Cl
  | .done _ y, u, v => [(u,v ++ [y])]
  | .pair _ y r, u, v => rowsY r (u ++ [y]) v
  | .twist _ ts z r, u, v =>
    (u,v ++ ts.map Prod.fst ++ [z]) ::
      (inside ts (v ++ ts.map Prod.fst) u ++ rowsY r (v ++ ts.map Prod.fst ++ [z]) u)

def rowX (r : Tiling) : Cl := (r.forms.1,0 :: r.forms.2) :: rowsX r
def rowY (r : Tiling) : Cl := rowsY r [1] []

private lemma map_forms (r : Tiling) (F G : ℕ → ℕ) :
    (r.mapPair F G).forms = (r.forms.1.map F,r.forms.2.map F) := by
  induction r with
  | done x y => rfl
  | pair x y r ih => simp [mapPair,forms,ih]
  | twist x ts z r ih => simp [mapPair,forms,ih,Function.comp_def]

def Holds (F : ℕ → ℕ) (L : Cl) : Prop :=
  ∀ z ∈ L, (z.1.map F).sum ≤ (z.2.map F).sum

private lemma holds_cons (F : ℕ → ℕ) (z : List ℕ × List ℕ) (L : Cl) :
    Holds F (z :: L) ↔ (z.1.map F).sum ≤ (z.2.map F).sum ∧ Holds F L := by
  simp [Holds]

private lemma holds_append (F : ℕ → ℕ) (L M : Cl) :
    Holds F (L ++ M) ↔ Holds F L ∧ Holds F M := by
  simp [Holds,or_imp,forall_and]

private lemma map_guards (r : Tiling) (F G : ℕ → ℕ) (u v : List ℕ)
    (hx : Holds F (rowsX r)) (hy : Holds G (rowsY r u v)) :
    (r.mapPair F G).guards (u.map G) (v.map G) := by
  induction r generalizing u v with
  | done x y =>
    rw [rowsY,holds_cons] at hy
    simpa [mapPair,guards,tally_eq] using hy.1
  | pair x y r ih =>
    simpa [mapPair,guards] using ih (u ++ [y]) v hx hy
  | twist x ts z r ih =>
    rw [rowsX,holds_cons,holds_append] at hx
    rw [rowsY,holds_cons,holds_append] at hy
    obtain ⟨xa,xb,xr⟩ := hx
    obtain ⟨ya,yb,yr⟩ := hy
    rw [mapPair,guards]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [tally_eq,map_forms,Function.comp_def] using xa
    · simpa [tally_eq,Function.comp_def] using ya
    · cases ts with
      | nil => exact True.intro
      | cons t ts =>
        rw [inside,holds_cons] at xb yb
        simpa [inner,tally_eq,map_forms,Function.comp_def] using And.intro xb.1 yb.1
    · simpa [Function.comp_def] using ih (v ++ ts.map Prod.fst ++ [z]) u xr yr

theorem fromRows (r : Tiling) (f g : Fin 2) (F G : ℕ → ℕ)
    (he : Even (tally (F 0 :: (r.mapPair F G).sides.1)))
    (ho : Even (tally (G 1 :: (r.mapPair F G).sides.2)))
    (hx : ∀ z ∈ r.rowX, (z.1.map F).sum ≤ (z.2.map F).sum)
    (hy : ∀ z ∈ r.rowY, (z.1.map G).sum ≤ (z.2.map G).sum) :
    TaggedSS ((r.mapPair F G).word f g (F 0) (G 1)) := by
  have h : Holds F r.rowX := hx
  rw [rowX,holds_cons] at h
  apply schedule _ _ _ _ _ he ho
  · simpa [map_forms,tally_eq] using h.1
  · exact map_guards r F G [1] [] h.2 hy

end ShufTen.Tiling

namespace ShufTen.S12

structure Pick where
  s : ℕ
  i : ℕ
  j : ℕ
  r : ℕ
  t : ℕ
  f : Fin 2
  R : Tiling

/-- The x and y positions of the consecutive pairs between two swaps. -/
def interval : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, k => (k,k+1) :: interval n (k+2)

/-- One bit per instruction, low bit first. A zero reads a pair.
A one opens a twist, ending at the next one. The last instruction
is implicit. If there is no second one, the closing swap comes last.
The outer recursion has a fixed bound of five pairs. -/
def tiles : ℕ → ℕ → ℕ → ℕ → Tiling
  | 0, _, k, _ => .done k (k+1)
  | n+1, stop, k, m =>
    if stop ≤ k then .done k (k+1)
    else if m%2=0 then .pair k (k+1) (tiles n stop (k+2) (m >>> 1))
    else
      let a := if m.testBit 1 then 0 else if m.testBit 2 then 1 else
        if m.testBit 3 then 2 else if m.testBit 4 then 3 else (stop-k-2)/2
      let z := k+1+2*a
      .twist k (interval a (k+1)) z (tiles n stop (z+1) (m >>> (2+a)))

/-- The units in base five choose the piece order and which end to pad.
The next two base-six digits choose the two split slots by colour. -/
def decode (u : ℕ) : Pick :=
  let k := u%5
  let r := (u/5)%6
  let t := (u/30)%6
  let y := t < r
  let i := if y then 2*t+1 else 2*r
  let j := if y then 2*r-i else 2*t+1-i
  let s := if k=0 then (if y then 9 else 0)
           else if k=1 then (if y then 13 else 1)
           else if k=2 then 2 else if k=3 then 3 else 7
  let f : Fin 2 := if k=0 then (if y then 1 else 0)
           else if k=2 then (if y then 0 else 1)
           else if k=4 then 1 else 0
  let stop := if k=2 ∧ y then 10 else 12
  ⟨s,i,j,r,t,f,tiles 5 stop 2 (u/180)⟩

end ShufTen.S12

namespace ShufTen.S12

variable {xs : List ℕ}

lemma six (h : xs.length = 6) : ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

/-- Coefficients of a signed sum in one colour. -/
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

namespace Row

def dot (r : Row) (x : List ℕ) : ℤ :=
  r.a * ↑(x[0]?.getD 0 : ℕ) + r.b * ↑(x[1]?.getD 0 : ℕ) + r.c * ↑(x[2]?.getD 0 : ℕ) +
  r.d * ↑(x[3]?.getD 0 : ℕ) + r.e * ↑(x[4]?.getD 0 : ℕ) + r.f * ↑(x[5]?.getD 0 : ℕ)

def zero : Row := ⟨0,0,0,0,0,0⟩
def plus (x y : Row) : Row :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩
def times (s : ℤ) (r : Row) : Row :=
  ⟨s*r.a,s*r.b,s*r.c,s*r.d,s*r.e,s*r.f⟩
def le (x y : Row) : Bool :=
  decide (x.a ≤ y.a) && decide (x.b ≤ y.b) && decide (x.c ≤ y.c) &&
  decide (x.d ≤ y.d) && decide (x.e ≤ y.e) && decide (x.f ≤ y.f)

lemma dot_zero : zero.dot xs = 0 := by simp [zero,dot]
lemma dot_plus (x y : Row) : (x.plus y).dot xs = x.dot xs + y.dot xs := by
  simp only [plus,dot,add_mul]
  omega
lemma dot_times (s : ℤ) (x : Row) : (x.times s).dot xs = s*x.dot xs := by
  simp only [times,dot,mul_add,mul_assoc]

lemma dot_le {x y : Row} (h : x.le y = true) : x.dot xs ≤ y.dot xs := by
  simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  unfold dot
  gcongr

def atom : ℕ → Row
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩
  | 5 => ⟨0,0,0,0,0,1⟩
  | _ => zero

lemma dot_atom (len : xs.length = 6) (i : ℕ) :
    (atom i).dot xs = (↑(xs[i]?.getD 0 : ℕ) : ℤ) := by
  by_cases hi : i < 6
  · interval_cases i <;> simp [atom,dot]
  have h : xs.length ≤ i := by omega
  rw [List.getElem?_eq_none h]
  obtain ⟨n,rfl⟩ : ∃ n, i = n+6 := ⟨i-6,by omega⟩
  exact dot_zero

def bit (m : ℕ) : ℤ := if m.testBit 0 then 1 else 0
def bits (m : ℕ) : Row :=
  let n := m >>> 1
  let p := n >>> 1
  let q := p >>> 1
  let r := q >>> 1
  ⟨bit m,bit n,bit p,bit q,bit r,bit (r >>> 1)⟩

lemma bit_mul (m x : ℕ) : bit m * x = (↑(if m.testBit 0 then x else 0) : ℤ) := by
  unfold bit
  split <;> simp

lemma dot_bits (len : xs.length = 6) (m : ℕ) :
    (bits m).dot xs = pickSum xs m := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six len
  simp [bits,dot,pickSum,bit_mul,add_assoc]

def code (v : ℕ) : Row :=
  (bits (v%64)).plus ((bits ((v >>> 6)%64)).times (-1))

lemma dot_code {v : ℕ} (len : xs.length = 6) (h : FitsSign xs v) :
    0 ≤ (code v).dot xs := by
  rw [code,dot_plus,dot_times,dot_bits len,dot_bits len]
  unfold FitsSign at h
  omega

def factor (r : Row) : ℕ :=
  (min r.a (min r.b (min r.c (min r.d (min r.e r.f))))).natAbs

def covers (A : List ℕ) (r : Row) : Bool :=
  zero.le r || A.any fun v => ((code v).times r.factor).le r

lemma dot_covers {A : List ℕ} {r : Row} (len : xs.length = 6) (ha : FitsAll xs A)
    (h : covers A r = true) : 0 ≤ r.dot xs := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · simpa only [dot_zero] using dot_le (xs := xs) h
  obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp h
  apply le_trans _ (dot_le hh)
  rw [dot_times]
  exact mul_nonneg (Int.natCast_nonneg _) (dot_code len (ha v hv))

def odd (r : Row) : Bool :=
  r.a.natAbs == 1 && r.b.natAbs == 1 && r.c.natAbs == 1 &&
  r.d.natAbs == 1 && r.e.natAbs == 1 && r.f.natAbs == 1

lemma parity {r : Row} (len : xs.length = 6) (ev : Even xs.sum) (h : r.odd = true) :
    r.dot xs % 2 = 0 := by
  have aux (z : ℤ) (x : ℕ) (hz : z.natAbs = 1) : z*x % 2 = x % (2:ℤ) := by
    have : z=1 ∨ z= -1 := by omega
    rcases this with rfl|rfl <;> simp
  simp only [odd,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six len
  obtain ⟨k,hk⟩ := ev
  simp only [List.sum_cons,List.sum_nil] at hk
  have a0 := aux _ a ha
  have b0 := aux _ b hb
  have c0 := aux _ c hc
  have d0 := aux _ d hd
  have e0 := aux _ e he
  have f0 := aux _ f hf
  change (r.a*a+r.b*b+r.c*c+r.d*d+r.e*e+r.f*f)%2=0
  omega

end Row
end ShufTen.S12

namespace ShufTen.S12

/-- The inequality is k times the first piece plus the signed sum, at least zero. -/
structure Form where
  k : ℤ
  r : Row

namespace Form

variable {xs A : List ℕ} {f g : Form} {fs : List Form}

def low : Form := ⟨1, Row.zero⟩
def high (i : ℕ) : Form := ⟨-1,Row.atom i⟩

def holds (xs : List ℕ) (t : ℤ) (f : Form) : Prop :=
  0 ≤ f.k * t + f.r.dot xs

def need (xs : List ℕ) (f : Form) : ℤ := -(f.r.dot xs / f.k)

def pair (A : List ℕ) (f g : Form) : Bool :=
  (f.k == 1 || g.k == -1 || f.r.odd || g.r.odd) &&
    Row.covers A ((f.r.times (-g.k)).plus (g.r.times f.k))

def good (A : List ℕ) (fs : List Form) (f : Form) : Bool :=
  if f.k == 0 then Row.covers A f.r
  else if 0 < f.k then
    (f.k == 1 || f.k == 2) && fs.all fun g => if g.k < 0 then pair A f g else true
  else f.k == -1 || f.k == -2

def check (A : List ℕ) (fs : List Form) : Bool :=
  fs.all (good A fs)

lemma pos (h : good A fs f = true) (hpos : 0 < f.k) :
    (f.k = 1 ∨ f.k = 2) ∧ ∀ g ∈ fs, g.k < 0 → pair A f g = true := by
  simp only [good,show (f.k == 0) = false by simp; omega,hpos,
    Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,fun g hg hn => by simpa [hn] using h.2 g hg⟩

lemma neg (h : good A fs f = true) (hneg : f.k < 0) :
    f.k = -1 ∨ f.k = -2 := by
  have a : f.k ≠ 0 := by omega
  have b : ¬ 0 < f.k := by omega
  simpa [good,a,b] using h

lemma fixed (len : xs.length = 6) (ha : FitsAll xs A) (h : good A fs f = true)
    (hz : f.k = 0) (t : ℤ) : holds xs t f := by
  have hc : Row.covers A f.r = true := by simpa [good,hz] using h
  simpa [holds,hz] using Row.dot_covers len ha hc

lemma upper (len : xs.length = 6) (ev : Even xs.sum) (ha : FitsAll xs A)
    (hf : f.k = 1 ∨ f.k = 2) (hg : g.k = -1 ∨ g.k = -2)
    (h : pair A f g = true) : holds xs (need xs f) g := by
  obtain ⟨par,proj⟩ := Bool.and_eq_true_iff.mp h
  have step := Row.dot_covers len ha proj
  rw [Row.dot_plus,Row.dot_times,Row.dot_times] at step
  simp only [Bool.or_eq_true,beq_iff_eq] at par
  have hor : f.k = 1 ∨ g.k = -1 ∨ f.r.dot xs % 2 = 0 ∨ g.r.dot xs % 2 = 0 := by
    rcases par with ((h|h)|h)|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (Row.parity len ev h)))
    · exact .inr (.inr (.inr (Row.parity len ev h)))
  unfold holds need
  rcases hf with hf|hf <;> rcases hg with hg|hg <;> rw [hf,hg] at step ⊢ <;> omega

/-- Intersect the integer intervals by choosing a greatest lower endpoint.
The zero lower bound ensures that the maximum exists. -/
theorem realize (len : xs.length = 6) (ev : Even xs.sum) (ha : FitsAll xs A)
    (hz : low ∈ fs) (ok : check A fs = true) :
    ∃ t : ℤ, ∀ f ∈ fs, holds xs t f := by
  classical
  have allgood : ∀ f ∈ fs, good A fs f = true := List.all_eq_true.mp ok
  let S := fs.toFinset.filter fun f => 0 < f.k
  have ne : S.Nonempty := ⟨low, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz,by decide⟩⟩
  obtain ⟨f,hf,hm⟩ := S.exists_max_image (need xs) ne
  obtain ⟨hmem,hk⟩ := Finset.mem_filter.mp hf
  obtain ⟨hp,hu⟩ := pos (allgood f (List.mem_toFinset.mp hmem)) hk
  refine ⟨need xs f,?_⟩
  intro g hg
  rcases lt_trichotomy g.k 0 with hn|hn|hn
  · exact upper len ev ha hp (neg (allgood g hg) hn) (hu g hg hn)
  · exact fixed len ha (allgood g hg) hn _
  have cmp := hm g (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg,hn⟩)
  unfold holds
  unfold need at cmp
  rcases (pos (allgood g hg) hn).1 with h|h <;> rw [h] at cmp ⊢ <;> unfold need <;> omega

end Form
end ShufTen.S12

namespace ShufTen.S12.Form

variable {xs : List ℕ} {i p q : ℕ}

def add (f g : Form) : Form := ⟨f.k+g.k,f.r.plus g.r⟩
def sub (f g : Form) : Form := ⟨f.k-g.k,f.r.plus (g.r.times (-1))⟩
def atVal (xs : List ℕ) (t : ℤ) (f : Form) : ℤ := f.k*t + f.r.dot xs

lemma add_at (f g : Form) (x : List ℕ) (t : ℤ) :
    atVal x t (add f g) = atVal x t f + atVal x t g := by
  simp only [add,atVal,add_mul,Row.dot_plus]
  omega

lemma sub_at (f g : Form) (x : List ℕ) (t : ℤ) :
    atVal x t (sub f g) = atVal x t f - atVal x t g := by
  simp only [sub,atVal,sub_mul,Row.dot_plus,Row.dot_times]
  omega

def label (i k : ℕ) : Form :=
  if k = 6 then low else if k = 7 then high i else ⟨0,Row.atom k⟩

lemma label_at (len : xs.length = 6) (eq : p+q = xs[i]?.getD 0) (k : ℕ) :
    atVal xs p (label i k) = ↑(val xs p q k) := by
  unfold label val
  split_ifs <;> simp [low,high,atVal,Row.dot_zero,Row.dot_atom len]
  omega

def sum (i : ℕ) : List ℕ → Form
  | [] => ⟨0,Row.zero⟩
  | k::ks => add (label i k) (sum i ks)

lemma sum_at (len : xs.length = 6) (eq : p+q = xs[i]?.getD 0) (ks : List ℕ) :
    atVal xs p (sum i ks) = ↑(ks.map (val xs p q)).sum := by
  induction ks with
  | nil => simp [sum,atVal,Row.dot_zero]
  | cons k ks ih =>
    rw [sum,add_at,label_at len eq,ih]
    simp

def part (D : Labels.Code) (i : ℕ) : List ℕ → Form
  | [] => ⟨0,Row.zero⟩
  | k::ks => add (sum i (Labels.slot D k).2) (part D i ks)

def size (D : Labels.Code) (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Labels.slot D k).2.map V).sum

lemma part_at (len : xs.length = 6) (eq : p+q = xs[i]?.getD 0)
    (D : Labels.Code) (ks : List ℕ) :
    atVal xs p (part D i ks) = ↑(ks.map (size D (val xs p q))).sum := by
  induction ks with
  | nil => simp [part,atVal,Row.dot_zero]
  | cons k ks ih =>
    rw [part,add_at,sum_at len eq,ih]
    simp [size]

def one (D : Labels.Code) (i : ℕ) (z : List ℕ × List ℕ) : Form :=
  sub (part D i z.2) (part D i z.1)

def verify (D : Labels.Code) (i : ℕ) (L : Tiling.Cl) (A : List ℕ) : Bool :=
  check A (low :: high i :: L.map (one D i))

/-- Project the first piece of the marked run out of the guards in one colour. -/
theorem splitSlot (D : Labels.Code) (i : ℕ) (L : Tiling.Cl) (A : List ℕ)
    (len : xs.length = 6) (ev : Even xs.sum) (ha : FitsAll xs A)
    (ok : verify D i L A = true) :
    ∃ p q, p+q = xs[i]?.getD 0 ∧ Tiling.Holds (size D (val xs p q)) L := by
  obtain ⟨t,ht⟩ := realize len ev ha List.mem_cons_self ok
  have lo := ht low List.mem_cons_self
  have hi := ht (high i) (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [low,high,holds,Row.dot_zero,Row.dot_atom len] at lo hi
  let p := t.toNat
  let q := xs[i]?.getD 0 - p
  have eq : p+q = xs[i]?.getD 0 := by dsimp [q,p]; omega
  refine ⟨p,q,eq,?_⟩
  intro z hz
  have bound := ht (one D i z)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hz)))
  change 0 ≤ atVal xs t (one D i z) at bound
  rw [show t = (p : ℤ) by unfold p; omega, one,sub_at,part_at len eq,part_at len eq] at bound
  omega

end ShufTen.S12.Form

namespace ShufTen
namespace S12

/-- Check the cuts, the alternating schedule and the projected guards.
The two projection problems use disjoint sets of lengths. -/
def approved (U V : List ℕ) (P : Pick) : Bool :=
  let D := Labels.move P.s P.i P.j
  Labels.valid P.i P.j P.r P.t && Labels.layout D P.f P.R &&
    Form.verify D P.r (if P.f=0 then P.R.rowX else P.R.rowY) U &&
    Form.verify D P.t (if P.f=0 then P.R.rowY else P.R.rowX) V

def verify (U V : List ℕ) (u : ℕ) : Bool := approved U V (decode u)

theorem sound (U V : List ℕ) (P : Pick) (ok : approved U V P = true)
    (a b c d e f g h i j k l : ℕ)
    (ha : Even (a+c+e+g+i+k)) (hb : Even (b+d+f+h+j+l))
    (hu : FitsAll [a,c,e,g,i,k] U) (hv : FitsAll [b,d,f,h,j,l] V) :
    CutSS (twelve a b c d e f g h i j k l) := by
  obtain ⟨s,x,y,r,t,z,R⟩ := P
  simp only [approved,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨cut,shape⟩,first⟩,second⟩ := ok
  have ea : Even [a,c,e,g,i,k].sum := by simpa [Nat.add_assoc] using ha
  have eb : Even [b,d,f,h,j,l].sum := by simpa [Nat.add_assoc] using hb
  obtain ⟨p,q,hp,hx⟩ := Form.splitSlot _ _ _ _ rfl ea hu first
  obtain ⟨u,v,hw,hy⟩ := Form.splitSlot _ _ _ _ rfl eb hv second
  refine Labels.solve s x y r t p q u v cut ha hb hp hw ?_
  let D := Labels.move s x y
  let E := Labels.eval [a,c,e,g,i,k] [b,d,f,h,j,l] p q u v
  change (∀ n, Even ((Labels.word E D).count n)) → TaggedSS (Labels.word E D)
  intro he
  apply Labels.assemble D z R E shape he
  dsimp only
  intro ex ey
  refine R.fromRows z (1-z) _ _ ex ey ?_ ?_
  · rcases fin2_eq_or_other 0 z with hz|hz <;> subst z
    · exact hx
    · exact hy
  · rcases fin2_eq_or_other 0 z with hz|hz <;> subst z
    · exact hy
    · exact hx

end S12

theorem mkU (U V : List ℕ) (u : ℕ) (ok : S12.verify U V u = true)
    (a b c d e f g h i j k l : ℕ)
    (ha : Even (a+c+e+g+i+k)) (hb : Even (b+d+f+h+j+l))
    (hu : FitsAll [a,c,e,g,i,k] U) (hv : FitsAll [b,d,f,h,j,l] V) :
    CutSS (twelve a b c d e f g h i j k l) :=
  S12.sound U V (S12.decode u) ok a b c d e f g h i j k l ha hb hu hv

end ShufTen

namespace ShufTen.Four

open List

/-- The false trace begins with an extra run, then agrees with the true trace. -/
def Stripe (w : List (Fin 2)) (d : Fin 2) (n : ℕ) (u : List (Fin 2)) : Prop :=
  ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
    (z.filter Prod.snd).map Prod.fst = u ∧
    (z.filter (fun p => !p.2)).map Prod.fst = replicate n d ++ u

variable {e d : Fin 2} {w u : List (Fin 2)} {m n : ℕ}

lemma Stripe.nil (e : Fin 2) : Stripe [] e 0 [] := ⟨[],rfl,rfl,rfl⟩

lemma Stripe.finish (h : Stripe w d 0 u) : TaggedSS w := by
  obtain ⟨z,hw,ht,hf⟩ := h
  exact ⟨z,hw,ht.trans hf.symm⟩

/-- A segment with n letters d and m letters e converts a debt of m copies
of e into a debt of n copies of d. The order inside the segment is arbitrary. -/
lemma Stripe.prepend (h : Stripe w e m u) (hd : d ≠ e) (v : List (Fin 2))
    (hn : v.count d = n) (hm : v.count e = m) :
    Stripe (v ++ w) d n (replicate m e ++ u) := by
  let tag : Fin 2 → Fin 2 × Bool := fun x => (x, x == e)
  have part (l : List (Fin 2)) :
      ((l.map tag).filter Prod.snd).map Prod.fst = replicate (l.count e) e ∧
      ((l.map tag).filter (fun p => !p.2)).map Prod.fst = replicate (l.count d) d := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih =>
      have alt : x = d ∨ x = e := by omega
      rcases alt with rfl|rfl <;> simp [tag,hd,Ne.symm hd,replicate_succ] at ih ⊢ <;>
        exact ih
  obtain ⟨z,hw,ht,hf⟩ := h
  obtain ⟨pt,pf⟩ := part v
  refine ⟨v.map tag ++ z, by simp [tag,Function.comp_def,hw], ?_, ?_⟩
  · rw [filter_append,map_append,pt,ht,hm]
  · rw [filter_append,map_append,pf,hf,hn]

/-- The lattice path of w passes through (x,y) in the two letter counts. -/
def Visits (e d : Fin 2) (w : List (Fin 2)) (x y : ℕ) : Prop :=
  ∃ v r, w = v ++ r ∧ v.count e = x ∧ v.count d = y

lemma Visits.after {v : List (Fin 2)} {x y i j : ℕ} (h : Visits e d (v ++ w) x y)
    (hx : v.count e + i = x) (hy : v.count d + j = y) : Visits e d w i j := by
  obtain ⟨p,q,hp,he,hd⟩ := h
  rcases append_eq_append_iff.mp hp with ⟨r,rfl,hr⟩|⟨r,rfl,_⟩
  · simp only [count_append] at he hd
    exact ⟨r,q,hr,by omega,by omega⟩
  · simp only [count_append] at hx hy
    exact ⟨[],w,rfl,by simp; omega,by simp; omega⟩

/-- Four checkpoints certify the root e^a d^b e^c d^f. -/
theorem four_stripes (hd : d ≠ e) (a b c f : ℕ)
    (he : w.count e = 2*(a+c)) (ht : w.count d = 2*(b+f))
    (p : Visits e d w a 0) (q : Visits e d w (2*a) b)
    (r : Visits e d w (2*a+c) (2*b)) (s : Visits e d w (2*(a+c)) (2*b+f)) :
    Stripe w d 0 (replicate a e ++ replicate b d ++ replicate c e ++ replicate f d) := by
  obtain ⟨A,w₁,rfl,hA,kA⟩ := p
  obtain ⟨B,w₂,rfl,hB,kB⟩ := q.after (i := a) (j := b) (by omega) (by omega)
  rw [← append_assoc] at r
  obtain ⟨C,w₃,rfl,hC,kC⟩ := r.after (i := c) (j := b)
    (by rw [count_append]; omega) (by rw [count_append]; omega)
  rw [← append_assoc, ← append_assoc] at s
  obtain ⟨D,E,rfl,hD,kD⟩ := s.after (i := c) (j := f)
    (by simp only [count_append]; omega) (by simp only [count_append]; omega)
  simp only [count_append] at he ht
  have h := (Stripe.nil e).prepend hd E (n := f) (by omega) (by omega)
  have h := h.prepend hd.symm D hD kD
  have h := h.prepend hd C kC hC
  have h := h.prepend hd.symm B hB kB
  simpa only [replicate_zero,append_nil,append_assoc] using h.prepend hd A kA hA

end ShufTen.Four

namespace ShufTen.Four

open List

/-- A prefix with x letters e leaves y letters d in the suffix. These mixed
coordinates make the two end conditions exact mirror images. -/
def Crosses (e d : Fin 2) (w : List (Fin 2)) (x y : ℕ) : Prop :=
  ∃ p q, w = p ++ q ∧ p.count e = x ∧ q.count d = y

variable {e d : Fin 2} {w : List (Fin 2)} {x y z : ℕ}

lemma Crosses.visit (h : Crosses e d w x y) (ht : w.count d = z+y) :
    Visits e d w x z := by
  obtain ⟨p,q,rfl,hp,hq⟩ := h
  rw [count_append] at ht
  exact ⟨p,q,rfl,hp,by omega⟩

/-- The two interior checkpoints suffice if the word starts and ends
with the prescribed monochrome runs. -/
theorem four_checkpoints (hd : d ≠ e) {s t L R a f : ℕ}
    (he : w.count e = 2*s) (ht : w.count d = 2*t)
    (ends : ∃ M, w = replicate L e ++ M ++ replicate R d)
    (ha : a ≤ L) (hf : f ≤ R)
    (p : Crosses e d w (2*a) (t+f)) (q : Crosses e d w (s+a) (2*f)) :
    Stripe w d 0 (replicate a e ++ replicate (t-f) d ++
      replicate (s-a) e ++ replicate f d) := by
  obtain ⟨M,hw⟩ := ends
  obtain ⟨P,Q,hpq,hP,hQ⟩ := p
  have h₁ := he
  have h₂ := ht
  rw [hpq,count_append] at h₁ h₂
  apply four_stripes hd <;> try omega
  · refine ⟨replicate a e,replicate (L-a) e ++ M ++ replicate R d,?_,by simp,?_⟩
    · rw [hw,← append_assoc,← append_assoc,← replicate_add,Nat.add_sub_of_le ha]
    · simp [count_replicate,hd.symm]
  · exact (show Crosses e d w (2*a) (t+f) from ⟨P,Q,hpq,hP,hQ⟩).visit (by omega)
  · rw [show 2*a+(s-a) = s+a by omega]
    exact q.visit (by omega)
  · let A := replicate L e ++ M ++ replicate (R-f) d
    have hw' : w = A ++ replicate f d := by
      unfold A
      rw [hw,append_assoc (replicate L e ++ M),← replicate_add,Nat.sub_add_cancel hf]
    rw [hw',count_append] at he ht
    simp [count_replicate,hd] at he ht
    exact ⟨A,replicate f d,hw',by omega,by omega⟩

/-- A cut can move past both chosen runs, or move past just
the nearer run. Each colour is read from its own end. -/
inductive Slide where
  | both | near

/-- One colour's projection. The two run intervals record the prefix
counts before the cut moves. L letters are available at the near end. -/
structure Side where
  mode : Slide
  s : ℕ
  L : ℕ
  F : ℕ
  U : ℕ
  G : ℕ
  V : ℕ

namespace Side

def allowed (X : Side) (v : ℕ) : Prop :=
  v ≤ X.L

def far (X : Side) (v : ℕ) : ℕ :=
  match X.mode with
  | .both => v
  | _ => 0

def fits (X : Side) : Prop :=
  X.F ≤ X.U ∧ X.G ≤ X.V ∧ X.U ≤ 2*X.s ∧ X.F ≤ 2*X.L ∧ X.G ≤ X.s+X.L ∧
  match X.mode with
  | .both => X.L ≤ X.F ∧ X.F+2*X.s ≤ 2*X.V
  | .near => X.L ≤ X.F ∧ X.F+X.s ≤ X.L+X.V ∧ 2*X.G ≤ 2*X.s+X.U

/-- Eliminate the cut distance v and the length a of the first root run
over the integers. A moving cut absorbs parity. -/
lemma project {X : Side} (h : X.fits) :
    ∃ v a, X.allowed v ∧ a ≤ X.L-v ∧ X.F ≤ 2*a+v ∧ 2*a+v ≤ X.U ∧
      X.G ≤ X.s+a+X.far v ∧ X.s+a+X.far v ≤ X.V := by
  rcases X with ⟨m,s,L,F,U,G,V⟩
  cases m <;> simp [fits] at h
  · let A := max ((F+1)/2) (G-s)
    exact ⟨A-(F-A),F-A,by simp [allowed,far]; omega⟩
  · let a := max (F-L) (G-s)
    exact ⟨F-2*a,a,by simp [allowed,far]; omega⟩

end Side

/-- The first window describes a run in the prefix direction, the
second a run in the suffix direction. Either interval may be a singleton. -/
def Windows (e d : Fin 2) (X Y : Side) (v u : ℕ) (w : List (Fin 2)) : Prop :=
  w.count e = 2*X.s ∧ w.count d = 2*Y.s ∧
  (∃ M, w = replicate (X.L-v) e ++ M ++ replicate (Y.L-u) d) ∧
  (∀ x y, X.F ≤ x+v → x+v ≤ X.U → Y.G ≤ y+Y.far u → y+Y.far u ≤ Y.V →
    Crosses e d w x y) ∧
  (∀ x y, X.G ≤ x+X.far v → x+X.far v ≤ X.V → Y.F ≤ y+u → y+u ≤ Y.U →
    Crosses e d w x y)

/-- A purely linear certificate for the existence of a four-run root,
valid for any number of input runs. -/
theorem projected_root (hd : d ≠ e) {X Y : Side} (hx : X.fits) (hy : Y.fits)
    {W : ℕ → ℕ → List (Fin 2)}
    (hw : ∀ v u, X.allowed v → Y.allowed u → Windows e d X Y v u (W v u)) :
    ∃ v u, X.allowed v ∧ Y.allowed u ∧ TaggedSS (W v u) := by
  obtain ⟨v,a,hv,ha,h₁,h₂,h₃,h₄⟩ := Side.project hx
  obtain ⟨u,f,hu,hf,k₁,k₂,k₃,k₄⟩ := Side.project hy
  obtain ⟨he,ht,ends,p,q⟩ := hw v u hv hu
  exact ⟨v,u,hv,hu,(four_checkpoints hd he ht ends ha hf
    (p _ _ h₁ h₂ k₃ k₄) (q _ _ h₃ h₄ k₁ k₂)).finish⟩

end ShufTen.Four

namespace ShufTen.Four

open List

variable {e d : Fin 2} {w : List (Fin 2)} {X Y : Side} {x y : ℕ}

/-- A horizontal or vertical run gives every lattice point in its bounding box. -/
lemma Crosses.run (hd : d ≠ e) (A : List (Fin 2)) (k : ℕ) (c : Fin 2) (B : List (Fin 2))
    (hw : w = A ++ replicate k c ++ B)
    (h₁ : A.count e ≤ x) (h₂ : x ≤ A.count e + (if c=e then k else 0))
    (h₃ : B.count d ≤ y) (h₄ : y ≤ B.count d + (if c=d then k else 0)) :
    Crosses e d w x y := by
  have alt : c=e ∨ c=d := by omega
  rcases alt with rfl|rfl
  · simp [hd.symm] at h₂ h₄
    let j := x - A.count c
    have hk : j + (k-j) = k := by omega
    refine ⟨A ++ replicate j c,replicate (k-j) c ++ B,?_,?_,?_⟩
    · simp only [hw,append_assoc,← append_assoc (replicate j c),← replicate_add,hk]
    · simp [j,Nat.add_sub_of_le h₁]
    · simp [count_replicate,hd.symm]; omega
  · simp [hd] at h₂ h₄
    let j := y - B.count c
    have hk : k-j+j = k := by omega
    refine ⟨A ++ replicate (k-j) c,replicate j c ++ B,?_,?_,?_⟩
    · simp only [hw,append_assoc,← append_assoc (replicate (k-j) c),← replicate_add,hk]
    · simp [count_replicate,hd]; omega
    · simp [j]; omega

/-- The two cuts move u and v letters into the central block. -/
def slid (e d : Fin 2) (P Q S : List (Fin 2)) (L R v u : ℕ) : List (Fin 2) :=
  replicate (L-v) e ++ S ++ replicate u d ++ Q ++ replicate v e ++ P ++ replicate (R-u) d

/-- The two independent colour projections imply a CBA witness. Only the
two run windows depend on where the chosen checkpoints lie. -/
theorem sliding (hd : d ≠ e) (P Q S : List (Fin 2)) (hx : X.fits) (hy : Y.fits)
    (hw : w = P ++ replicate Y.L d ++ Q ++ replicate X.L e ++ S)
    (he : w.count e = 2*X.s) (ht : w.count d = 2*Y.s)
    (p : ∀ v u, v ≤ X.L → u ≤ Y.L → ∀ i j,
      X.F ≤ i+v → i+v ≤ X.U → Y.G ≤ j+Y.far u → j+Y.far u ≤ Y.V →
      Crosses e d (slid e d P Q S X.L Y.L v u) i j)
    (q : ∀ v u, v ≤ X.L → u ≤ Y.L → ∀ i j,
      X.G ≤ i+X.far v → i+X.far v ≤ X.V → Y.F ≤ j+u → j+u ≤ Y.U →
      Crosses e d (slid e d P Q S X.L Y.L v u) i j) : CutSS w := by
  have h : ∀ v u, X.allowed v → Y.allowed u →
      Windows e d X Y v u (slid e d P Q S X.L Y.L v u) := by
    intro v u hv hu
    unfold Side.allowed at hv hu
    refine ⟨?_,?_,⟨S ++ replicate u d ++ Q ++ replicate v e ++ P,?_⟩,p v u hv hu,q v u hv hu⟩
    · simp [hw,count_replicate,slid,hd] at he ⊢
      omega
    · simp [hw,count_replicate,slid,hd.symm] at ht ⊢
      omega
    · simp only [slid,append_assoc]
  obtain ⟨v,u,hv,hu,hs⟩ := projected_root hd hx hy h
  refine ⟨P ++ replicate (Y.L-u) d,replicate u d ++ Q ++ replicate v e,
    replicate (X.L-v) e ++ S,?_,Or.inr (Or.inr ?_)⟩
  · rw [hw,
      show replicate Y.L d = replicate (Y.L-u) d ++ replicate u d by
        rw [← replicate_add,Nat.sub_add_cancel hu],
      show replicate X.L e = replicate v e ++ replicate (X.L-v) e by
        rw [← replicate_add,Nat.add_sub_of_le hv]]
    simp only [append_assoc]
  · simpa only [slid,append_assoc] using hs

end ShufTen.Four

namespace ShufTen.Four

open List

abbrev Runs := List (Fin 2 × ℕ)

structure Pin where
  pre : Runs
  c : Fin 2
  k : ℕ
  post : Runs

def Pin.whole (A : Pin) := A.pre ++ (A.c,A.k) :: A.post
def Pin.width (A : Pin) (e : Fin 2) := if A.c = e then A.k else 0

lemma Pin.cross {e d : Fin 2} {x y : ℕ} {w : List (Fin 2)} (A : Pin)
    (hd : d ≠ e) (l r : List (Fin 2)) (eq : w = l ++ evalRuns A.whole ++ r)
    (bounds :
      l.count e + cntRuns e A.pre ≤ x ∧ x ≤ l.count e + cntRuns e A.pre + A.width e ∧
      r.count d + cntRuns d A.post ≤ y ∧ y ≤ r.count d + cntRuns d A.post + A.width d) :
    Crosses e d w x y := by
  apply Crosses.run hd (l ++ evalRuns A.pre) A.k A.c (evalRuns A.post ++ r)
  · rw [eq]
    simp only [whole,evalRuns,flatMap_append,flatMap_cons,append_assoc]
  all_goals simp only [count_append,count_evalRuns]; unfold width at bounds; omega

def leftSide (e : Fin 2) (s L : ℕ) (Q S : Runs) (A B : Pin) (α β : Bool) : Side :=
  let F := L + (if α then cntRuns e S else 0) + cntRuns e A.pre
  let G := L + cntRuns e S + (if β then 0 else cntRuns e Q) + cntRuns e B.pre
  ⟨if β then .both else .near,s,L,F,F+A.width e,G,G+B.width e⟩

def rightSide (d : Fin 2) (t R : ℕ) (P Q : Runs) (A B : Pin) (α β : Bool) : Side :=
  let F := R + (if β then cntRuns d P else 0) + cntRuns d B.post
  let G := R + cntRuns d P + (if α then 0 else cntRuns d Q) + cntRuns d A.post
  ⟨if α then .both else .near,t,R,F,F+B.width d,G,G+A.width d⟩

/-- α and β indicate that the respective checkpoints are in the middle
factor. Otherwise they are in the last and first factors respectively. -/
theorem pins {e d : Fin 2} {w : List (Fin 2)} {s t L R : ℕ}
    (P Q S : Runs) (A B : Pin) (α β : Bool) (hd : d ≠ e)
    (he : w.count e = 2*s) (ht : w.count d = 2*t)
    (hw : w = evalRuns (P ++ (d,R) :: Q ++ (e,L) :: S))
    (hA : (if α then Q else S) = A.whole) (hB : (if β then Q else P) = B.whole)
    (hX : (leftSide e s L Q S A B α β).fits)
    (hY : (rightSide d t R P Q A B α β).fits) : CutSS w := by
  refine sliding hd (evalRuns P) (evalRuns Q) (evalRuns S) hX hY ?_ he ht ?_ ?_
  · rw [hw]
    simp only [leftSide,rightSide,evalRuns,flatMap_append,flatMap_cons,append_assoc]
  · intro v u hv hu x y h₁ h₂ h₃ h₄
    cases α <;> simp at hA
    · refine A.cross hd (replicate (L-v) e)
        (replicate u d ++ evalRuns Q ++ replicate v e ++ evalRuns P ++ replicate (R-u) d) ?_ ?_
      · rw [← hA]
        simp only [slid,leftSide,rightSide,append_assoc]
      · simp [leftSide,rightSide,Side.far,count_replicate,count_evalRuns,hd.symm] at hv hu h₁ h₂ h₃ h₄ ⊢
        omega
    · refine A.cross hd (replicate (L-v) e ++ evalRuns S ++ replicate u d)
        (replicate v e ++ evalRuns P ++ replicate (R-u) d) ?_ ?_
      · rw [← hA]
        simp only [slid,leftSide,rightSide,append_assoc]
      · simp [leftSide,rightSide,Side.far,count_replicate,count_evalRuns,hd,hd.symm] at hv hu h₁ h₂ h₃ h₄ ⊢
        omega
  · intro v u hv hu x y h₁ h₂ h₃ h₄
    cases β <;> simp at hB
    · refine B.cross hd (replicate (L-v) e ++ evalRuns S ++ replicate u d ++
        evalRuns Q ++ replicate v e) (replicate (R-u) d) ?_ ?_
      · rw [← hB]
        simp only [slid,leftSide,rightSide,append_assoc]
      · simp [leftSide,rightSide,Side.far,count_replicate,count_evalRuns,hd] at hv hu h₁ h₂ h₃ h₄ ⊢
        omega
    · refine B.cross hd (replicate (L-v) e ++ evalRuns S ++ replicate u d)
        (replicate v e ++ evalRuns P ++ replicate (R-u) d) ?_ ?_
      · rw [← hB]
        simp only [slid,leftSide,rightSide,append_assoc]
      · simp [leftSide,rightSide,Side.far,count_replicate,count_evalRuns,hd,hd.symm] at hv hu h₁ h₂ h₃ h₄ ⊢
        omega

end ShufTen.Four

namespace ShufTen.Four

open List

def mark : ℕ → Runs → Pin
  | _, [] => ⟨[],0,0,[]⟩
  | 0, (c,k)::t => ⟨[],c,k,t⟩
  | i+1, h::t =>
    let p := mark i t
    ⟨h::p.pre,p.c,p.k,p.post⟩

def half (s t : ℕ) (c : Fin 2) := if c = 0 then s else t

def array (a b c d e f g h i j k l : ℕ) : Runs :=
  [(0,a),(1,b),(0,c),(1,d),(0,e),(1,f),(0,g),(1,h),(0,i),(1,j),(0,k),(1,l)]


end ShufTen.Four

namespace ShufTen.Four

abbrev Vec := ℕ → ℕ

def dot : List ℕ → Vec → ℕ
  | [], _ => 0
  | x::xs, v => x*v 0 + dot xs (fun i => v (i+1))

def basis (k : ℕ) : Vec := fun i => if i = k then 1 else 0
def bits (u : ℕ) : Vec := fun i => if (u >>> i).testBit 0 then 1 else 0

@[simp] lemma dot_zero (x : List ℕ) : dot x 0 = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [dot]
    change a*0 + dot x 0 = 0
    rw [Nat.mul_zero,Nat.zero_add,ih]

lemma dot_add (x : List ℕ) (u v : Vec) : dot x (u+v) = dot x u + dot x v := by
  induction x generalizing u v with
  | nil => rfl
  | cons a x ih =>
    have it := ih (fun i => u (i+1)) (fun i => v (i+1))
    change dot x (fun i => u (i+1) + v (i+1)) = _ at it
    simp only [dot, Pi.add_apply, Nat.mul_add]
    omega

lemma dot_bits (x : List ℕ) (u : ℕ) : dot x (bits u) = pickSum x u := by
  induction x generalizing u with
  | nil => rfl
  | cons a x ih =>
    have it : (fun i => bits u (i+1)) = bits (u >>> 1) := by
      funext i
      simp [bits,Nat.add_comm]
    rw [dot,it,ih,pickSum]
    simp [bits]

lemma dot_le (x : List ℕ) {u v : Vec} (h : ∀ i < x.length, u i ≤ v i) :
    dot x u ≤ dot x v := by
  induction x generalizing u v with
  | nil => exact Nat.le_refl 0
  | cons a x ih =>
    rw [dot,dot]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (h _ (by simp))) (ih ?_)
    intro i hi
    exact h (i+1) (by simpa)

def dominates (a b : Vec) (v : ℕ) : Bool :=
  (List.range 6).all fun i =>
    decide (a i + bits (v%64) i ≤ b i + bits ((v >>> 6)%64) i)

def test (A : List ℕ) (a b : Vec) := (0::A).any (dominates a b)

theorem test_sound {x A : List ℕ} (hl : x.length = 6) (ha : FitsAll x A)
    {u v : Vec} (h : test A u v = true) : dot x u ≤ dot x v := by
  obtain ⟨w,hw,hd⟩ := List.any_eq_true.mp h
  have hw' : FitsSign x w := by
    rcases List.mem_cons.mp hw with h0|hA
    · subst w
      exact Nat.le_refl _
    · exact ha w hA
  have hh : dot x (u + bits (w%64)) ≤ dot x (v + bits ((w >>> 6)%64)) := by
    apply dot_le
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hd i (List.mem_range.mpr (hl ▸ hi)))
  rw [dot_add,dot_add,dot_bits,dot_bits] at hh
  unfold FitsSign at hw'
  omega

structure Shape where
  both : Bool
  L : Vec
  F : Vec
  U : Vec
  G : Vec
  V : Vec

def Shape.eval (Z : Shape) (x : List ℕ) (s : ℕ) : Side :=
  ⟨if Z.both then .both else .near,s,dot x Z.L,dot x Z.F,dot x Z.U,dot x Z.G,dot x Z.V⟩

def Shape.ok (Z : Shape) (A : List ℕ) : Bool :=
  test A Z.F Z.U && test A Z.G Z.V && test A Z.U 1 && test A Z.F (Z.L+Z.L) &&
  test A (Z.G+Z.G) (1+Z.L+Z.L) && test A Z.L Z.F &&
    if Z.both then test A (Z.F+1) (Z.V+Z.V)
    else test A (Z.F+Z.F+1) (Z.L+Z.L+Z.V+Z.V) && test A (Z.G+Z.G) (1+Z.U)

theorem Shape.sound {x A : List ℕ} {s : ℕ} (hl : x.length = 6) (ha : FitsAll x A)
    (hs : dot x 1 = 2*s) {Z : Shape} (h : Z.ok A = true) : (Z.eval x s).fits := by
  rcases Z with ⟨b,L,F,U,G,V⟩
  cases b <;> simp [ok,eval,Side.fits] at h ⊢
  · obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7,h8⟩ := h
    have a := test_sound hl ha h1
    have b := test_sound hl ha h2
    have c := test_sound hl ha h3
    have d := test_sound hl ha h4
    have e := test_sound hl ha h5
    have f := test_sound hl ha h6
    have g := test_sound hl ha h7
    have i := test_sound hl ha h8
    simp only [dot_add] at d e g i
    omega
  · obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
    have a := test_sound hl ha h1
    have b := test_sound hl ha h2
    have c := test_sound hl ha h3
    have d := test_sound hl ha h4
    have e := test_sound hl ha h5
    have f := test_sound hl ha h6
    have g := test_sound hl ha h7
    simp only [dot_add] at d e g
    omega

end ShufTen.Four

namespace ShufTen.Four

def lane (x y : List ℕ) (d : Fin 2) := if d=0 then x else y

def fill (x y : List ℕ) (K : Runs) : Runs :=
  K.map fun p => (p.1,dot (lane x y p.1) (basis p.2))

def vecCount (d : Fin 2) : Runs → Vec
  | [] => 0
  | (c,k)::t => (if c=d then basis k else 0) + vecCount d t

lemma cnt_fill (x y : List ℕ) (d : Fin 2) (K : Runs) :
    cntRuns d (fill x y K) = dot (lane x y d) (vecCount d K) := by
  have step (c : Fin 2) (k : ℕ) (T : Runs) :
      cntRuns d ((c,k)::T) = (if c=d then k else 0) + cntRuns d T := by
    fin_cases d <;> fin_cases c <;> simp [cntRuns]
  induction K with
  | nil => simp [fill,vecCount,cntRuns]
  | cons p K ih =>
    rcases p with ⟨c,k⟩
    change cntRuns d ((c,dot (lane x y c) (basis k)) :: fill x y K) = _
    rw [step,ih,vecCount,dot_add]
    by_cases h : c=d <;> simp [h]

def Pin.put (A : Pin) (x y : List ℕ) : Pin :=
  ⟨fill x y A.pre,A.c,dot (lane x y A.c) (basis A.k),fill x y A.post⟩

lemma Pin.put_whole (A : Pin) (x y : List ℕ) :
    fill x y A.whole = (A.put x y).whole := by
  simp [put,whole,fill]

def Pin.weight (A : Pin) (e : Fin 2) : Vec := if A.c=e then basis A.k else 0

lemma Pin.put_width (A : Pin) (x y : List ℕ) (e : Fin 2) :
    (A.put x y).width e = dot (lane x y e) (A.weight e) := by
  by_cases h : A.c=e <;> simp [put,width,weight,h]

structure Layout where
  P : Runs
  Q : Runs
  S : Runs
  e : Fin 2
  d : Fin 2
  L : ℕ
  R : ℕ
  A : Pin
  B : Pin
  α : Bool
  β : Bool

namespace Layout

def source (Z : Layout) := Z.P ++ (Z.d,Z.R) :: Z.Q ++ (Z.e,Z.L) :: Z.S

def horizontal (Z : Layout) : Shape :=
  let F := basis Z.L + (if Z.α then vecCount Z.e Z.S else 0) + vecCount Z.e Z.A.pre
  let G := basis Z.L + vecCount Z.e Z.S + (if Z.β then 0 else vecCount Z.e Z.Q) + vecCount Z.e Z.B.pre
  ⟨Z.β,basis Z.L,F,F+Z.A.weight Z.e,G,G+Z.B.weight Z.e⟩

def vertical (Z : Layout) : Shape :=
  let F := basis Z.R + (if Z.β then vecCount Z.d Z.P else 0) + vecCount Z.d Z.B.post
  let G := basis Z.R + vecCount Z.d Z.P + (if Z.α then 0 else vecCount Z.d Z.Q) + vecCount Z.d Z.A.post
  ⟨Z.α,basis Z.R,F,F+Z.B.weight Z.d,G,G+Z.A.weight Z.d⟩

lemma take_x (Z : Layout) (x y : List ℕ) (s : ℕ) :
    leftSide Z.e s (dot (lane x y Z.e) (basis Z.L)) (fill x y Z.Q) (fill x y Z.S)
      (Z.A.put x y) (Z.B.put x y) Z.α Z.β = Z.horizontal.eval (lane x y Z.e) s := by
  simp only [leftSide,horizontal,Shape.eval,cnt_fill,Pin.put_width,dot_add]
  by_cases h : Z.α = true <;> by_cases k : Z.β = true <;> simp [h,k,Pin.put,cnt_fill]

lemma take_y (Z : Layout) (x y : List ℕ) (t : ℕ) :
    rightSide Z.d t (dot (lane x y Z.d) (basis Z.R)) (fill x y Z.P) (fill x y Z.Q)
      (Z.A.put x y) (Z.B.put x y) Z.α Z.β = Z.vertical.eval (lane x y Z.d) t := by
  simp only [rightSide,vertical,Shape.eval,cnt_fill,Pin.put_width,dot_add]
  by_cases h : Z.α = true <;> by_cases k : Z.β = true <;> simp [h,k,Pin.put,cnt_fill]

def accepts (Z : Layout) (K : Runs) (U V : List ℕ) : Bool :=
  decide (K = Z.source) && decide (Z.d ≠ Z.e) &&
  decide ((if Z.α then Z.Q else Z.S) = Z.A.whole) &&
  decide ((if Z.β then Z.Q else Z.P) = Z.B.whole) &&
  Z.horizontal.ok (lane U V Z.e) && Z.vertical.ok (lane U V Z.d)

theorem sound {Z : Layout} {x y U V : List ℕ} {K : Runs} {s t : ℕ}
    (hv : Z.accepts K U V = true)
    (hu : ∀ d, FitsAll (lane x y d) (lane U V d))
    (hl : ∀ d, (lane x y d).length = 6)
    (hn : ∀ d, dot (lane x y d) 1 = 2*half s t d)
    (hc : ∀ d, (evalRuns (fill x y K)).count d = 2*half s t d) :
    CutSS (evalRuns (fill x y K)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨hw,hd⟩,hA⟩,hB⟩,hX⟩,hY⟩ := hv
  refine pins (L := dot (lane x y Z.e) (basis Z.L)) (R := dot (lane x y Z.d) (basis Z.R))
      (fill x y Z.P) (fill x y Z.Q) (fill x y Z.S) (Z.A.put x y) (Z.B.put x y)
      Z.α Z.β hd (hc _) (hc _) ?_ ?_ ?_ ?_ ?_
  · rw [hw]
    simp [source,fill]
  · rw [← Pin.put_whole,← hA]
    split <;> rfl
  · rw [← Pin.put_whole,← hB]
    split <;> rfl
  · rw [take_x]
    exact Shape.sound (hl _) (hu _) (hn _) hX
  · rw [take_y]
    exact Shape.sound (hl _) (hu _) (hn _) hY

end Layout

def slots := array 0 0 1 1 2 2 3 3 4 4 5 5

def layout (I J M N : ℕ) : Layout :=
  let X := mark I slots
  let Y := mark J X.post
  let α := M%2 == 1
  let β := N%2 == 1
  let A := mark (M/2) (if α then Y.pre else Y.post)
  let B := mark (N/2) (if β then Y.pre else X.pre)
  ⟨X.pre,Y.pre,Y.post,Y.c,X.c,Y.k,X.k,A,B,α,β⟩

theorem certify {a b c d e f g h i j k l : ℕ}
    (ha : Even (a+c+e+g+i+k)) (hb : Even (b+d+f+h+j+l))
    (I J M N : ℕ) {U V : List ℕ} (ok : (layout I J M N).accepts slots U V = true)
    (hU : FitsAll [a,c,e,g,i,k] U) (hV : FitsAll [b,d,f,h,j,l] V) :
    CutSS (twelve a b c d e f g h i j k l) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let x := [a,c,e,g,i,k]
  let y := [b,d,f,h,j,l]
  have h₀ : twelve a b c d e f g h i j k l = evalRuns (fill x y slots) := by
    simp [twelve,x,y,slots,array,evalRuns,fill,lane,dot,basis,List.append_assoc]
  rw [h₀]
  refine Layout.sound (s:=s) (t:=t) ok ?_ ?_ ?_ ?_
  · intro z
    unfold lane
    split
    · exact hU
    · exact hV
  · intro z
    unfold lane
    split <;> rfl
  · intro z
    fin_cases z <;> simp [lane,half,x,y,dot] <;> omega
  · intro z
    rw [← h₀]
    fin_cases z <;> simp [twelve,List.count_replicate,half] <;> omega

end ShufTen.Four

namespace ShufTen.Four

/-- Two successive cut indices use four bits each. Each checkpoint uses
one location bit and its run index within that piece. -/
def checkCode (U V : List ℕ) (r : ℕ) : Bool :=
  (layout (r%16) ((r >>> 4)%16) ((r >>> 8)%32) (r >>> 13)).accepts slots U V

theorem checkCode_sound (U V : List ℕ) (r : ℕ) (h : checkCode U V r = true) :
    ∀ (a b c d e f g h i j k l : ℕ), Even (a+c+e+g+i+k) → Even (b+d+f+h+j+l) →
      FitsAll [a,c,e,g,i,k] U → FitsAll [b,d,f,h,j,l] V →
      CutSS (twelve a b c d e f g h i j k l) := by
  intro a b c d e f g h' i j k l ha hb
  exact certify ha hb (r%16) ((r >>> 4)%16) ((r >>> 8)%32) (r >>> 13) h

end ShufTen.Four

namespace ShufTen.Cover

/-- A clause is a disjunction. The first bit mask lists assertions,
the second mask lists negations. -/
structure Cl where
  p : ℕ
  n : ℕ

def Cl.Valid (c : Cl) (A : ℕ → Prop) : Prop :=
  (∃ i, c.p.testBit i = true ∧ A i) ∨ (∃ i, c.n.testBit i = true ∧ ¬ A i)

def Cl.nil : Cl := ⟨0,0⟩

theorem Cl.empty (A : ℕ → Prop) : ¬ Cl.nil.Valid A := by
  simp [Cl.Valid,Cl.nil]

/-- Eliminate at most one variable. If several candidates occur, keep a
premise. This makes the operation sound for arbitrary inputs. -/
def combine (x y : Cl) : Cl :=
  let r := x.p &&& y.n
  if (r &&& (r-1)) = 0 then
    ⟨(x.p ^^^ r) ||| y.p, (y.n ^^^ r) ||| x.n⟩
  else x

def join (x y : Cl) : Cl :=
  if x.p &&& y.n = 0 then combine y x else combine x y

theorem combine_ok {A : ℕ → Prop} {x y : Cl}
    (h : x.Valid A) (g : y.Valid A) : (combine x y).Valid A := by
  unfold combine
  dsimp only
  split
  next he =>
    let r := x.p &&& y.n
    have single (i j : ℕ) (a : r.testBit i = true) (b : r.testBit j = true) : i = j := by
      have hr : r ≠ 0 := by intro h0; simp [h0] at a
      obtain ⟨k,hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hr).mp he
      rw [hk,Nat.testBit_two_pow,decide_eq_true_eq] at a b
      exact a.symm.trans b
    rcases h with ⟨i,hi,ti⟩ | ⟨i,hi,ti⟩
    · rcases g with ⟨j,hj,tj⟩ | ⟨j,hj,tj⟩
      · exact .inl ⟨j,by simp [Nat.testBit_or,hj],tj⟩
      by_cases a : r.testBit i = true
      · by_cases b : r.testBit j = true
        · exact False.elim (tj ((single i j a b) ▸ ti))
        · refine .inr ⟨j,?_,tj⟩
          change ((y.n ^^^ r) ||| x.n).testBit j = true
          simp [Nat.testBit_or,Nat.testBit_xor,hj,b]
      · refine .inl ⟨i,?_,ti⟩
        change ((x.p ^^^ r) ||| y.p).testBit i = true
        simp [Nat.testBit_or,Nat.testBit_xor,hi,a]
    · exact .inr ⟨i,by simp [Nat.testBit_or,hi],ti⟩
  next => exact h

theorem join_ok {A : ℕ → Prop} {x y : Cl}
    (h : x.Valid A) (g : y.Valid A) : (join x y).Valid A := by
  unfold join
  split
  · exact combine_ok g h
  · exact combine_ok h g

end ShufTen.Cover

namespace ShufTen.Cover

/-- A binary tree of earlier conclusions. Each address is read low bit first. -/
inductive Bank where
  | one (c : Cl)
  | fork (l r : Bank)

def Bank.get : Bank → ℕ → Cl
  | .one c, _ => c
  | .fork l r, i => if i % 2 = 0 then l.get (i >>> 1) else r.get (i >>> 1)

def Bank.left : Bank → Bank
  | .one c => .one c
  | .fork l _ => l

def Bank.right : Bank → Bank
  | .one c => .one c
  | .fork _ r => r

def insert (c : Cl) : ℕ → ℕ → Bank → Bank
  | 0, _, _ => .one c
  | t+1, k, b =>
    if k % 2 = 0 then .fork (insert c t (k >>> 1) b.left) b.right
    else .fork b.left (insert c t (k >>> 1) b.right)

def Bank.OK (A : ℕ → Prop) : Bank → Prop
  | .one c => c.Valid A
  | .fork l r => Bank.OK A l ∧ Bank.OK A r

theorem Bank.get_ok {A : ℕ → Prop} {b : Bank} (h : Bank.OK A b) (i : ℕ) :
    (b.get i).Valid A := by
  induction b generalizing i with
  | one c => exact h
  | fork l r il ir =>
    rw [Bank.get]
    rw [Bank.OK] at h
    split
    · exact il h.1 _
    · exact ir h.2 _

theorem insert_ok {A : ℕ → Prop} {b : Bank} {c : Cl}
    (h : Bank.OK A b) (hc : c.Valid A) (t i : ℕ) : Bank.OK A (insert c t i b) := by
  induction t generalizing i b with
  | zero => exact hc
  | succ t ih =>
    have hl : Bank.OK A b.left := by cases b <;> simp_all only [Bank.OK,Bank.left]
    have hr : Bank.OK A b.right := by cases b <;> simp_all only [Bank.OK,Bank.right]
    rw [insert]
    split
    · exact And.intro (ih hl _) hr
    · exact And.intro hl (ih hr _)

end ShufTen.Cover

namespace ShufTen.Cover

def pos (v : ℕ) := v % 64
def neg (v : ℕ) := (v >>> 6) % 64
def rev (v : ℕ) := neg v + 64 * pos v

theorem rev_lt (v : ℕ) : rev v < 4096 := by unfold rev neg pos; omega

theorem rev_iff (xs : List ℕ) (v : ℕ) :
    FitsSign xs (rev v) ↔ pickSum xs (pos v) ≤ pickSum xs (neg v) := by
  have h : neg v < 64 := Nat.mod_lt _ (by decide)
  unfold FitsSign rev
  rw [Nat.shiftRight_eq_div_pow,show 2^6 = 64 by rfl]
  have g : pos v < 64 := Nat.mod_lt _ (by decide)
  rw [show (neg v + 64 * pos v) / 64 % 64 = pos v by omega,
      show (neg v + 64 * pos v) % 64 = neg v by omega]

def balance : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | t+1, a,b,c,d,e,f =>
    decide (a%2 + b%2 + c%2 ≤ d%2 + e%2 + f%2) &&
      balance t (a >>> 1) (b >>> 1) (c >>> 1) (d >>> 1) (e >>> 1) (f >>> 1)

theorem pick_cons (x m : ℕ) (xs : List ℕ) :
    pickSum (x :: xs) m = x * (m % 2) + pickSum xs (m >>> 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> simp [pickSum,Nat.testBit_zero,h]

theorem balance_ok (xs : List ℕ) (a b c d e f : ℕ)
    (h : balance xs.length a b c d e f = true) :
    pickSum xs a + pickSum xs b + pickSum xs c ≤
      pickSum xs d + pickSum xs e + pickSum xs f := by
  induction xs generalizing a b c d e f with
  | nil => simp [pickSum]
  | cons x xs ih =>
    simp only [List.length_cons,balance,Bool.and_eq_true,decide_eq_true_eq] at h
    have hm := Nat.mul_le_mul_left x h.1
    simp only [Nat.mul_add] at hm
    have ht := ih _ _ _ _ _ _ h.2
    simp only [pick_cons]
    omega

def Rel (A : ℕ → Prop) (i : ℕ) (xs : List ℕ) :=
  ∀ v < 4096, A (i+v) ↔ FitsSign xs v

def Cl.union (a b : Cl) : Cl := ⟨a.p ||| b.p, a.n ||| b.n⟩

theorem union_iff (a b : Cl) (A : ℕ → Prop) :
    (a.union b).Valid A ↔ a.Valid A ∨ b.Valid A := by
  simp only [Cl.union, Cl.Valid, Nat.testBit_or, Bool.or_eq_true,
    or_and_right, exists_or]
  exact or_or_or_comm

def atom (i v : ℕ) (f : Bool) : Cl :=
  if f then ⟨0, 1 <<< (i + rev v)⟩ else ⟨1 <<< (i + v % 4096), 0⟩

theorem atom_pos (A : ℕ → Prop) (i v : ℕ) :
    (atom i v false).Valid A ↔ A (i + v%4096) := by
  simp [Cl.Valid,atom,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem atom_neg (A : ℕ → Prop) (i v : ℕ) :
    (atom i v true).Valid A ↔ ¬ A (i + rev v) := by
  simp [Cl.Valid,atom,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem pos_fail {A : ℕ → Prop} {i : ℕ} {xs : List ℕ} (h : Rel A i xs)
    {v : ℕ} (e : ¬ (atom i v false).Valid A) :
    pickSum xs (pos v) < pickSum xs (neg v) := by
  rw [atom_pos,h _ (Nat.mod_lt _ (by decide)),FitsSign,Nat.shiftRight_eq_div_pow,
    show 2^6 = 64 by rfl] at e
  unfold pos neg
  rw [Nat.shiftRight_eq_div_pow, show 2^6 = 64 by rfl]
  rw [show (v%4096)/64%64 = v/64%64 by omega,show v%4096%64 = v%64 by omega] at e
  exact lt_of_not_ge e

theorem atom_fail {A : ℕ → Prop} {i : ℕ} {xs : List ℕ} (h : Rel A i xs)
    {v : ℕ} {f : Bool} (e : ¬ (atom i v f).Valid A) :
    pickSum xs (pos v) ≤ pickSum xs (neg v) := by
  cases f with
  | false => exact (pos_fail h e).le
  | true =>
    rw [atom_neg,h _ (rev_lt _),rev_iff] at e
    exact not_not.mp e

def tautCl : Cl := ⟨1,1⟩

theorem taut_ok (A : ℕ → Prop) : tautCl.Valid A := by
  by_cases h : A 0
  · exact Or.inl ⟨0,rfl,h⟩
  · exact Or.inr ⟨0,rfl,h⟩

def theory (i x y z : ℕ) (b c : Bool) : Cl :=
  if balance 6 (neg x) (neg y) (neg z) (pos x) (pos y) (pos z) then
    ((atom i x false).union (atom i y b)).union
      (if z = 0 then Cl.nil else atom i z c)
  else tautCl

theorem theory_ok {A : ℕ → Prop} {i : ℕ} {xs : List ℕ}
    (h : Rel A i xs) (l : xs.length = 6) (x y z : ℕ) (b c : Bool) :
    (theory i x y z b c).Valid A := by
  unfold theory
  split
  next ht =>
    rw [union_iff,union_iff]
    by_contra! bad
    have hx := pos_fail h bad.1.1
    have hy := atom_fail h bad.1.2
    have hz : pickSum xs (pos z) ≤ pickSum xs (neg z) := by
      by_cases e : z = 0
      · subst z; exact le_rfl
      · have t := bad.2
        rw [if_neg e] at t
        exact atom_fail h t
    rw [← l] at ht
    have t := balance_ok xs _ _ _ _ _ _ ht
    omega
  next => exact taut_ok A

end ShufTen.Cover

namespace ShufTen.Cover

def valuation (xs ys : List ℕ) (i : ℕ) : Prop :=
  if i < 4096 then FitsSign xs i else FitsSign ys (i-4096)

theorem leftRel (xs ys : List ℕ) : Rel (valuation xs ys) 0 xs := by
  intro v h
  simp [valuation,h]

theorem rightRel (xs ys : List ℕ) : Rel (valuation xs ys) 4096 ys := by
  intro v h
  simp [valuation]

/-- The first surviving digit chooses the tie direction. -/
def strict (v : ℕ) : Bool :=
  let w := pos v ||| neg v
  (pos v &&& (w ^^^ (w &&& (w-1)))) == 0

def need (i v : ℕ) : Cl :=
  if strict v then atom i (rev v) false else atom i (rev v) true

theorem need_ok {A : ℕ → Prop} {i : ℕ} {xs : List ℕ} (h : Rel A i xs)
    {v : ℕ} (e : ¬ (need i v).Valid A) : FitsSign xs v := by
  have t : pickSum xs (pos (rev v)) ≤ pickSum xs (neg (rev v)) := by
    unfold need at e
    split at e <;> exact atom_fail h e
  have hp : pos (rev v) = neg v := by
    change (neg v + 64 * pos v) % 64 = neg v
    have h1 : neg v < 64 := Nat.mod_lt _ (by decide)
    omega
  have hn : neg (rev v) = pos v := by
    have hl : neg v < 64 := Nat.mod_lt _ (by decide)
    have hg : pos v < 64 := Nat.mod_lt _ (by decide)
    change ((neg v + 64 * pos v) >>> 6) % 64 = pos v
    rw [Nat.shiftRight_eq_div_pow,show 2^6 = 64 by rfl]
    omega
  rw [hp,hn] at t
  exact t

def row (i : ℕ) : List ℕ → Cl
  | [] => Cl.nil
  | v :: vs => (need i v).union (row i vs)

theorem row_ok {A : ℕ → Prop} {i : ℕ} {xs : List ℕ} (h : Rel A i xs)
    {vs : List ℕ} (e : ¬ (row i vs).Valid A) : FitsAll xs vs := by
  induction vs with
  | nil => simp [FitsAll]
  | cons v vs ih =>
    rw [row,union_iff,not_or] at e
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact need_ok h e.1
    · exact ih e.2 w hw

def rectangle (u v : List ℕ) := (row 0 u).union (row 4096 v)

theorem rectangle_ok {xs ys u v : List ℕ}
    (h : FitsAll xs u → FitsAll ys v → False) :
    (rectangle u v).Valid (valuation xs ys) := by
  rw [rectangle,union_iff]
  by_contra! e
  exact h (row_ok (leftRel _ _) e.1) (row_ok (rightRel _ _) e.2)

def flip6 (x : ℕ) :=
  32*(x%2) + 16*(x/2%2) + 8*(x/4%2) + 4*(x/8%2) + 2*(x/16%2) + (x/32%2)

def flipCode (x : ℕ) := flip6 (pos x) + 64 * flip6 (neg x)

theorem flip6_lt (x : ℕ) : flip6 x < 64 := by unfold flip6; omega

theorem pickSum_nil (x : ℕ) : pickSum [] x = 0 := rfl

theorem turnSum (a b c d e f x : ℕ) (hx : x < 64) :
    pickSum [a,b,c,d,e,f] (flip6 x) = pickSum [f,e,d,c,b,a] x := by
  simp only [pick_cons,pickSum_nil,Nat.shiftRight_eq_div_pow,show 2^1 = 2 by rfl]
  have h1 : flip6 x % 2 = x/2/2/2/2/2%2 := by
    have h : ∀ y : Fin 64, flip6 y.val % 2 = y.val/2/2/2/2/2%2 := by decide +kernel
    exact h ⟨x,hx⟩
  have h2 : flip6 x/2 % 2 = x/2/2/2/2%2 := by
    have h : ∀ y : Fin 64, flip6 y.val/2 % 2 = y.val/2/2/2/2%2 := by decide +kernel
    exact h ⟨x,hx⟩
  have h3 : flip6 x/2/2 % 2 = x/2/2/2%2 := by
    have h : ∀ y : Fin 64, flip6 y.val/2/2 % 2 = y.val/2/2/2%2 := by decide +kernel
    exact h ⟨x,hx⟩
  have h4 : flip6 x/2/2/2 % 2 = x/2/2%2 := by
    have h : ∀ y : Fin 64, flip6 y.val/2/2/2 % 2 = y.val/2/2%2 := by decide +kernel
    exact h ⟨x,hx⟩
  have h5 : flip6 x/2/2/2/2 % 2 = x/2%2 := by
    have h : ∀ y : Fin 64, flip6 y.val/2/2/2/2 % 2 = y.val/2%2 := by decide +kernel
    exact h ⟨x,hx⟩
  have h6 : flip6 x/2/2/2/2/2 % 2 = x%2 := by
    have h : ∀ y : Fin 64, flip6 y.val/2/2/2/2/2 % 2 = y.val%2 := by decide +kernel
    exact h ⟨x,hx⟩
  rw [h1,h2,h3,h4,h5,h6]
  omega

theorem turnFits {a b c d e f : ℕ} {u : List ℕ}
    (h : FitsAll [a,b,c,d,e,f] (u.map flipCode)) : FitsAll [f,e,d,c,b,a] u := by
  intro v hv
  have ht := h _ (List.mem_map_of_mem hv)
  have hl := flip6_lt (pos v)
  have hg := flip6_lt (neg v)
  unfold FitsSign flipCode at ht
  rw [Nat.shiftRight_eq_div_pow,show 2^6 = 64 by rfl,
    show (flip6 (pos v) + 64 * flip6 (neg v)) / 64 % 64 = flip6 (neg v) by omega,
    show (flip6 (pos v) + 64 * flip6 (neg v)) % 64 = flip6 (pos v) by omega,
    turnSum a b c d e f (neg v) (Nat.mod_lt _ (by decide)),
    turnSum a b c d e f (pos v) (Nat.mod_lt _ (by decide))] at ht
  exact ht

end ShufTen.Cover

namespace ShufTen.Cover

def Cone (U V : List ℕ) : Prop :=
  ∀ a b c d e f g h i j k l : ℕ,
    Even (a+c+e+g+i+k) → Even (b+d+f+h+j+l) →
    FitsAll [a,c,e,g,i,k] U → FitsAll [b,d,f,h,j,l] V →
    CutSS (twelve a b c d e f g h i j k l)

structure Region where
  u : List ℕ
  v : List ℕ
  correct : Cone u v

def Miss (a b c d e f g h i j k l : ℕ) : Prop :=
  Even (a+c+e+g+i+k) ∧ Even (b+d+f+h+j+l) ∧ ¬CutSS (twelve a b c d e f g h i j k l)

def straight (r : Region) : Cl := rectangle r.u r.v
def mirror (r : Region) : Cl := rectangle (r.v.map flipCode) (r.u.map flipCode)

theorem even_reverse {a b c d e f : ℕ} (h : Even (a+b+c+d+e+f)) :
    Even (f+e+d+c+b+a) := by
  rwa [show f+e+d+c+b+a = a+b+c+d+e+f by omega]

variable {a b c d e f g h i j k l : ℕ}

theorem straight_ok (m : Miss a b c d e f g h i j k l) (r : Region) :
    (straight r).Valid (valuation [a,c,e,g,i,k] [b,d,f,h,j,l]) :=
  rectangle_ok fun u v => m.2.2 (r.correct _ _ _ _ _ _ _ _ _ _ _ _ m.1 m.2.1 u v)

theorem mirror_ok (m : Miss a b c d e f g h i j k l) (r : Region) :
    (mirror r).Valid (valuation [a,c,e,g,i,k] [b,d,f,h,j,l]) :=
  rectangle_ok fun u v => m.2.2 (twelve_reverse_flip
    (r.correct _ _ _ _ _ _ _ _ _ _ _ _ (even_reverse m.2.1) (even_reverse m.1)
      (turnFits v) (turnFits u)))

/-- Bits 0 to 35 hold three signed comparisons. Bits 36 and 37 pick
strictness for the latter two. Bit 38 chooses a letter. -/
def arith (q : ℕ) : Cl :=
  theory (if q.testBit 38 then 4096 else 0) (q % 4096)
    ((q >>> 12) % 4096) ((q >>> 24) % 4096) (q.testBit 36) (q.testBit 37)

theorem arith_ok (q : ℕ) :
    (arith q).Valid (valuation [a,c,e,g,i,k] [b,d,f,h,j,l]) := by
  unfold arith
  split
  · exact theory_ok (rightRel _ _) rfl _ _ _ _ _
  · exact theory_ok (leftRel _ _) rfl _ _ _ _ _

end ShufTen.Cover

namespace ShufTen

/-- Two of the guards imply that the third length of the second letter
is at least the fourth. This consequence lets the checker use the
unreduced list of schedule comparisons. -/
theorem q16784 (a b c d e f g h i j k l : ℕ)
    (ha : Even (a+c+e+g+i+k)) (hb : Even (b+d+f+h+j+l))
    (hu : FitsAll [a,c,e,g,i,k] [129,1056,2142,1638,2205,70])
    (hv : FitsAll [b,d,f,h,j,l] [2772,2064,2331,1638]) :
    CutSS (twelve a b c d e f g h i j k l) := by
  refine mkU [129,1056,2142,1638,2205,70] [516,2772,2064,2331,1638] 16784 rfl
    _ _ _ _ _ _ _ _ _ _ _ _ ha hb hu ?_
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · have h1 := hv 2772 (by decide)
    have h2 := hv 1638 (by decide)
    simp [FitsSign,pickSum,Nat.testBit_zero] at h1 h2 ⊢
    omega
  · exact hv w hw

end ShufTen

namespace ShufTen.Cover

/-- A collection of facts valid for every hypothetical exception. -/
structure Page where
  table : Bank
  sound : ∀ {a b c d e f g h i j k l : ℕ}, Miss a b c d e f g h i j k l →
    Bank.OK (valuation [a,c,e,g,i,k] [b,d,f,h,j,l]) table

def branch (l r : Page) : Page :=
  ⟨.fork l.table r.table, fun m => And.intro (l.sound m) (r.sound m)⟩

def dummy : Page := ⟨.one tautCl,fun _ => taut_ok _⟩
def pairOf (r : Region) : Page :=
  ⟨.fork (.one (straight r)) (.one (mirror r)),fun m => And.intro (straight_ok m r) (mirror_ok m r)⟩

def fact (q : ℕ) : Page :=
  ⟨.one (arith q),fun _ => arith_ok q⟩

def eight (a b c d e f g h : Page) : Page :=
  branch (branch (branch a b) (branch c d)) (branch (branch e f) (branch g h))

def octet (a b c d e f g h : ℕ) : Page :=
  eight (fact a) (fact b) (fact c) (fact d) (fact e) (fact f) (fact g) (fact h)

/-- Unpack one saved clause, with one sign bit and thirteen address bits per literal. -/
def restore : ℕ → ℕ → Cl
  | 0, _ => Cl.nil
  | t+1, k =>
    if k = 0 then Cl.nil
    else
      let p := 1 <<< (k%8192)
      let v : Cl := if k.testBit 13 then ⟨0,p⟩ else ⟨p,0⟩
      v.union (restore t (k >>> 14))

def saved (z : ℕ) := restore 128 (z >>> 13)
def confirm (b : Bank) (z : ℕ) : Bool :=
  let c := b.get (z%8192)
  let s := saved z
  (s.p == c.p) && (s.n == c.n)

def writeBack (b : Bank) (z : ℕ) := insert (saved z) 13 (z%8192) b

theorem save_ok {A : ℕ → Prop} {b c : Bank} (hb : Bank.OK A b) (hc : Bank.OK A c)
    (zs : List ℕ) (hs : zs.all (confirm c) = true) : Bank.OK A (zs.foldl writeBack b) := by
  induction zs generalizing b with
  | nil => exact hb
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hs
    have hh := hs.1
    simp only [confirm,Bool.and_eq_true,beq_iff_eq] at hh
    have he : saved z = c.get (z%8192) := by
      exact congrArg₂ Cl.mk hh.1 hh.2
    apply ih _ hs.2
    unfold writeBack
    rw [he]
    exact insert_ok hb (Bank.get_ok hc _) _ _

def replay (b : Bank) : ℕ → ℕ → Cl
  | 0, k => b.get k
  | n+1, k =>
    if k < 8192 then b.get k
    else join (replay b n (k >>> 13)) (b.get (k % 8192))

theorem replay_ok {A : ℕ → Prop} {b : Bank} (h : Bank.OK A b) (n k : ℕ) :
    (replay b n k).Valid A := by
  induction n generalizing k with
  | zero => exact Bank.get_ok h _
  | succ n ih =>
    rw [replay]
    split
    · exact Bank.get_ok h _
    · exact join_ok (ih _) (Bank.get_ok h _)

def infer (b : Bank) (k : ℕ) : Bank :=
  insert (replay b 256 (k >>> 13)) 13 (k % 8192) b

theorem infer_ok {A : ℕ → Prop} {b : Bank} (h : Bank.OK A b) (L : List ℕ) :
    Bank.OK A (L.foldl infer b) := by
  induction L generalizing b with
  | nil => exact h
  | cons x xs ih => exact ih (insert_ok h (replay_ok h _ _) _ _)

def audit (p : Page) (s z : List ℕ) : Bool :=
  z.all (confirm (s.foldl infer p.table))

def advance (p : Page) (s z : List ℕ) (h : audit p s z = true) : Page :=
  ⟨z.foldl writeBack p.table, fun m =>
    save_ok (p.sound m) (infer_ok (p.sound m) s) z h⟩

theorem done (p : Page) (i : ℕ) (h : confirm p.table i = true) (hi : i < 8192) :
    UpToTwelve := by
  intro a b c d e f g h' i' j k l he hf
  by_contra bad
  have t := Bank.get_ok (p.sound (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
    (g:=g) (h:=h') (i:=i') (j:=j) (k:=k) (l:=l) ⟨he,hf,bad⟩) (i%8192)
  simp only [confirm,Bool.and_eq_true,beq_iff_eq] at h
  have q : saved i = p.table.get (i%8192) := congrArg₂ Cl.mk h.1 h.2
  have hz : i >>> 13 = 0 := by
    rw [Nat.shiftRight_eq_div_pow,show 2^13 = 8192 by rfl]
    omega
  rw [← q,saved,hz] at t
  exact Cl.empty _ t

end ShufTen.Cover

namespace ShufTen.Cover
def Q (u v : List ℕ) (k : ℕ) (h : S12.verify u v k = true) : Page :=
  pairOf ⟨u,v,mkU u v k h⟩
def S (u v : List ℕ) (k : ℕ) (h : Four.checkCode u v k = true) : Page :=
  pairOf ⟨u,v,Four.checkCode_sound u v k h⟩
/- Q checks the cuts and the guards of a two-block schedule. S checks
the four checkpoints of the path of prefix counts. Each constructor
contributes the original clause and its mirror image. -/
def r1 := eight (branch dummy (Q [518,408,1574,2457] [1197,2576,2961] 10442 rfl))
  (branch (Q [392,534,1448,2583] [1449,2064,2580] 22682 rfl) (Q [392,534,1448,2583] [2457,2065,532,2709,1064,1449] 45722 rfl))
  (branch (Q [1668,314,3717] [1701,1569,1827,2076,2205] 7022 rfl) (Q [132,266,1700,2331] [1701,516,2064,2330] 19982 rfl))
  (branch (Q [132,266,660,1322,2709] [1197,1065,266,1323,2064,2580,2709] 45902 rfl) (Q [945,3084] [3843,140] 1801 rfl))
  (branch (Q [1036,560,3213,945] [1056,140,2331,1827,2205,259] 7561 rfl) (Q [2072,1449,1701,2457,1057] [644,2331,3717] 8281 rfl))
  (branch (Q [2457,1056,1572] [2331,644,1700] 19801 rfl) (Q [1449,2064,2580] [3339,132,660] 22681 rfl))
  (branch (Q [264,2328,1449,1575,2457,1057] [516,3717,2457,129] 8101 rfl) (Q [2457,264,1056,1574] [2457,516,1572,129] 19621 rfl))
  (branch (Q [258,2072,1197,1827,2205,1057] [280,518,2457,3591] 7741 rfl) (Q [3213,1036,560,818] [2205,258,1056,1826,141] 15661 rfl))
def r2 := eight (branch (Q [3717,1540,314] [2205,1568,1826,133] 14221 rfl) (Q [282,516,1572,2709,2331,1701,2065] [1068,528,786,2709,1197,2835,133] 43021 rfl))
  (branch (Q [1701,2072,266,2330,1057] [3717,516,282] 17101 rfl) (Q [266,1056,1572,2205,2331,1701,2073] [516,1572,282,2709,1701,2331,645] 40141 rfl))
  (branch (Q [266,2064,2580,1197,1323,2709,1065] [532,266,3213,2709,3339,133] 45901 rfl) (Q [1540,312,3717] [1827,2140] 1652 rfl))
  (branch (Q [1540,312,3591,441] [1568,1890,66,2142] 4532 rfl) (Q [516,280,3591,441] [560,882,66,1036,3150] 3812 rfl))
  (branch (Q [516,280,1572,2331,1701] [2898,1068,66,528] 11012 rfl) (Q [264,3591,441] [378,66,1540,3654] 3452 rfl))
  (branch (Q [264,2328,1575,2457] [2394,2114,516,3654] 2012 rfl) (Q [264,532,3339,693] [3402,564,66,1032] 8492 rfl))
  (branch (Q [264,532,1320,1449,2582] [2064,2394,2130,2580,2646,1065,1323] 34412 rfl) (Q [264,532,1320,2583,1449] [1064,1386,66,2394,2130,532,2646] 22892 rfl))
  (branch (Q [2064,1575,2328,2457] [129,70,913,1134] 7410 rfl) (Q [1056,2072,1827,2205] [66,582,409,1638] 3810 rfl))
def r3 := eight (branch (Q [2064,1064,2835,1197] [66,393,598,1449] 21090 rfl) (Q [560,819,3084,3213] [322,141,1890] 8130 rfl))
  (branch (Q [2064,2331,1572,1701] [66,133,850,1197] 16770 rfl) (Q [1056,2072,2331,1572,1701] [66,645,346,1701] 11010 rfl))
  (branch (Q [1953,3843] [2142,1825] 1471 rfl) (Q [2050,945,3843] [3150,817] 751 rfl))
  (branch (Q [1064,2066,945,1449,2835,161] [2646,2064,264,1321] 11191 rfl) (Q [945,560,1036,3086,161] [1057,2072,2394,1827,258] 3811 rfl))
  (branch (Q [1036,560,945,3213,129] [1890,1056,2073,258] 21091 rfl) (Q [441,2050,516,3590,177] [561,3084,819,3150] 2011 rfl))
  (branch (Q [2200,1323,1575,2457,1059] [516,2394,3654] 4171 rfl) (Q [2072,2457,1449,1701,129,1185] [378,516,2049,3589,282] 15691 rfl))
  (branch (Q [1056,1572,2074,1449,1701,2331,1185] [2394,2064,516,1573] 9931 rfl) (Q [564,1032,3082,1449,693,3339,161] [2394,2072,1057,1573,266] 8491 rfl))
  (branch (Q [1449,2064,2580,129] [3081,2049,532,378,3339,630,266] 34411 rfl) (Q [1449,1064,2066,532,2582,161] [1065,2064,2580,2394,1323,2646,266] 22891 rfl))
def r4 := eight (branch (Q [532,160,1192,2331,2583,1449,2067] [1064,532,2394,1386,2646,266] 45931 rfl) (Q [532,1064,1449,2457,2709,129,2193] [1386,1064,532,2065,2581,266] 92011 rfl))
  (branch (Q [3843,188] [1701,66,3654] 9422 rfl) (Q [1827,2072,2204] [693,2114,3654] 9062 rfl))
  (branch (Q [1032,560,3465] [1575,2264] 962 rfl) (Q [1032,560,819,3212] [2136,2268,1059,1575] 6722 rfl))
  (branch (Q [1032,560,945,3086] [1057,1701,132,2072,2268] 3842 rfl) (Q [1032,560,945,3082] [2072,2142,129,1185,1701] 9602 rfl))
  (branch (Q [1032,560,3082,693,3339] [1701,2072,133,1057,2138] 21122 rfl) (Q [1032,560,3339,945] [1056,1638,70,2142,1185,1701] 8162 rfl))
  (branch (Q [1032,3339,560,692] [1701,1056,66,2138] 19682 rfl) (Q [528,3339,945] [630,70,1032,3150,161,693] 7802 rfl))
  (branch (Q [528,1064,2578,1197,2835] [2064,2709,133,1065,1197,2130,2646] 43082 rfl) (Q [528,1064,2835,1449] [2646,1064,70,161,1193] 17162 rfl))
  (branch (Q [528,2835,1064,1196] [693,165,1064,1197,66,2130,2646] 40202 rfl) (Q [3213,560,945] [259,204,1827] 3300 rfl))
def r5 := eight (branch (Q [3717,314] [133,1890,66] 4200 rfl) (Q [258,1701,3843] [1569,2205,2142,1701,2076] 9421 rfl))
  (branch (Q [2306,693,3843] [561,3213,3150,693,3084] 9061 rfl) (Q [258,1032,693,3213,819,133] [1056,1122,2073,1701,1638,2205,1572] 45241 rfl))
  (branch (Q [258,2064,2322,2709,1197,2835,133] [114,2049,3081,2709,630,3213,532] 43081 rfl) (Q [1064,258,2322,693,1197,2835,165] [2064,2130,1065,2709,2646,1197,2580] 40201 rfl))
  (branch (Q [945,3078] [3276,259] 3692 rfl) (Q [176,3591,945] [3276,291] 3332 rfl))
  (branch (Q [3591,264,440,3075] [161,1449,70,3150] 7652 rfl) (Q [1575,2064,264,2456,1059] [177,441,2118,3150] 7472 rfl))
  (branch (Q [2064,1827,140,2204,1057] [2051,3339,264,112,504] 3872 rfl) (Q [2064,264,1575,1449,2583,1057] [3465,2177,118] 16832 rfl))
  (branch (Q [1056,1575,2456] [2256,2520,1071] 6392 rfl) (Q [1056,264,2066,1449,2583] [1449,129,2064,393,2134] 16472 rfl))
  (branch (Q [1184,2583,1953] [1260,204,2268,291,1323] 7112 rfl) (Q [1056,2835,1953] [1134,78,2142,417,1449] 4232 rfl))
def r6 := eight (branch (Q [2583,1056,264,1448,2067] [1449,161,70,2134] 15752 rfl) (Q [1056,264,2583,2457,1575,2065] [129,1449,393,2193,2457,102,1134] 34472 rfl))
  (branch (Q [1449,264,2064,2582] [129,393,598,1449,70] 19710 rfl) (Q [392,1575,3465] [2520,1063] 451 rfl))
  (branch (Q [140,1827,3213] [2520,1059] 3331 rfl) (Q [644,1323,3717] [1059,2394,2268,1323,2136] 9091 rfl))
  (branch (Q [516,1449,3591] [132,1057,2331,2268,1323,2072] 7651 rfl) (Q [264,518,1449,3591] [129,1185,2457,2142,1449,2072] 4771 rfl))
  (branch (Q [516,266,1701,3339] [2394,1057,133,1189,2072] 22051 rfl) (Q [770,3843,172] [66,1056,2394,1449] 9811 rfl))
  (branch (Q [140,3843] [1120,2331,1512] 8371 rfl) (Q [264,518,1575,2456] [2118,177,3150,441] 3511 rfl))
  (branch (Q [1575,392,2456] [2256,1071,2520] 1351 rfl) (Q [1827,140,2204] [2128,1323,2520] 7111 rfl))
  (branch (Q [264,1449,518,2582] [1449,129,2064,2134] 9991 rfl) (Q [516,1701,266,2330] [133,2064,2130,1323,1197,2394,1065] 44551 rfl))
def r7 := eight (branch (Q [264,518,424,2583,1449] [1449,161,70,2134,1064] 8551 rfl) (Q [516,266,676,2331,1701] [165,66,2130,1386,1197,2394,1064] 43111 rfl))
  (branch (Q [264,518,1449,2457,1575,393] [102,129,2193,1449,1134,2457,1064] 22951 rfl) (Q [1827,2188] [2520,518] 3722 rfl))
  (branch (Q [1953,2062] [2520,519] 3362 rfl) (Q [528,2054,1197,945,3087,161] [259,2835,140,2268] 7682 rfl))
  (branch (Q [264,2050,1449,3591] [129,2457,516,2646] 9842 rfl) (Q [1449,264,2050,2582] [2646,129,532,393] 21362 rfl))
  (branch (Q [3087,160,528,944,2055] [291,819,204,2268] 7502 rfl) (Q [3087,784,944,2051] [417,945,78,2142] 6782 rfl))
  (branch (Q [534,264,424,3339,2583,1449,2051] [2646,161,532,70,425] 21182 rfl) (Q [3717,516,282,2049] [133,2709,528,2835,786,98,882] 22982 rfl))
  (branch (Q [1953,2072] [519,1575,472] 3720 rfl) (Q [2961,1036,2049] [259,204,787] 7680 rfl))
  (branch (Q [528,2961,2049,3213] [259,204,787] 22080 rfl) (Q [2457,518,2065,280,1574] [129,70,913,1134] 3900 rfl))
def r8 := eight (branch (Q [280,2457,2049,518,3591] [129,70,913] 21180 rfl) (Q [264,1449,1057,1575,2328,2457] [129,582,1638,409] 8220 rfl))
  (branch (Q [2205,2049,770,3843] [66,913] 20820 rfl) (Q [1197,1057,258,1827,2072,2205] [66,582,1638,409] 7860 rfl))
  (branch (Q [3717,282,2049,516] [66,133,850] 43140 rfl) (Q [280,1542,2457,3591] [2177,630,2961] 8401 rfl))
  (branch (Q [528,1164,819,3213] [258,2898,2268,2128] 4621 rfl) (Q [1668,315,3717] [2898,2772,2128] 10381 rfl))
  (branch (Q [528,1036,945,3087] [140,259,2835,2268,2064] 3901 rfl) (Q [1032,532,1449,2583] [2772,132,267,2064] 21181 rfl))
  (branch (Q [784,1038,945,3087] [385,2961,2142,2064] 2461 rfl) (Q [1288,534,1449,2583] [2646,129,393,2064] 19741 rfl))
  (branch (Q [528,1036,786,1197,2835] [2898,258,141,2064] 11101 rfl) (Q [3591,408] [1008,1036] 3752 rfl))
  (branch (Q [1056,140,2331,1827,2205,259] [518,1638,280,504] 7712 rfl) (Q [560,1036,3213,945,129] [140,1260,1056,259,1827] 3932 rfl))
def r9 := eight r1
  r2
  r3
  r4
  r5
  r6
  r7
  r8
def r10 := eight (branch (Q [1064,258,786,2205,1197,2835,141] [264,1386,1320,393,1449,534,630] 44612 rfl) (Q [528,2961,2049,3213] [259,1228,819] 4830 rfl))
  (branch (Q [2205,2049,770,3843] [66,1102,945] 3570 rfl) (Q [3717,282,2049,516] [66,133,1165,882] 8610 rfl))
  (branch (Q [2331,1120,1890] [518,408,1575,2457] 4687 rfl) (Q [1036,3087,96,624,882] [258,140,1827,2205] 3787 rfl))
  (branch (Q [528,2835,2051,3087,624,882] [258,1164,819,3213] 2347 rfl) (Q [2331,2067,532,2583,96,1128,1386] [132,266,660,1323,2709] 22867 rfl))
  (branch (Q [3654,3843] [189,3843] 909 rfl) (Q [1068,528,785,2646,1134,2835,70] [140,2268,2064,1323,1197,2835,1065] 21069 rfl))
  (branch (Q [564,1032,1289,3150,630,3339,70] [132,2268,2072,1323,1701,2331,1057] 10989 rfl) (Q [1032,3402,882,322] [264,2394,2328,1449,1575,2457,1057] 9909 rfl))
  (branch (Q [560,1036,3150,882,66] [258,2394,2072,1197,1827,2205,1057] 8469 rfl) (Q [1540,3654,378,66] [2142,2076,1701,1827,2205,1569] 5589 rfl))
  (branch (Q [516,3654,2394,66] [3150,3084,693,819,3213,561] 17109 rfl) (Q [2050,945,3843] [3087,945] 1446 rfl))
def r11 := eight (branch (Q [3074,441,3843] [3591,441] 726 rfl) (Q [2330,1197,1056,1826] [280,2394,2646,2457,518,1575] 19266 rfl))
  (branch (Q [1032,3338,1197,818] [264,1449,393,2394,2457,1575] 16386 rfl) (Q [1036,3086,1197,693,560,818] [1197,141,2394,2205,258,1827] 15666 rfl))
  (branch (Q [3717,98] [2076,1827,2205] 732 rfl) (Q [1701,133,2709,98,1638] [2832,1071,2961] 2532 rfl))
  (branch (Q [1056,1701,133,2205,1122,1638] [516,2328,1575,2457] 2352 rfl) (Q [693,133,1032,3213,98,630] [264,2328,1575,2457] 1992 rfl))
  (branch (Q [2709,1064,133,98,1130] [264,2580,1323,2709] 5592 rfl) (Q [1056,2072,1701,2142] [129,645,346,1701] 8473 rfl))
  (branch (Q [3717,126] [1824,2205] 1270 rfl) (Q [133,3213,560,693,70,3150] [1056,2072,1953] 8470 rfl))
  (branch (Q [513,2268,3717] [819,3213] 1634 rfl) (Q [252,513,2050,3587,92] [1197,945,3087,161] 7394 rfl))
  (branch (Q [252,3074,3587,76] [1701,441,3591,161] 6674 rfl) (Q [2268,2072,1058,1571,76] [280,2394,2050,693,441,3591,177] 3794 rfl))
def r12 := eight (branch (Q [1260,1064,529,2066,2579,76] [264,2394,2066,693,1449,2583,161] 45554 rfl) (Q [2268,1570,68] [2142,2050,945,3843] 3434 rfl))
  (branch (Q [132,1827,3717] [2205,1827] 1451 rfl) (Q [1827,2072,2204,1058] [693,517,2394,3591,280,441] 7571 rfl))
  (branch (Q [2204,1827,1570] [945,769,2142,3843] 7391 rfl) (Q [3212,819,562] [441,257,3150,3843] 6671 rfl))
  (branch (Q [1196,2835,528,164,2578] [1449,257,945,785,2142,2835] 45551 rfl) (Q [2708,1323,2064,1066] [441,265,3150,2646,3339,532,693] 34391 rfl))
  (branch (Q [3213,354] [2072,1827,2457] 1817 rfl) (Q [1323,196,3276] [1827,2072,2204] 4697 rfl))
  (branch (Q [3339,265,1449,70,3150] [1953,2078] 2537 rfl) (Q [189,2370,3402] [1032,945,3082] 5237 rfl))
  (branch (Q [1323,265,2064,2457,70,1134] [528,945,3086] 1997 rfl) (Q [1197,141,2205,354,1386] [2576,1323,2961] 4157 rfl))
  (branch (Q [1449,2066,265,70,2134] [528,1449,2582] 5597 rfl) (Q [1323,267,2066,2331,68,228,1260] [528,2578,1323,1197,2835,1065] 22877 rfl))
def r13 := eight (branch (Q [2064,258,1197,2205,1064,1386] [385,78,913,1134] 45198 rfl) (Q [393,2457,1056,1449,78,2142] [2064,1953] 16935 rfl))
  (branch (Q [132,3213,378] [1568,2205,258,2073,1826] 1995 rfl) (Q [132,3339,252] [1568,2205,2073,2331,1701] 5595 rfl))
  (branch (Q [132,267,2331,1056,1323,204,2268] [2064,1701,1569,1827,2205] 34395 rfl) (Q [1025,504,3465] [1575,2457] 1639 rfl))
  (branch (Q [378,1025,132,3205,120] [258,1827,2205] 7399 rfl) (Q [164,1025,3075,378,252,3339,120] [258,1701,2331] 21799 rfl))
  (branch (Q [504,176,2054,3079,88] [132,1323,819,3213,291] 3799 rfl) (Q [164,2066,2394,1386,1260,72,1128] [258,2394,2322,693,1197,2835,165] 91999 rfl))
  (branch (Q [392,1575,3465] [2457,1575] 736 rfl) (Q [2440,567,3465] [3465,567] 376 rfl))
  (branch (Q [3591,176,440,2054] [1323,1033,132,3213,561,819] 7576 rfl) (Q [3591,2050,264,440] [1449,1033,3087,945] 4696 rfl))
  (branch (Q [1575,264,2064,2456] [2646,3087,528,945] 3976 rfl) (Q [2456,1575,1058,264] [945,513,2142,3591] 3796 rfl))
def r14 := eight (branch (Q [1448,2583,2066,264] [945,529,2142,2583,1449] 22876 rfl) (Q [2205,866] [2064,1827,2961] 922 rfl))
  (branch (Q [132,2709,529,819,204,2268] [1827,258,2064,2204] 2362 rfl) (Q [2835,785,945,78,2142] [1953,2078] 1282 rfl))
  (branch (Q [2835,164,529,76,236] [258,2322,1827,1197,2835,1057] 5602 rfl) (Q [2583,533,164,693,72,330,2394] [1701,2066,266,2330,1057] 22882 rfl))
  (branch (Q [518,2457,2646] [2064,1953] 21980 rfl) (Q [392,2457,630] [1056,2457,516,2065,1572] 3980 rfl))
  (branch (Q [258,140,2205,882] [1056,2457,518,2065,1574] 3800 rfl) (Q [258,140,2835,2268] [2064,264,1449,1057,1575,2328,2457] 45560 rfl))
  (branch (Q [132,2205,882] [1056,2205,770,2065,1826] 3440 rfl) (Q [132,2835,252] [1056,2205,2065,258,2835,1197] 10640 rfl))
  (branch (Q [1008,2961] [1071,2961] 924 rfl) (Q [630,392,2441,112] [516,1575,2457] 6684 rfl))
  (branch (Q [882,290,140,2189,112] [264,518,1575,2457] 3804 rfl) (Q [298,132,2181,756,378,2709,112] [516,266,1323,2709] 21084 rfl))
def r15 := eight (branch (Q [2050,264,2646,504,80] [516,1449,3591] 16404 rfl) (Q [3087,528,160,944] [140,2205,1057,1827] 3981 rfl))
  (branch (Q [3087,784,944] [2079,1953] 2541 rfl) (Q [944,3087,2054,528] [1827,1025,140,3213] 3801 rfl))
  (branch (Q [2960,1071] [2142,3087,945] 2001 rfl) (Q [1197,592,1008] [2188,1323,819,3213,291] 4707 rfl))
  (branch (Q [132,786,1197,882] [3213,786,2049,258,3081] 45205 rfl) (Q [3906] [3906] 37 rfl))
  (branch (Q [1036,816,3087,882] [1890,1056,2073] 4717 rfl) (Q [516,280,1572,2331,1638] [528,882,98,1068,1134,2577,2835] 11017 rfl))
  (branch (Q [264,2328,1575,2394] [378,516,114,2049,3589] 2017 rfl) (Q [264,2328,1638,2394] [2331,2051,516,3591,112,378] 7777 rfl))
  (branch (Q [264,1572,2331,1638] [378,98,1572,516,1638,2065,2331] 10657 rfl) (Q [264,532,3402] [567,3144,3402] 2737 rfl))
  (branch (Q [264,532,3339,630] [1032,1386,98,564,630,3081,3339] 8497 rfl) (Q [3843,126] [66,1824,1890] 935 rfl))
def r16 := eight (branch (Q [2205,2076,1570,1827] [3843,92] 3276 rfl) (Q [945,1036,560,3086] [1056,76,2331,1827,2142,259] 7596 rfl))
  (branch (Q [945,528,2050,3086] [1032,1100,3339,819,3150,259] 4716 rfl) (Q [528,945,1197,1068,2578,2835] [2835,76,1064,1132,259] 21996 rfl))
  (branch (Q [2457,516,2064,1574] [528,68,2835,3150] 9756 rfl) (Q [2457,2072,1058,1574] [580,2331,3654] 8316 rfl))
  (branch (Q [1826,2078] [769,2142,3843] 3096 rfl) (Q [818,3086] [257,3150,3843] 1656 rfl))
  (branch (Q [3086,945,816] [2142,257,1056,1825,78] 7416 rfl) (Q [784,945,2834,1070] [1064,257,785,2142,1134,2835,78] 21816 rfl))
  (branch (Q [314,3590] [3654,3843] 936 rfl) (Q [264,1449,1056,2330,1574] [516,1572,281,2646,1638,2331,582] 19656 rfl))
  (branch (Q [264,2457,2064,1322,2582] [532,265,3150,2646,3339,70] 22536 rfl) (Q [1197,1056,2330,1826] [280,2394,2646,1638,66,582] 19296 rfl))
  (branch (Q [1032,1197,3338,818] [264,1056,2394,1638,66] 16416 rfl) (Q [2205,2064,1322,2834] [264,3402,2646,66] 22176 rfl))
def r17 := eight (branch (Q [516,693,2330,3590,2050] [560,1036,3150,882,66] 8496 rfl) (Q [2205,2072,1322,1574,2330,1058] [516,3654,2394,66] 17136 rfl))
  (branch (Q [2330,1701,1056,1572] [2394,516,1572,66] 40176 rfl) (Q [312,3591,378] [1638,129,3717] 787 rfl))
  (branch (Q [3654,378] [3717,98] 3667 rfl) (Q [1568,1890,2077] [1638,2064,70,2193] 4027 rfl))
  (branch (Q [1824,2079,1890] [1638,129,2193] 2587 rfl) (Q [1568,2142,1890] [1701,133,2709,98,1638] 8347 rfl))
  (branch (Q [1568,2394] [1701,66,2130] 22747 rfl) (Q [3080,630,3402] [3717,122] 3127 rfl))
  (branch (Q [1032,560,882,3085] [1638,2072,70,1058,2201] 3847 rfl) (Q [1032,560,882,3084] [2072,2205,66,1122,1638] 9607 rfl))
  (branch (Q [1032,560,3084,819,3150] [1058,1638,68,2072,2268] 21127 rfl) (Q [1032,816,3087,882] [1638,1056,129,2201] 2407 rfl))
  (branch (Q [1032,560,3150,882] [1056,1701,133,2205,1122,1638] 8167 rfl) (Q [1032,560,3402] [1701,1056,66,2138] 22567 rfl))
def r18 := eight r10
  r11
  r12
  r13
  r14
  r15
  r16
  r17
def r19 := eight (branch (Q [528,816,3087,882] [630,1032,102,129,3209] 2047 rfl) (Q [528,3150,882] [693,133,1032,3213,98,630] 7807 rfl))
  (branch (Q [2576,1134,2898] [2709,2181,3213,114,630] 7087 rfl) (Q [528,1064,1386,2581] [2064,2646,70,1066,1134,2193,2709] 8527 rfl))
  (branch (Q [528,1064,1386,2580] [2709,2064,66,1130] 20047 rfl) (Q [528,1064,2580,1323,2646] [2772,1066,68,2064] 43087 rfl))
  (branch (Q [528,1064,2646,1386] [2709,1064,133,98,1130] 17167 rfl) (Q [3843,378] [70,1568,1638,133] 1865 rfl))
  (branch (Q [2576,1386] [385,78,913,1134] 19865 rfl) (Q [3087,624,882] [322,141,1890] 3125 rfl))
  (branch (Q [3591,120,378] [133,1890,66] 1685 rfl) (Q [2064,1575,2136,2394] [133,850,1197,66] 7445 rfl))
  (branch (Q [1056,2072,2394,1573] [645,346,1701] 3845 rfl) (Q [2072,2205,258,1314,1827] [2050,88,693,3591,252,517] 7626 rfl))
  (branch (Q [1056,1701,2205,2076,1314,1827] [2064,2136,2709,1575,2268,517] 4746 rfl) (Q [693,1032,3213,3084,290,819] [1058,72,2136,1575,2268] 4026 rfl))
def r20 := eight (branch (Q [2709,1064,2068,290,1322] [2709,2064,72,1130] 11226 rfl) (Q [3590,314] [1537,252,3717] 3126 rfl))
  (branch (Q [1574,2330] [513,2268,3717] 1686 rfl) (Q [1568,1701,1826,2078] [2268,2064,513,1571] 4566 rfl))
  (branch (Q [560,693,1322,818,3086,290] [2268,2072,1058,1571,76] 3846 rfl) (Q [528,2709,2052,818,3086] [3276,3080,563] 2406 rfl))
  (branch (Q [189,1826,3590] [2268,1570,68] 3486 rfl) (Q [1826,2205,2068] [2576,2772,1134,68] 10686 rfl))
  (branch (Q [882,3085] [3150,257,3465] 817 rfl) (Q [882,3084] [3465,70] 3697 rfl))
  (branch (Q [3588,315,3654] [3276,259] 5137 rfl) (Q [3076,378,3654] [3339,68,3276] 10897 rfl))
  (branch (Q [816,3087,882] [1134,385,3465] 457 rfl) (Q [304,3150,882] [3465,102] 3337 rfl))
  (branch (Q [2064,1638,2898] [3213,370] 1717 rfl) (Q [2064,516,2580,1638,1323,2646,1058] [2050,3150,76,180,252,2307,3339] 11077 rfl))
def r21 := eight (branch (Q [2064,1638,1386,2646,1058] [3339,2050,68,244] 22597 rfl) (Q [1056,1890,2076] [1323,265,2064,2457,70,1134] 7837 rfl))
  (branch (Q [1056,513,2068,1827,2142] [258,1386,72,2064,2268] 16477 rfl) (Q [1056,2580,1323,2646] [1134,76,2196,2064,2268,259,1323] 10717 rfl))
  (branch (Q [1312,2142,1890] [1449,393,2457,102,1134] 7117 rfl) (Q [1056,2646,1890] [1197,141,2205,354,1386] 4237 rfl))
  (branch (Q [2142,1056,513,1825,2070] [290,1386,72,1260,204,2268] 15757 rfl) (Q [2646,516,1056,1321] [132,1260,204,2196,2268,291,1323] 9997 rfl))
  (branch (Q [2646,1056,1320] [1323,196,2260] 21517 rfl) (Q [3843,882] [78,1056,1134,393] 3695 rfl))
  (branch (Q [3339,112,882] [393,1638,70] 3335 rfl) (Q [882,3081] [1638,393] 1895 rfl))
  (branch (Q [882,3085] [1890,141,258] 1715 rfl) (Q [3843,513,124] [258,204,1056,1260] 8195 rfl))
  (branch (Q [126,3585,3843] [258,140,1827,1260] 5315 rfl) (Q [3339,516,3075,628] [132,204,1056,1260,267] 7835 rfl))
def r22 := eight (branch (Q [3402,3138,3654] [267,1701,1056,1323,132,204] 21515 rfl) (Q [72,3402,3074,3591] [132,330,1056,1323,204] 20075 rfl))
  (branch (Q [3339,3075,517,3591,120,378] [132,330,1056,1386] 17195 rfl) (Q [3465,264,550] [2457,1126] 816 rfl))
  (branch (Q [3717,516,298] [1122,2331,2205,1386,2073] 9456 rfl) (Q [1197,770,3843] [1120,2331,1512] 10896 rfl))
  (branch (Q [3213,2060,818] [3465,114] 3336 rfl) (Q [516,441,312,2566,3591] [132,112,1323,3213,378,1033] 7656 rfl))
  (branch (Q [189,2818,3843] [112,1449,3339,504,1033] 10536 rfl) (Q [264,2064,2457,2328,518,1575] [2054,80,240,3087,504] 4056 rfl))
  (branch (Q [516,2064,2709,2580,266,1323] [3339,2050,80,244] 21336 rfl) (Q [1449,264,2457,2328,550,1575] [2256,1071,2520] 2616 rfl))
  (branch (Q [1197,2205,2076,802,1827] [2128,1323,2520] 8376 rfl) (Q [264,2582,1574,2330,518] [504,176,2054,3079,88] 3876 rfl))
  (branch (Q [1056,1197,1826,2078] [2520,2064,1059] 8196 rfl) (Q [1056,1701,516,1322,2582] [2064,2196,1059,2394,2268,1323,2136] 19716 rfl))
def r23 := eight (branch (Q [693,516,1322,3590] [1058,1386,2394,2268,72,2136] 19356 rfl) (Q [516,3338,693] [2394,1056,1188,72] 45276 rfl))
  (branch (Q [1574,2457,264,2328] [2192,2520,1134,72] 5676 rfl) (Q [3906] [3024] 127 rfl))
  (branch (Q [2312,630,3402] [2709,72,2520] 10927 rfl) (Q [1890,2076] [2961,78] 3367 rfl))
  (branch (Q [1032,3084,1386,819,3150,290] [2520,264,519] 4807 rfl) (Q [2060,1386,882,3150,290] [2583,328,2520] 10567 rfl))
  (branch (Q [529,2052,3084,819,3150] [2268,258,88,771] 4087 rfl) (Q [528,2052,882,3150] [258,2835,72,2268] 9847 rfl))
  (branch (Q [1033,2052,2580,378,1323,2646,298] [2772,266,80] 45847 rfl) (Q [3150,1036,529,817,2054] [2268,290,88,140,803] 3907 rfl))
  (branch (Q [3906] [913,1071,94] 9485 rfl) (Q [1890,2073] [1638,409,518] 3365 rfl))
  (branch (Q [3906] [409,1575,518,598] 9125 rfl) (Q [2835,1036,2051,529,1132] [258,140,220,787] 3905 rfl))
def r24 := eight (branch (Q [1036,1134,2049,2577,2835] [258,140,1827,252,771] 9665 rfl) (Q [528,882,98,1134,2577,2835] [258,1260,787,140] 8225 rfl))
  (branch (Q [528,2898,2114,3150] [258,787,1197,140,220] 19745 rfl) (Q [528,2835,2051,1037,3087,624,882] [258,140,850] 11105 rfl))
  (branch (Q [882,528,2049,3085] [258,140,786,1197,882] 22625 rfl) (Q [2331,1540,2051,1636] [132,220,787] 3545 rfl))
  (branch (Q [378,98,516,1638,2065,2331] [132,1260,787] 7865 rfl) (Q [3402,3138,3654] [283,1701,644,724] 18665 rfl))
  (branch (Q [1701,66,3654] [2076,1827,2142] 762 rfl) (Q [693,2114,3654] [3084,819,3150] 402 rfl))
  (branch (Q [3591,240] [1036,882,3150] 1842 rfl) (Q [1701,2072,133,2138] [516,280,378,3589] 3822 rfl))
  (branch (Q [1701,1056,66,2138] [516,2328,1575,2394] 2382 rfl) (Q [1056,1701,133,2205,1122,1638] [516,280,1638,2329] 11022 rfl))
  (branch (Q [693,1032,165,66,3146] [264,2328,1575,2394] 2022 rfl) (Q [693,133,1032,3213,98,630] [264,1638,2329] 10662 rfl))
def r25 := eight (branch (Q [2583,2055,3087,240,756] [1288,630,3402] 4182 rfl) (Q [2709,2181,3213,114,630] [1288,630,3337] 9942 rfl))
  (branch (Q [2064,2709,133,1197,2130,2646] [264,532,630,3337] 8502 rfl) (Q [693,165,1064,1197,66,2130,2646] [264,2580,1323,2646] 5622 rfl))
  (branch (Q [2709,1064,133,98,1130] [264,532,1386,2581] 22902 rfl) (Q [3591,252] [66,1824,1890] 943 rfl))
  (branch (Q [3717,126] [1953,1890] 583 rfl) (Q [2064,1701,2142] [913,1071,850] 6343 rfl))
  (branch (Q [3080,693,3150] [393,1056,1575,330] 9223 rfl) (Q [2064,2394,2205,1638] [129,70,913,1134] 15703 rfl))
  (branch (Q [1056,2394,2072,2205,1638] [129,582,409,1638] 9943 rfl) (Q [3717,126] [2079,1824,1890] 220 rfl))
  (branch (Q [133,2205,1568,1701,70,2142] [2064,1827,2142] 6700 rfl) (Q [133,3213,560,693,70,3150] [1056,2072,1827,2142] 3820 rfl))
  (branch (Q [882,693,66,3150] [1056,2072,2142,1825] 3460 rfl) (Q [641,2142,3717] [3087,882] 3104 rfl))
def r26 := eight (branch (Q [129,3150,3717] [3591,378] 1664 rfl) (Q [129,528,657,2646,1134,2709,70] [2268,2064,1323,2835,1066,1134] 21104 rfl))
  (branch (pairOf ⟨[129,1056,2142,1638,2205,70],[2772,2064,2331,1638],q16784⟩) (Q [129,1032,1161,3150,630,3213,70] [2268,2072,1323,2331,1058,1638] 11024 rfl))
  (branch (Q [66,3150,689] [2457,2072,1134,2142,1058,1827] 3464 rfl) (Q [66,3654,185] [2205,2076,1638,2142,1570,1827] 2024 rfl))
  (branch (Q [66,3654,153] [3213,3084,630,3150,562,819] 7784 rfl) (Q [66,2646,137,1193] [2457,2064,2709,2580,1134,2646,1066,1323] 45224 rfl))
  (branch (Q [578,2205,3654] [882,3150] 7064 rfl) (Q [1064,66,594,2205,1197,2646,141] [264,2457,2064,1386,2646] 44504 rfl))
  (branch (Q [66,528,594,2709,1197,2646,133] [2205,2064,1386,2898] 43064 rfl) (Q [66,1056,2205,1701,2142,133] [516,2709,2064,1638,2394] 34424 rfl))
  (branch (Q [66,1032,1098,3213,693,3150,133] [2205,2072,1386,1638,2394,1058] 22904 rfl) (Q [66,3213,2709,3150,133] [3213,3080,630,3402] 45944 rfl))
  (branch (Q [1953,3717] [2079,1890] 2921 rfl) (Q [2052,945,3717] [3087,882] 1481 rfl))
def r27 := eight r19
  r20
  r21
  r22
  r23
  r24
  r25
  r26
def r28 := eight (branch (Q [528,2580,945,129,2709,1068] [1323,259,2268,2835,76,1134] 22001 rfl) (Q [2580,441,129,2205,1572] [528,2772,2835,68,1134] 21281 rfl))
  (branch (Q [816,3086,945] [1134,78,2457,2142,257,1827] 7421 rfl) (Q [312,3590,441] [1638,70,2205,2142,1827] 6701 rfl))
  (branch (Q [312,3590,441,2052] [630,70,1036,3213,3150,819] 3821 rfl) (Q [2205,2068,818,1322,2582,1064,1197] [264,1386,66,2457,2646] 45221 rfl))
  (branch (Q [1197,322,3402] [2328,1575,2394] 407 rfl) (Q [3339,228] [2072,1638,2394] 1847 rfl))
  (branch (Q [3213,66,354] [1890,2077] 2567 rfl) (Q [1323,196,3276] [1890,2076] 5447 rfl))
  (branch (Q [3213,137,1449,70,3150] [2076,1638,1827,2142,1570] 11207 rfl) (Q [2052,3213,137,441,2118,3150] [1032,3084,630,819,3150,562] 11027 rfl))
  (branch (Q [1197,2064,141,66,2386] [528,882,3085] 2027 rfl) (Q [1197,137,2064,2457,70,1134] [528,3084,819,3150] 10667 rfl))
  (branch (Q [1323,267,2331,228,1260] [2576,1134,2898] 4187 rfl) (Q [288,1449,137,2205,354,1386] [528,1134,257,2833,1066] 8507 rfl))
def r29 := eight (branch (Q [1449,2068,137,70,2134] [528,2580,1134,1323,2646,1066] 22907 rfl) (Q [3213,378] [1701,258,1890] 948 rfl))
  (branch (Q [2064,1197,2394] [661,1323,258,850] 6708 rfl) (Q [882,189,3402] [133,330,1701,258] 8148 rfl))
  (branch (Q [1056,1638,2331,1323,2072,2268] [834,157,1890] 10668 rfl) (Q [3465,126] [1764,259] 2748 rfl))
  (branch (Q [2064,1449,2142] [724,1323,259] 14268 rfl) (Q [1056,2457,1449,2072,2142] [771,220,1827] 8508 rfl))
  (branch (Q [2064,1449,2457,1064,1134] [204,787,1260,259] 43068 rfl) (Q [3213,378] [2331,1568,1890] 405 rfl))
  (branch (Q [141,2205,1056,1197,330,2394] [2064,1827,2394] 7605 rfl) (Q [3213,3402] [1056,1827,2072,2394] 4725 rfl))
  (branch (Q [393,2457,1056,1449,78,2142] [2064,1827,2140] 15705 rfl) (Q [3465,3150] [1056,1827,2072,2140] 9945 rfl))
  (branch (Q [2331,265,1638,1449,70,2142] [2064,2142,1569,1827] 14265 rfl) (Q [3339,265,630,441,70,3150] [1056,2072,2142,1569,1827] 8505 rfl))
def r30 := eight (branch (Q [1323,265,2646,2457,70,1134] [2064,1064,1134,2577,2835] 43065 rfl) (Q [129,2394,3465] [3339,630] 1669 rfl))
  (branch (Q [378,129,2052,3205,90] [1323,3087,290,882] 7429 rfl) (Q [129,1386,2068,2197,74] [2268,2068,819,2583,290,1386] 45589 rfl))
  (branch (Q [66,1185,2142,1449] [2709,2068,378,2142,290,1827] 20749 rfl) (Q [66,3402,177] [2457,2328,1134,2394,1062,1575] 7789 rfl))
  (branch (Q [66,177,1386,3150,441,1098] [2205,2076,1386,2142,1314,1827] 19309 rfl) (Q [66,2052,145,3150,441] [1032,3213,3084,1386,3150,290,819] 16429 rfl))
  (branch (Q [66,2193,1134,2457] [2709,2052,3213,3084,378,3150,306,819] 10669 rfl) (Q [1090,441,3402] [1638,2394] 7069 rfl))
  (branch (Q [441,66,2052,3142,153] [1386,882,3150,290] 15709 rfl) (Q [264,1701,3465] [2331,1638] 1486 rfl))
  (branch (Q [2312,693,3465] [3339,630] 766 rfl) (Q [3717,312,2052] [1323,1035,3087,882] 9406 rfl))
  (branch (Q [2328,1701,1060] [819,515,2268,3591,88,378] 7606 rfl) (Q [1320,264,2328,693,129,2457] [2520,2835,72,1134] 11206 rfl))
def r31 := eight (branch (Q [1320,2709,2068] [819,531,2268,2583,72,1386] 45766 rfl) (Q [564,3338,693,264] [1134,74,2457,2394,1575] 3826 rfl))
  (branch (Q [441,264,1574,3338] [1638,66,2394] 3466 rfl) (Q [3590,441,296] [1890,66,2142] 20746 rfl))
  (branch (Q [1574,2457,2064,2328] [528,882,66,2709,3150] 16426 rfl) (Q [2457,66,2898] [630,3337] 772 rfl))
  (branch (Q [2961,78] [3084,378,819,3150,306] 4732 rfl) (Q [2457,548,145,614] [1134,2064,513,2833,1062] 3832 rfl))
  (branch (Q [264,2457,145,693,330,2394] [517,2064,2328,1134,1575,2394,1062] 11032 rfl) (Q [2205,145,288,945,74,2142] [264,2328,1386,1575,2394,1058] 10672 rfl))
  (branch (Q [2709,657,945,78,2142] [2076,1386,1827,2142,1314] 9952 rfl) (Q [2205,882] [1197,770,1890] 1673 rfl))
  (branch (Q [2961,126] [1260,258,771] 5273 rfl) (Q [2961,2064,2142] [220,1827,258,771] 16793 rfl))
  (branch (Q [516,2067,441,2331,176,756] [771,1260,76] 7793 rfl) (Q [516,2193,2457,630] [1260,513,771] 4913 rfl))
def r32 := eight (branch (Q [3402,2050,2583,504] [1197,330,1056,582,1323] 20033 rfl) (Q [2205,882] [2835,1056,1890] 770 rfl))
  (branch (Q [2961,2142] [1827,2064,2136] 19850 rfl) (Q [2835,785,1134,945,78,2142] [2064,2394,1057,1827] 16970 rfl))
  (branch (Q [516,441,281,2331,756] [1056,2835,76,2066,1132] 3830 rfl) (Q [516,2457,2772] [2064,1827,76,1058,2140] 21110 rfl))
  (branch (Q [516,2457,630] [2835,513,1056,1132] 2390 rfl) (Q [516,2457,2646] [1827,513,2064,2140] 19670 rfl))
  (branch (Q [516,2331,281,1638,441,582,2646] [2064,2142,1569,1827] 16790 rfl) (Q [264,2457,630] [2331,516,2067,1056,1636] 2030 rfl))
  (branch (Q [264,2457,2646] [1323,516,1059,2064,2644] 19310 rfl) (Q [264,693,533,2583,504] [1056,72,2394,2066,2583,1128,1386] 8510 rfl))
  (branch (Q [264,2709,2520] [2064,72,1386,1058,1575,2136,2394] 43070 rfl) (Q [264,2709,378] [2331,2067,517,2583,1056,1128,1386] 5630 rfl))
  (branch (Q [264,2709,2394] [1323,1059,517,1575,2064,2136,2394] 40190 rfl) (Q [120,3591,252] [1701,66,3654] 792 rfl))
def r33 := eight (branch (Q [2136,1575,2268] [693,2114,3654] 432 rfl) (Q [2072,1701,2268] [756,2051,3591] 3312 rfl))
  (branch (Q [1632,2079,1764] [1701,66,2130] 2592 rfl) (Q [1568,2205,66,1634,2076] [129,2709,98,1638] 16992 rfl))
  (branch (Q [1568,2205,2142,1701,2076] [129,1638,70,2646,1701] 45792 rfl) (Q [3080,756] [66,3717] 4572 rfl))
  (branch (Q [3080,693,630,3213,564] [129,3654] 21852 rfl) (Q [1032,560,756,3083] [66,1701,2072,133,2138] 3852 rfl))
  (branch (Q [1032,560,3081,630,3213] [129,1638,2072,70,2201] 21132 rfl) (Q [1032,624,3087,756] [1701,1056,66,2138] 2412 rfl))
  (branch (Q [1032,560,3276] [66,1056,1701,133,2205,1122,1638] 11052 rfl) (Q [1032,560,3213,3150,693,3084] [129,1056,1638,70,2142,1185,1701] 45612 rfl))
  (branch (Q [528,624,3087,756] [693,1032,165,66,3146] 2052 rfl) (Q [528,3213,3150,693,3084] [129,630,70,1032,3150,693] 45252 rfl))
  (branch (Q [1197,2576,2642] [630,2177,3209] 18612 rfl) (Q [2576,1197,66,2642,1068] [129,2709,2181,3213,114,630] 15732 rfl))
def r34 := eight (branch (Q [2576,1260] [66,2709,2181,3213,630] 9972 rfl) (Q [528,1064,1260,2579] [66,2064,2709,133,1197,2130,2646] 8532 rfl))
  (branch (Q [528,1064,2577,1134,2709] [129,2064,2646,70,1134,2193,2709] 43092 rfl) (Q [528,1128,2583,1260] [693,165,1064,1197,66,2130,2646] 5652 rfl))
  (branch (Q [528,2709,1064,1130] [630,102,1064,1134,129,2193,2709] 40212 rfl) (Q [3654,252] [133,1568,1701,70] 1870 rfl))
  (branch (Q [560,3276] [322,141,1890] 8350 rfl) (Q [2576,1260] [322,141,850,1197] 19870 rfl))
  (branch (Q [1568,2268] [771,220,1827,68] 2410 rfl) (Q [1568,2142,129,2076,1697] [771,220,1827] 2050 rfl))
  (branch (Q [2064,1064,1197,2578,2646] [393,598,1449,70] 43090 rfl) (Q [2457,2072,1060,1701] [3591,216] 3671 rfl))
  (branch (Q [1572,129,2076,1701] [515,2268,3591] 3311 rfl) (Q [564,129,3084,693] [3276,3591] 1871 rfl))
  (branch (Q [441,2580,129,1572,2205] [528,2772,1260,196] 21311 rfl) (Q [441,2580,3084,129,2052,3213] [1032,3276,756,196] 11231 rfl))
def r35 := eight (branch (Q [816,3086,945] [2142,129,1056,1697,78] 7451 rfl) (Q [2328,1574,2457,2064] [129,3150,528,657,70] 9611 rfl))
  (branch (Q [1320,2582,1449,2068] [129,2646,1064,1193,70] 45611 rfl) (Q [1826,2205,2068] [66,657,1134,2709] 20771 rfl))
  (branch (Q [2330,2072,1197,2205,1060,1574] [66,3654,153] 7811 rfl) (Q [2834,1197,2064,1068] [66,137,2646,3213] 22211 rfl))
  (branch (Q [818,1322,1064,2205,1197,2068,2582] [66,2646,137,1193] 45251 rfl) (Q [1068,2834,1197,2576] [3213,66,594] 21491 rfl))
  (branch (Q [1572,2330,1701,2064] [66,3213,528,594,133] 20051 rfl) (Q [756,3083] [3213,66,3402] 822 rfl))
  (branch (Q [3081,693,630,3213,564] [3150,129,3465] 9462 rfl) (Q [624,3087,756] [1197,322,3402] 462 rfl))
  (branch (Q [560,3213,756] [1260,259,3339] 3342 rfl) (Q [3213,560,626] [1134,385,3465] 9102 rfl))
  (branch (Q [3213,66,626,3084] [129,3465,102] 7662 rfl) (Q [74,561,3213,3150,693,3084] [129,3402] 22062 rfl))
def r36 := eight r28
  r29
  r30
  r31
  r32
  r33
  r34
  r35
def r37 := eight (branch (Q [1197,2064,66,2642,1068] [129,3465,118] 7482 rfl) (Q [2064,1197,578,2642,1060] [129,3213,370] 6762 rfl))
  (branch (Q [1056,2073,1701,1638,2205,1572] [1134,2064,78,129,2449] 19362 rfl) (Q [1056,66,2072,1638,2205] [129,2064,2457,70,1134] 16482 rfl))
  (branch (Q [2205,1568,1634] [1134,385,2449] 18642 rfl) (Q [3654,756] [141,1056,1197,330] 3700 rfl))
  (branch (Q [3591,176,756] [204,1056,1260,267] 3340 rfl) (Q [1056,2772] [771,220,1827,76] 4780 rfl))
  (branch (Q [1056,2646,129,2068,1185] [771,220,1827,257] 4060 rfl) (Q [2064,1638,129,1060,2193] [204,787,1260,257] 21340 rfl))
  (branch (Q [1638,2064,2193] [78,913,1134,385] 19900 rfl) (Q [2064,2709,1058,1638] [913,1134,78,257] 17020 rfl))
  (branch (Q [3654,66,185] [129,393,1701,1056,1449,78] 8200 rfl) (Q [189,3138,3654] [265,1701,1638,1449,70] 5320 rfl))
  (branch (Q [2064,2205,1122,1638] [1323,265,661,598,409,70,1134] 16840 rfl) (Q [1056,66,2646,2068,2205,1122,1638] [582,409,1638,265] 11080 rfl))
def r38 := eight (branch (Q [2064,66,1638,1060,1197,2130,2646] [393,598,1449,70] 45640 rfl) (Q [1575,1062,74,1134,2064,2193,2709] [330,661,1386,129,264] 40240 rfl))
  (branch (Q [2064,2709,1058,1130] [661,1386,264,330] 34480 rfl) (Q [258,3213,3402] [3585,126,3717] 5117 rfl))
  (branch (Q [1323,196,3276] [2136,1575,2268] 437 rfl) (Q [1449,70,3150] [2072,1701,2268] 1877 rfl))
  (branch (Q [1197,322,3402] [1701,2072,2138] 4757 rfl) (Q [258,1197,141,2205,354,1386] [528,2577,1197,1134,2709,1068] 22937 rfl))
  (branch (Q [3087,504] [196,1568,1764] 1698 rfl) (Q [3339,252] [1827,68,1764] 978 rfl))
  (branch (Q [2064,1323,2268] [787,1134,68,724] 6738 rfl) (Q [132,1764,1056,1323,2268] [771,220,1827,68] 2418 rfl))
  (branch (Q [1638,1056,2205,1449,2076,2142] [771,220,1827] 2058 rfl) (Q [630,3213,441,3084,3150] [259,204,1827] 7818 rfl))
  (branch (Q [3339,252] [2142,1568,1764] 435 rfl) (Q [267,2331,1056,1323,204,2268] [2064,1638,2268] 7635 rfl))
def r39 := eight (branch (Q [393,2457,1056,1449,78,2142] [2064,1575,2200,2268] 7455 rfl) (Q [2205,137,1638,1449,70,2142] [2064,2268,1571] 6735 rfl))
  (branch (Q [3213,137,630,441,70,3150] [1056,2072,2268,1571] 3855 rfl) (Q [1197,137,2646,2457,70,1134] [2064,1064,1260,2579] 21135 rfl))
  (branch (Q [882,441,66,3150] [1056,2072,2142,1697] 3495 rfl) (Q [141,2205,1638,1056,1197,66,330,2394] [2064,1638,1572,1701,2142] 34455 rfl))
  (branch (S [129,3213,441,3084] [258,3843] 9248 rfl) (S [129,2205,945,2076] [770,3843] 10272 rfl))
  (branch (S [189,1827] [3906] 27680 rfl) (S [385,3465,3080] [3591,185] 8256 rfl))
  (branch (S [385,2457,945,2072] [516,3591,177] 9280 rfl) (S [257,2457,819,2200] [516,3654] 42048 rfl))
  (branch (S [897,2961,2064] [3087,433] 8288 rfl) (S [769,2961,2064] [3150,433] 24672 rfl))
  (branch (S [513,2961,2192] [3276,307] 57440 rfl) (S [769,945,1827,176] [1032,3150,291] 42080 rfl))
def r40 := eight (branch (S [513,945,1575,432] [1032,3276] 74848 rfl) (S [1921] [2079,929] 8320 rfl))
  (branch (S [1793,1953] [2142,929] 24704 rfl) (S [1025,1953,928] [2520] 106624 rfl))
  (branch (S [3969] [2079,929] 8832 rfl) (S [1793,1953,2050] [2064,2142,771] 41344 rfl))
  (branch (S [1537,1953,2054] [2064,2268,519] 74112 rfl) (S [1025,1953,2062] [2064,2520] 106880 rfl))
  (branch (S [1025,1827,2062] [2128,2520] 107392 rfl) (S [1575,2204] [3024] 124800 rfl))
  (branch (S [1071,2456] [3024] 125824 rfl) (S [3969] [504,1039] 106912 rfl))
  (branch (S [770,3843,3073] [441,3086] 2049 rfl) (S [3842] [1953] 4097 rfl))
  (branch (S [3591,122] [129,3717,3588] 8225 rfl) (S [3717,122] [3717,3588] 24609 rfl))
def r41 := eight (branch (S [516,3591,114] [129,3213,441,3084] 9249 rfl) (S [516,3717,114] [3213,315,3084] 25633 rfl))
  (branch (S [516,3717,3201] [315,3212] 1057 rfl) (S [1540,3591,98] [129,2205,945,2076] 10273 rfl))
  (branch (S [1540,3717,98] [2205,819,2076] 26657 rfl) (S [1540,3717,2177] [819,2204] 2081 rfl))
  (branch (S [3588,66] [129,1953] 11297 rfl) (S [3588,3717,129] [1827,188] 3105 rfl))
  (branch (S [3588,3717] [189,3842] 289 rfl) (S [3087,370] [385,3465,3080] 8257 rfl))
  (branch (S [3213,370] [257,3465,3080] 24641 rfl) (S [3213,118] [257,3465,3208] 41025 rfl))
  (branch (S [1032,3087,354] [385,2457,945,2072] 9281 rfl) (S [1032,3213,354] [257,2457,819,2072] 25665 rfl))
  (branch (S [1032,3213,102] [257,2457,819,2200] 42049 rfl) (S [1032,3465,102] [2457,567,2200] 58433 rfl))
def r42 := eight (branch (S [1032,3465,2433] [567,2456] 1089 rfl) (S [3080,3213,70] [257,441,1827,184] 43073 rfl))
  (branch (S [3080,3465,70] [441,1575,184] 59457 rfl) (S [3080,3465,385] [1575,440] 2113 rfl))
  (branch (S [3080,3213,70] [257,441,3586] 41281 rfl) (S [2079,866] [897,2961,2064] 8289 rfl))
  (branch (S [2205,866] [769,2961,2064] 24673 rfl) (S [2205,614] [769,2961,2192] 41057 rfl))
  (branch (S [2457,110] [513,2961,2448] 73825 rfl) (S [2064,2205,582] [769,945,1827,176] 42081 rfl))
  (branch (S [2064,2457,78] [513,945,1575,432] 74849 rfl) (S [2064,2961,78] [945,1071,432] 91233 rfl))
  (branch (S [2064,2205,582] [769,945,3074] 41313 rfl) (S [2064,2457,78] [513,945,3078] 74081 rfl))
  (branch (S [2192,2457,76] [513,819,3078] 74593 rfl) (S [2192,2961,76] [819,3086] 90977 rfl))
def r43 := eight (branch (S [2192,2961,769] [819,3086] 865 rfl) (S [2448,2961,72] [567,3212] 92001 rfl))
  (branch (S [189,1606] [1793,1953,160] 41089 rfl) (S [441,1102] [1537,1953,416] 73857 rfl))
  (branch (S [945,94] [1025,1953,928] 106625 rfl) (S [1953,94] [1953,928] 123009 rfl))
  (branch (S [189,1606] [1793,1953,2050] 41345 rfl) (S [441,1102] [1537,1953,2054] 74113 rfl))
  (branch (S [945,94] [1025,1953,2062] 106881 rfl) (S [160,441,1100] [1537,1827,2054] 74625 rfl))
  (branch (S [160,945,92] [1025,1827,2062] 107393 rfl) (S [3654,3588] [126,3841] 2 rfl))
  (branch (S [819,2140] [770,3843,3073] 18434 rfl) (S [66,3402,3080] [3717,122] 24610 rfl))
  (branch (S [322,2394,882,2072] [516,3591,114] 9250 rfl) (S [66,2394,630,2072] [516,3717,114] 25634 rfl))
def r44 := eight (branch (S [2394,567,2328] [516,3717,630,3201] 1058 rfl) (S [322,1890] [1540,3591,98] 10274 rfl))
  (branch (S [66,378,1638] [1540,3717,98] 26658 rfl) (S [378,1575,312] [1540,3717,1638,2177] 2082 rfl))
  (branch (S [1575,376] [1540,3717,2177] 18466 rfl) (S [378,3589] [3588,3717] 16674 rfl))
  (branch (S [578,2898,2320] [3213,118] 41026 rfl) (S [66,2898,2320] [3465,118] 57410 rfl))
  (branch (S [578,882,1638,304] [1032,3213,102] 42050 rfl) (S [66,882,1134,304] [1032,3465,102] 58434 rfl))
  (branch (S [882,1071,816] [1032,3465,1134,2433] 1090 rfl) (S [1071,880] [1032,3465,2433] 17474 rfl))
  (branch (S [578,882,3076] [3080,3213,70] 41282 rfl) (S [882,3085] [3080,3465,257] 16706 rfl))
  (branch (S [66,630,3084] [3208,3465,68] 58178 rfl) (S [630,3085] [3208,3465,257] 17218 rfl))
def r45 := eight r37
  r38
  r39
  r40
  r41
  r42
  r43
  r44
def r46 := eight (branch (S [126,3337] [3528] 1858 rfl) (S [1602,1890] [2205,866] 24674 rfl))
  (branch (S [1090,1890,800] [2457,110] 73826 rfl) (S [3906] [2079,866] 8802 rfl))
  (branch (S [1602,1890,3654,288] [2205,614] 41570 rfl) (S [1602,1890,2052] [2064,2205,582] 41314 rfl))
  (branch (S [1090,1890,2060] [2064,2457,78] 74082 rfl) (S [1090,1638,2060] [2192,2457,76] 74594 rfl))
  (branch (S [189,3587] [66,3654,3588] 3 rfl) (S [516,3591,693,3075] [66,3150,378,3084] 1027 rfl))
  (branch (S [516,3654,3138] [315,3148] 33795 rfl) (S [1540,3591,1701,2051] [66,2142,882,2076] 2051 rfl))
  (branch (S [1540,3654,2114] [819,2140] 34819 rfl) (S [3588,3654,66] [1827,124] 35843 rfl))
  (branch (S [3339,244] [66,3402,3080] 24611 rfl) (S [189,3331] [66,3402,3336] 35 rfl))
def r47 := eight (branch (S [3339,189,2307] [66,3402,630,3336] 547 rfl) (S [1032,3087,228] [322,2394,882,2072] 9251 rfl))
  (branch (S [1032,3339,228] [66,2394,630,2072] 25635 rfl) (S [1032,3339,1197,2307] [66,2394,630,2328] 1059 rfl))
  (branch (S [1032,3402,2370] [567,2392] 33827 rfl) (S [3080,3339,196] [66,378,1638] 26659 rfl))
  (branch (S [3080,3339,3213,259] [66,378,1638,312] 2083 rfl) (S [3080,3402,322] [1575,376] 34851 rfl))
  (branch (S [3080,3339,3213] [66,378,3588] 291 rfl) (S [3080,3402,66] [378,3589] 33059 rfl))
  (branch (S [2079,740] [834,2898,2064] 8259 rfl) (S [2331,236] [578,2898,2320] 41027 rfl))
  (branch (S [2835,236] [66,2898,2320] 57411 rfl) (S [189,2819] [66,2898,2832] 67 rfl))
  (branch (S [2064,2331,204] [578,882,1638,304] 42051 rfl) (S [2064,2835,204] [66,882,1134,304] 58435 rfl))
def r48 := eight (branch (S [2064,2835,2205,771] [66,882,1134,816] 1091 rfl) (S [2064,2331,204] [578,882,3076] 41283 rfl))
  (branch (S [132,3276,3080] [252,3587] 4 rfl) (S [132,2268,693,2136] [516,3591,693,3075] 17412 rfl))
  (branch (S [567,2264] [516,3654,3138] 50180 rfl) (S [132,252,1701,120] [1540,3591,1701,2051] 18436 rfl))
  (branch (S [1575,248] [1540,3654,2114] 51204 rfl) (S [3591,248] [1540,3654,66] 51716 rfl))
  (branch (S [196,2772,2064] [3339,244] 24612 rfl) (S [196,756,1260] [1032,3339,228] 25636 rfl))
  (branch (S [132,756,1197,624] [1032,3339,1197,2307] 17444 rfl) (S [441,3079] [196,3276,3080] 5 rfl))
  (branch (S [315,3142] [132,3276,3144] 32773 rfl) (S [1032,3087,1449,2055] [196,2268,756,2072] 1029 rfl))
  (branch (S [1032,3150,1323,2118] [132,2268,693,2136] 33797 rfl) (S [1032,3087,1449] [196,2268,1764,2072] 1541 rfl))
def r49 := eight r46
  r47
  r48
  dummy
  dummy
  dummy
  dummy
  dummy
def r50 := eight (branch (branch (octet 151972268177 343597687297 267463655553 415613650211 246327411333 482190328627 68720050694 418128085121) (octet 68730315949 225085294593 192402170417 343598186771 68721640460 139364172417 516876796417 427122803841)) (branch (octet 207301086723 447855231921 521171763717 529657283617 245924757653 343598899333 430705879701 482246069767) (octet 413426270601 482150058137 413928631941 417731740341 491607591937 490735340557 153280890882 420244104741)))
  (branch (branch (octet 148021215617 484325753347 482521663267 138554705057 148449050882 9016867 207270611473 508526952577) (octet 68720658452 143390704277 519093485827 343597785217 267463622793 150135144707 482681654917 343602021137)) (branch (octet 506405652487 484402332707 228172302348 210860378628 68726186425 413434725801 533887385857 207803747973) (octet 343601998233 486442928277 483050147587 160700629637 343600999439 422018318481 141675210497 343599834121)))
  (branch (branch (octet 418128218241 68720050434 482791719937 418096621221 207903854083 68726186265 68723804180 229244422163) (octet 208517793058 241898225793 448188663201 343608222137 213945289743 343598219779 343599450119 259008889233)) (branch (octet 138617586577 490801758337 499835781907 139729110562 415610612241 149791197467 415608415241 450370741281) (octet 415613683491 160165806257 68719788545 533887844497 413428367761 210591943188 274883844631 68724107793)))
  (branch (branch (octet 250555269513 207338768913 138548496777 263236812933 68726188185 487623558182 68732379829 482180009227) (octet 68719779969 68722822158 466140283186 486847678597 416011002881 224950552583 241827447553 68723941529)) (branch (octet 343600866477 68722060555 433466712321 441912993801 482660107027 68719938569 173176538537 274882134548) (octet 456680022441 10064439 484334208547 149061402882 482382841857 413430598041 155838390437 174017512242)))
  (branch (branch (octet 68728227363 433256941851 157313745162 218041026843 138554688417 516739991047 68720279819 484863708427) (octet 416545779201 142845577877 432256647426 274884215065 68720558628 179719652387 68723804185 430775017601)) (branch (octet 527543862307 247367598598 343597695761 416419947521 215865164973 68729283253 68724074645 416347596801) (octet 431143012761 491850368042 343598565396 141272555777 508526428417 175494013697 343601711124 435578552961)))
  (branch (branch (octet 343602029457 211963889153 487244450817 259010003073 141211754777 211930451463 68722043033 149526971427) (octet 208845999118 441920364801 209717431563 414535813906 175091254067 68720558612 343597712393 413604520881)) (branch (octet 68725155997 139666162482 68721213958 145496246807 68720017667 437692490241 216092249103 430746649521) (octet 504291723397 4227604 274882257041 68719747205 143390687377 250552026273 68724752918 224446318593)))
  (branch (branch (octet 425742862356 417855455361 413935928321 533886730657 144833528322 207267332613 343606920741 343600087306) (octet 169156395137 482144715397 343598419463 343597679109 68725670455 183949762817 250556350593 138726613937)) (branch (octet 447818637441 486449153197 427126997121 482253276707 139735351602 177605723297 418260224661 343603808284) (octet 542341005577 68719963529 209921804823 175290475817 343598598148 139662034722 343604093337 138580861057)))
  (branch (branch (octet 430612464561 413799563521 343601382447 138921798017 209453189403 138552557977 413861422721 490743071917) (octet 175225447217 422353863041 413432612001 420248314401 527543993347 482148535057 263236681893 68727218365)) (branch (octet 68723941525 431250014721 194517221537 209927078923 68728439602 416356008451 490734649477 343597852801) (octet 343599547432 68723990929 422286753921 482248624657 274882134545 229412194833 215927097753 482950024837)))
def r51 := eight (branch (branch (octet 68728252193 143787051137 68734443835 274886420385 433397506561 416279505921 521205858817 207503379723) (octet 145628350467 68720558644 343602546971 434337055236 233069742363 68720279827 2313483 484797647887)) (branch (octet 68721282062 145768900097 465065484981 433934369316 343603962297 486808358407 343601711123 226628864283) (octet 15737021 422026707121 68722035723 467280077361 68732633907 343605125277 208843935238 68725901340)))
  (branch (branch (octet 413426337161 343597670793 207537441933 68726949917 492918933787 147916358657 533885289217 164928520577) (octet 508519090177 139466924417 68723026077 150123621377 8471850 343607936042 138550627217 207502347783)) (branch (octet 343600727052 343597843457 186063667337 482749779337 252669198603 68721773580 68720250627 482186200867) (octet 482145239557 484334175267 156237897857 244210337283 499828427287 343603061429 213813168663 68720624132)))
  (branch (branch (octet 542341038337 516776132737 343597886977 190189871237 343598268931 154354599947 415615689001 143386493057) (octet 420780975621 68723804178 469395128481 414539908386 68721082918 141614407937 526470120482 274884215066)) (branch (octet 3873807 246189523973 150135120137 233103720593 482153170597 433465664001 68719755523 259007316753) (octet 250552124553 416556262401 207669563013 14696763 415808769291 68719763585 68728135865 343598384419)))
  (branch (branch (octet 458827669761 343602930357 454597559331 12599602 68726188315 246056878213 241631887513 343598989862) (octet 343606919716 448154052261 141467610377 274886362152 343602547223 274879716871 138556818857 209584261123)) (branch (octet 68728135857 274889004331 343607936041 246329507973 441920356611 343597801857 499861457557 207805811853) (octet 207403156613 490767846667 68720134154 156372107777 413663265281 2113834 207811576833 260049010978)))
  (branch (branch (octet 138554671777 500038697217 343598802597 210589845508 525430555657 429236741121 427126980741 216158309643) (octet 499324076817 190222188977 8455203 243139740418 215021127688 482320385827 208374104578 250555826433)) (branch (octet 274890539827 244213482243 430705746581 68723991473 68723957905 507914619037 343606379811 274881194125) (octet 68720624652 216469110913 5937687 433399611651 145905181697 437692408341 417824123541 68728767787)))
  (branch (branch (octet 12641201 258806416053 3353614 68728251313 142551843332 139154459537 343598532132 141199232267) (octet 229414291473 208374204418 208379447578 175496110337 140131729922 274880748811 173276145317 343597679121)) (branch (octet 413461938961 138554721697 483255257362 139054852757 435578536581 490734175497 207470398593 68720725004) (octet 491619123457 343599451143 343598219523 246323627553 482221295017 179719660577 343606920228 413835216801)))
  (branch (branch (octet 177609916577 422786903181 413931702801 224614026003 343597924642 413462072081 139796219682 420237829121) (octet 274884348185 207370717713 482215070097 449228850466 155801682337 432920338961 138558849457 68730315823)) (branch (octet 447788237201 516912447617 147408863617 343603063319 8455204 68728252195 525434257537 467280208401) (octet 482685782677 14696762 227307225603 343598385411 516739335717 68720722956 343602031253 274878963845)))
  (branch (branch (octet 68724638515 4377105 145097819687 68720462863 138655385377 183949754627 503050209292 482146271497) (octet 207308293923 151703814277 343599965609 175492965377 225185958273 343599966617 214213659663 14705081)) (branch (octet 150869181452 153280874502 210589778948 343598368787 141341844737 212098107393 250488160393 343597703297) (octet 254779343913 68722820108 482312130307 413529172881 456646508961 274890523186 208852288518 259008823713)))
def r52 := eight (branch (branch (octet 499827395347 207266908293 525366067337 212507052033 430773903761 491505863947 343606674983 138558882737) (octet 145099932707 274879192583 533887910017 207773813523 68723084303 516739860007 147643713817 259009872033)) (branch (octet 343597662473 68726055353 68720509699 343607445031 343606887462 516843241857 68719861889 500072775937) (octet 169156378757 138659521457 422093816241 413534332581 430713103281 6441242 212739426838 147148784057)))
  (branch (branch (octet 139319094917 68721544207 241630741173 68728701219 211695452673 439806427521 485471946772 343607706167) (octet 422089655721 274880020746 482152612897 68720379683 138789578657 210598167588 439739318401 144554608642)) (branch (octet 343602029489 140734769177 10065447 491338631297 516740891947 469395259521 138625975217 343599449639) (octet 274888475945 235754588163 267463524513 68719878273 208072117893 242097456513 139722768642 435578487441)))
  (branch (branch (octet 413794446981 414535680786 343606133297 146574214152 4227601 149053016322 215924575233 167035021337) (octet 482257421107 343606920743 155827972757 343604095133 343598835853 343603577399 207434223363 164324458937)) (branch (octet 482154185897 138656425637 415949145891 429232523271 241862985003 486439174657 68725156375 456713601441) (octet 68719993777 274882267668 343606125729 417861797541 343599418383 516571660417 151439606957 274884223385)))
  (branch (branch (octet 209919740943 215856909453 68730315817 216460724353 413432661921 343606133793 343606887468 529661034637) (octet 152249057417 413633939361 495834385417 343604093081 68725901338 422798475521 151938697237 413460016521)) (branch (octet 160702677137 343597924611 68724590615 1809927 4385681 6969627 139366252937 9033251) (octet 207409448613 343597875713 426581721221 343598236707 413967337881 233641117713 68720050947 167042449667)))
  (branch (branch (octet 140739904307 224513818753 413802702501 207312421683 343612350653 229413816453 68721772552 493720996867) (octet 68722050313 499458902677 435572263041 516772382497 482278392577 68730029097 181803327617 343602792981)) (branch (octet 274881260685 413969482881 343598531076 413600384801 68720995469 68724066323 68725154485 68723941561) (octet 68719855393 186063552677 172908168617 140125490442 433464615681 520098021892 484733749507 343598631948)))
  (branch (branch (octet 414331186821 454599795201 450371920641 167042384147 209452173843 156230494357 486539805187 495029175297) (octet 454599778821 415684903731 142275021332 142983890597 68728185777 343600998557 68719928193 343610286521)) (branch (octet 343609254959 488961607687 516980080897 482144290817 207334999433 482244838147 414539941666 258873524913) (octet 183949623587 147140528537 415810757121 68728456238 413570974641 416146295571 141335481107 533684322997)))
  (branch (branch (octet 521203762177 486445025437 343610286773 343598286343 68728505634 143118075557 343606158257 4905747) (octet 172910232497 145232004647 415606284801 225195393153 162808285187 413495626641 420783080451 343610278707)) (branch (octet 343606149433 482144224257 343600729101 343598465572 261122752803 487380765697 156230527637 420780992001) (octet 207376418343 194517287057 225194344833 484393029127 68721028615 148721697802 482916470277 207335132553)))
  (branch (branch (octet 448054445481 516942857217 433397449491 414198033801 343597654193 68728980526 482178369537 68723974833) (octet 224949488403 208844950538 68729283757 495838611457 449233174786 529657250857 175495062017 8455208)) (branch (octet 502186180867 160700580497 68721860749 536000659747 68721082887 416345509131 147917382797 155734557617) (octet 68723958193 141071238947 487391248897 167035119617 138550477457 174216725802 484328016907 420239917571)))
def r53 := eight (branch (branch (octet 508417296667 502178842627 151703830657 418673344641 68720724998 68720166914 433397441041 147954106497) (octet 209584327683 139089430937 413801670561 483260433442 343601711127 246325724193 68728701747 68721027733)) (branch (octet 435572197521 447786009001 192402301457 150130951427 152240687237 343603808285 343598417699 482153137317) (octet 139657906962 209918692363 343604609339 484331096347 518017647362 138923763617 499332973237 343603062941)))
  (branch (branch (octet 145896786947 483453438982 343597719681 482183612697 144019966482 140127537682 68729012772 417723351701) (octet 68722052105 343597728769 174218855202 207275230373 216461248513 68722114842 68720757252 2113801)) (branch (octet 482151106717 13673141 343600482587 229422203013 158581467137 68719994785 414365797761 343599834537) (octet 454597690371 467280273921 241628677293 147376449677 237867911193 138657490337 343597662467 484328999187)))
  (branch (branch (octet 482146978957 140127554322 8001567 68732346809 343599967499 274891068211 267463557273 433397498371) (octet 343601981589 68732379825 416356025091 139057963137 68724640279 482219755297 68724097553 142853833397)) (branch (octet 244215578883 486707577857 68720134162 242096932353 68726186173 207470265473 5417621 208510452738) (octet 207836778243 482552711297 138617719697 242102698113 143113880197 521201534497 422026691001 68720134150)))
  (branch (branch (octet 343606363171 413525877381 343606674227 226023737878 218037947403 224448874653 516572644777 420646782471) (octet 413868763041 343606674731 8455201 233640593553 243005522178 343600662556 68719962521 482649115657)) (branch (octet 274886362145 425013051651 343604093369 343602545459 242034540673 343599318567 499869385217 144017868802) (octet 68728472874 225127235713 207375386403 218574687243 177205183157 343600728076 482254325287 499324160017)))
  (branch (branch (octet 147408846977 343597679107 486841796097 68732379699 343599189511 413470335921 274882151187 175492834337) (octet 343597850753 147912182017 227299887363 415009620226 482314750977 343606150177 343599450647 144024077862)) (branch (octet 343602659861 4227639 516943905537 501505787907 207442478883 482188264747 5382293 229420646913) (octet 516571136257 259007840913 487378669057 68720200718 495297545217 207333917313 150068060417 68730249657)))
  (branch (branch (octet 486577146517 213139917838 413963210121 68723091613 183946454057 343597670657 343600933021 242935170598) (octet 490734816397 274886362148 68720722980 244008912423 413426470281 491607067777 452487954561 242734925098)) (branch (octet 485063953927 430606139801 482249032467 491619647617 343606059169 447790203321 138916540037 343604611099) (octet 448223257761 413428401041 416415754241 8455202 68720150810 456713732481 211571246253 518886819367)))
  (branch (branch (octet 491070718977 501642102787 482651720467 233539389723 267463098633 68719980165 155868742577 488691075607) (octet 413464144281 483029189377 431110498461 422018435481 207343388073 210186046983 228306520068 208848062998)) (branch (octet 68719996549 224515459353 138554754977 343598369799 177610047617 147912165377 482916994567 527547105547) (octet 482382318607 491082776737 68724852764 215923851393 147920527497 207267890313 482246460417 68724124435)))
  (branch (branch (octet 207270054033 343602031001 343600350223 2113802 211670337063 416150554371 1289357 207803714693) (octet 425005721601 68719880193 413438853561 525434126497 245220114948 68723958201 343607191079 516873013027)) (branch (octet 175491786017 343599759641 140194646802 148717455642 207367130883 343598465542 422518533261 258874737033) (octet 141679403777 491074388097 343597769729 415072553746 343601856793 68720134147 68722576395 145364248577)))
def r54 := eight (branch (branch (octet 267463033113 274886890531 138548363657 413566830241 484396108307 516507697297 343606059297 413432645281) (octet 138791642537 482149042837 439698335901 516604576547 343605127199 68720495619 207273199773 538112967217)) (branch (octet 482315733777 68724122545 452485857921 209651371023 343598317827 501975386647 209917677063 343600350507) (octet 244211385603 538114719877 343597803649 13161267 68719880195 147908996237 422022563241 211662081543)))
  (branch (branch (octet 258807562393 164896022657 343599940617 207405320853 241966383233 418897873426 68721542151 485870341132) (octet 211831360653 4227603 233036712093 261121835523 473588310201 210594039828 2841867 482211824257)) (branch (octet 142849705637 160702742657 486548244007 416347621891 431350678401 242095884033 437692465671 227300935683) (octet 536000790787 8505123 343598934173 343597957378 343606673723 241693753473 343601711128 213811070983)))
  (branch (branch (octet 241900322953 68728980518 211562990733 263236747413 343607182887 139320126857 484463217427 160029508277) (octet 343600481579 143795437697 68732379325 413562719121 207871872393 224455066293 68719747233 343604095259)) (branch (octet 343606150689 68726702395 138592428977 148012829057 156237906177 343597703809 11097387 484462234627) (octet 343602659892 413929663881 252665955363 414674126626 158452482307 343601711122 151435395217 533887778977)))
  (branch (branch (octet 485476074532 343606142113 177473732737 500005142657 519024280067 245083800588 482314617857 145900988417) (octet 68721082902 523319247367 450372968961 486539988487 68720512519 160694290577 493184123907 192403218737)) (branch (octet 413461914001 343597654153 138560946617 526473363722 167042416907 274881778735 482689517057 250551600393) (octet 68729799719 2122121 420785177091 149329838387 415680759331 416557310721 426317513901 151133390852)))
  (branch (branch (octet 437686200321 343597901729 227097479703 68721542663 422060237241 343606059441 343607190197 207402632193) (octet 68719797153 413432562081 230454003718 68719996045 343597845507 246193766913 224951552283 155736621497)) (branch (octet 343602547219 343597957891 492114708482 267463458993 250555793673 158588805377 224446810773 162808219667) (octet 343598220051 233648521473 525328729387 482186691617 152240703617 224650133633 423335346466 141004146467)))
  (branch (branch (octet 207438351123 413537428401 415814927651 68722059673 68722576399 68719987713 343597695489 68726163483) (octet 149862523137 343598319619 343598285571 460941607041 516973790977 142413465092 482756626177 138756032417)) (branch (octet 68723804177 413428534161 68728768039 343597810177 12591289 224514867593 512745850897 216967285018) (octet 68732379955 542341431457 7481501 485469850132 413495493521 207341848353 508518500497 161734543362)))
  (branch (branch (octet 482144915077 516974839297 499424707347 343598186787 343606313258 343597670529 145634640387 415617811251) (octet 413428500881 415747868451 211834030593 68720312579 274886412067 68720658444 431283569281 507981693057)) (branch (octet 9545381 482148518417 6308122 274887972391 68726188063 420774693891 141201279507 68722755597) (octet 343597778961 415676648211 8438563 5384341 209447946243 154358825987 173210084777 139657773842)))
  (branch (branch (octet 435580649601 68719971329 175490868737 144823045122 68724124309 68723958035 162808293377 140798741267) (octet 499963742467 425013027081 343606149681 154358809607 141268388627 761347 233648488713 343598465543)) (branch (octet 274880020793 444034252941 207266808453 418664958081 493184257027 68721927593 68720558597 422022529441) (octet 420778895361 68720148738 181835694497 343607190701 525429409057 142843330697 500070679297 519091389187)))
def r55 := eight (branch (branch (octet 194517156017 484527080967 207276278953 142845444757 207335065993 250556219553 156472771457 140393860362) (octet 343597844481 516976411777 216627957003 417152928276 521205318277 68722689068 414199065741 485604067332)) (branch (octet 138785358337 343598935559 167042425097 176366322212 68728980524 224950520343 140131763202 68724099603) (octet 460941574281 416547875841 4227636 68722114827 215889939723 460941459621 224951076873 233649045633)))
  (branch (branch (octet 491850400802 224580995733 68723957937 150123588617 343599680524 482144207617 68720200710 141876594212) (octet 429236708361 164391649697 415810865411 225083673363 423394050306 172977324977 190187578037 516875109667)) (branch (octet 143659122817 413530204821 343599678472 413671645601 243141837058 138582109577 68724752917 241995106083) (octet 147920576897 413526077061 139195393157 518953928227 343598386179 138715079297 139085236617 172910215857)))
  (branch (branch (octet 343599816841 229420581393 343604609307 343597787281 521207414917 167035054097 241831117713 500073300097) (octet 510632495107 458827530531 68724507443 224581976193 216729684993 145628358657 420651000321 172912296377)) (branch (octet 138856671137 258874049073 343598352643 139050724997 68720313123 68729284135 169156296857 151976477837) (octet 141478118147 450370872321 190120665217 207535378053 343599451151 208511568658 148251936042 444034269321)))
  (branch (branch (octet 220154955933 207603502473 343598419203 414198025481 250552550433 68720396295 140862562817 487110232577) (octet 68719796865 218847283203 503184427012 68721544199 215923494153 68719797169 156237832337 158587757057)) (branch (octet 343609254077 413694840201 212368641033 167042359577 140937053987 140404376322 155801650097 425004665091) (octet 258908635443 143782857857 415606351361 261122818323 220960704513 525433176457 139321158797 181500133817)))
  (branch (branch (octet 521071100037 482983055107 500978221322 516738794787 482144174337 207300362753 8513441 495834418177) (octet 491606543617 343606158761 343606159013 491002578177 246327951873 486543591957 2113803 218574653443)) (branch (octet 138655368737 156265105817 258873557153 413499721121 155902288817 211562924173 158586700547 533886337537) (octet 138718358417 68722575643 233070266393 10577321 525433733377 517950538242 343597679111 343598702757)))
  (branch (branch (octet 512745818137 209457317163 12616241 437692424721 415609422611 415740469761 150864955412 484330080787) (octet 516738828067 154354632707 343598727687 147207520657 415874688001 209583146243 267463590033 68724245298)) (branch (octet 216627973123 343607936044 343599416359 274886395428 413701031841 68720689668 542341365937 533886861697) (octet 525429933217 216091217163 489091566607 140735776547 343606396451 68732379577 68721640463 159593333252)))
  (branch (branch (octet 508526919817 491845191962 207502314503 68721282567 482148909717 343598901381 139051690377 149321449747) (octet 450368644641 516576281137 343597654149 138790610597 68719747217 448021931181 12616244 209984785923)) (branch (octet 152249073797 176366453252 68723092495 208508422658 413462080401 343597712417 414208541441 68728152497) (octet 164928487817 68719943809 416754501156 482213039497 139322231297 525399621897 435008053941 241626644613)))
  (branch (branch (octet 207339260313 482379222787 482757641217 68719796353 138621847457 437686126611 343602152211 164928455057) (octet 343600417051 525434224777 413458768001 68719936513 207471381393 517611914242 413436756401 343606150693)) (branch (octet 343602031377 538113081877 142849672357 139087367057 441912928281 139353673097 224983550613 68720512267) (octet 68719747249 516977460097 207538489473 207371258643 149325677867 68720510755 68721028237 141467602187)))
def r56 := eight (branch (branch (octet 450374017281 241998889473 454599655971 145903085057 210194433543 173279421057 13161015 209585310483) (octet 68721707032 209783492103 138548563337 186063700097 516976935937 179721880067 452351639681 343606133795)) (branch (octet 484731652867 140731648787 181835825537 516979032577 207269005453 68722822157 482387478307 241830003873) (octet 258873688193 68719894913 68726188313 8405282 510632429587 483722857482 142279213572 343610253753)))
  (branch (branch (octet 420242147331 343597654161 482250197527 6449561 495297512457 68730314941 139125097217 343597744641) (octet 261122883843 242098504833 138930053537 516508648117 437686134801 416559407361 241965334913 68721640458)) (branch (octet 482513274627 248439243783 210992434188 10569001 274883324565 231527745543 1056901 420378437121) (octet 150126758147 139055884697 213815265303 153285051402 533886272017 210589912068 209112305158 175290467627)))
  (branch (branch (octet 3353741 147379479977 145896795137 343597834499 208039087623 162808227857 207368162823 207269072013) (octet 413432595361 68720017674 490767780107 503753294337 68722755598 486977637517 416008906241 233648980113)) (branch (octet 211000820748 226234532098 138990856097 274885908511 251595456778 68723804184 504298553857 542341562497) (octet 68730316075 141409985537 454599787011 451244360196 450036253491 343597884929 208382526498 416284739331)))
  (branch (branch (octet 431109466521 68721707020 220956478473 458824393761 343610286899 504300109957 207279391413 452083090101) (octet 343601979537 417721237641 343597924618 142977548417 413596265361 533819752577 274886362159 220964897793)) (branch (octet 218583106563 243808666923 433464607491 207271135893 343602545427 420378370561 186063536297 208441380358) (octet 450368775681 142006583812 211567118493 218843089923 68728456227 533885747857 343600021786 186063683717)))
  (branch (branch (octet 413499754401 414032366481 139053795857 152244880517 417727612581 343597837201 452483761281 224614550033) (octet 493653888007 209515122183 140869961507 158579304977 274883191477 148453213482 68721543703 244212433923)) (branch (octet 68723606543 68728251817 484335224107 141667872257 415009670146 413533300641 343599449135 343599547404) (octet 500071203457 518689686067 444034302081 145903076867 140996781057 246325314693 484795584007 448023126401)))
  (branch (branch (octet 68721771528 439806394761 516772890277 493725190147 432786253841 241861953063 208583820838 484401284647) (octet 259009937553 460941590661 233649012873 426581737601 420237820931 456609768621 343606413091 343606101031)) (branch (octet 9033507 444034285701 139661968162 343610286513 343599547401 207702593283 499961580307 12632882) (octet 343601898417 343598285827 343598106630 444034236561 274890548145 242064950273 422026723761 68725155871)))
  (branch (branch (octet 343601711121 68721026725 413430464921 254783127693 452483630241 246323742213 418537046661 343599967373) (octet 211705463973 483394651682 139453279877 343599767817 518957170947 415609555731 259008954753 460941476001)) (branch (octet 156271444097 68728244003 424203584811 343601865137 147211748777 182875881762 207636532743 139733254962) (octet 207401193093 68728489510 343598735879 274886940451 68722035725 482650164237 152249090177 449969161011)))
  (branch (branch (octet 68720511763 343598367747 173142992297 160130146997 416219735041 68719763713 516805920547 207304166163) (octet 148788773122 139122977177 529657414657 68719946753 343600997549 68726188189 216125279373 343598055682)) (branch (octet 416483920131 413667485601 525131186457 343605127197 68728194083 413929655561 343606625319 8396961) (octet 250552681473 173213393537 482915962627 155734573217 516504520357 158586643217 467281322241 161740816902)))
def r57 := eight (branch (branch (octet 508519024657 68722058665 343608223019 225187006593 145898883587 155728365977 68721640488 4227635) (octet 274890036271 68720625188 175490737697 422250163341 169156329617 157915579187 343597703937 263235060273)) (branch (octet 343598596612 420785185281 343597670659 68720558598 417723484821 504290101777 259007382273 343597762049) (octet 8446897 493729383427 499326781597 138552691097 431317123841 182876012802 175356650497 241694737833)))
  (branch (branch (octet 140129618202 343597867393 499528040577 343602031379 207275263653 4227605 207334441473 156364712597) (octet 215861037213 425001495561 482253293347 68719747209 416077139211 68732330169 490734141697 420785168901)) (branch (octet 458827661571 484527214087 427118594181 343600662542 138550494097 68722574635 208383575338 233581936773) (octet 162814501397 211699239573 164861411457 484392896007 448019867301 422890736001 274886362146 207267008133)))
  (branch (branch (octet 343603061397 343600483343 241894983333 343598465556 233641183233 235754522643 343597886593 343599751309) (octet 207770717703 416554165761 343597654205 491040966657 343598989831 207504411663 343597770657 207509571363)) (branch (octet 245922596013 142855913657 484326968587 68719946755 441920323851 495032862877 142279246852 490969631757) (octet 500072251777 211796233223 209523377703 68723804179 219316094988 482647492867 209449061643 413428384401)))
  (branch (branch (octet 68729013798 343598465541 343598401059 504298537477 68724124057 422899122561 207277327533 482514439687) (octet 420774702081 140802852387 138688939937 169156313237 138652297877 482415348877 486976014337 68728202409)) (branch (octet 343597957906 68728226849 525430457377 68724640027 504292198417 241830068353 413592986241 413566846881) (octet 482217167257 482157298357 212099730573 482152646177 68725901337 207470922753 141201296147 207771749643)))
  (branch (branch (octet 68720756228 726051 68721640457 486573359617 208377350418 68724606995 274884876571 419975726631) (octet 495842804737 482279100037 343598286627 429236732931 343601973273 343603578911 450168374571 138686775697)) (branch (octet 190087971257 1776647 437686192131 140937037347 343598935181 139662001442 420648870921 482250721297) (octet 68720658455 425009914881 274882812691 247365501958 343598418707 418262304921 68728235169 413662325901)))
  (branch (branch (octet 343598933669 258940093233 458824361001 343606396455 343603808281 154354616327 250450822443 343606159139) (octet 169156345997 138825188777 413436789681 147140411537 425001528321 343597745153 484872094987 418123891841)) (branch (octet 502185132547 68719985953 533784445747 164861378697 465066729601 233112109233 186063569057 343597654177) (octet 208038055683 490805004697 68721542695 141273670657 502177794307 507947649307 258906538803 500071727617)))
  (branch (branch (octet 68722060429 433457211921 173046514097 211930467843 343597703939 450234557441 482155234477 139087350417) (octet 482145930377 209985801483 68728506147 4227606 224514935193 274881780751 343608222893 143382317717)) (branch (octet 413503882161 224648561153 250556317833 233607038993 431149351041 491073440137 488697300007 482249165587) (octet 68723090605 535999742467 162814558727 343597686913 517883429122 215898195243 207771208713 482178269697)))
  (branch (branch (octet 482287355557 413526933761 68728767283 68727220253 68719796609 138651265937 538113147397 68730315193) (octet 499526992257 542340972817 431242619541 516980605057 482147960977 68719763849 431149384321 274879163533)) (branch (octet 150059649027 147988717697 482349288337 263235256833 138649018497 482212348417 68719863713 139051756937) (octet 343606158241 343606134307 420780983811 493187369227 258941845633 177207263417 343597695233 482154726697)))
def r58 := eight r50
  r51
  r52
  r53
  r54
  r55
  r56
  r57
def b0 := branch (branch (eight r9 r18 r27 r36 r45 r49 dummy dummy) r58) (branch dummy dummy)
/- In each batch s contains chains of clause indices in base 8192,
with the destination as the least significant digit. The matching z
stores the conclusions referenced later. The validity proof compares
each saved bit mask with the actual result before making it available. -/
def s0 : List ℕ := [119332716547,
16519188483,
517840357379,
171363498948684753133567,
43655747587,
174944535555,
11449754110002230381964735186269898198302549556943443318110428419600400361023598591,
1237875790458928657089419263,
5891444690156742284827347452464636761207811,
272866233347,
539717884931,
481289355779,
218666013187,
434768996867,
944724483,
111809218051,
716984922654719,
137426400771,
147665178115,
6083034990325974657506698976255,
2700541770063363,
486329630979,
346440847619,
87708125443,
16324061239382669571,
36689842656300565763,
64443120327946494480412152552289591339889471240191402875145215,
206093448451,
198452209847418917997827,
82278833411,
31790296751397229567,
269551133695,
411654152963,
1582435083424515,
233142635267,
181981739019354085350147,
464097666819,
51026548369887544277616873877811542415365930495,
4221609462812159,
528609744383,
494513456480695789318915583,
281753196291,
26248722886625876479,
3659020292319743,
171784425983,
4189341486796547,
1703404353619526143,
1212153603,
104021655683,
98137271919392856203007,
532573876355,
308034701443,
30862131553136307967,
2110752988100351,
395107629187,
243000395519,
12752585859,
343551276163,
226983529603,
54684277891,
486863585923,
109384968484266703878911,
463854129795,
18827239029855308419,
405120125695,
279368347274599005682307,
455489906307,
542532063999,
326372451071,
51486162175,
4081325863630467,
1741878070582434952294420099,
526550752899,
540827214211,
307801575811,
2475185772629247,
223307917699,
1822787294068864817596749200548599236742220773264152963,
82298914179,
757173426140941999233735871701912659403920176024423713483134585394380189979903,
12774093243769939199,
28263042876688037251,
167951494531,
79379553667,
33913849414932644739,
213715505373620347491203,
40162937731,
374783761283,
259854111876465247569795,
4763013790867435664884624775043,
27110616115351416707,
539719753603,
423523016771,
122863669315,
265131673667,
176067338190280605603907,
228108565599072737084483,
13538420289528944895,
819316737963075,
162580163651,
180817189955,
371841073731,
318794152399427,
512359647811,
1315315962240686853077195331,
74970319273682185494227823431780788335977285187,
82445158764473349395340420654683715,
14111875353666928065795957747267,
143796756035,
240940695875,
248036377802017242435907,
508340619587,
191058188611,
2588549190927683,
369815311683,
365284584771,
284984565059,
466985239363,
527199698784461886569092743159982062333929207466494908035711663590165429341804210783734015,
958970665642255890539104498980935437719140346138018584371967350217728061264707,
477728033603,
388870888259,
363122419523,
511562897219,
54326556189775462141763,
42318061379,
73991404005039315081351703877411011,
878942989837553859]
def z0 : List ℕ := [24526944421879811,5404151340347395,221957690046875232259,13546727612299267,19710090678526979,826827666435,5404376754891779,7620766773689347,18861149318750723,13856071018082819,13302737380289027,12461560302877187,302424981087747,37292603778804017480990890702316779011,7406078279290696767860227,4947850380997897315532291,7066578553544963,23972790559420675,25079998764460291,429402014040938801767390866643203,429402014040938801767390884504835,2453869514911268472427470709186409731,557945326102237602254083,27306083698851075,7104437103845529450160899,3719924387965354022933251,515800279811,227025901429951019779,60941801374183818626494236419,513117637897306126083,1581538078467,1361689444099,513117654588690145411,1911477776515,221894607897288386691,1911395727491,3422373914511532683699331,5914691250915971333108867,24248906479332483,29354609135860867,33533472804283011,152255201790850740867,106650838801643197209140923011,4463264846451879072250499,1198098531740999790502017516045955,6509566508301281518556803,397298836447193960067,4295912347287171,6234493131170179,1446221461205379,17669026811113765351937101995332249987,20094073936525699,13573183535031683,1581200471427,970886197046659,3741655403543939,572132585313020552067,95375058981310919111092423343926933270809265058691,32149376998632323,1450855031241548465503107,1712646321169660625917583048615878641726007171,23763204072220104433251399555,6378886521153648142047569714607370115,24787855275868035,5404513115971651,25079999303397443,285204828006467,42124741206129517015561730115,2571049304851844855817283,156936451389634245699,410918008642115939395,22527090250693699,138925998031225753845208916547,8479245125991345226494531,7066700372650563,131041286457507660370269740175660570253891,488125962309407373176503034644035,262025420114189454938982480536759682152003,3636551412008695043927619,3741707404656195,18298368475537731,7997599485480536368572205380971548995,4018749708740931,516955035914622892355,365543185245837468995,22523757853701443,365520598498293329219,22527157900557635,25911366449914691,6380973362679164579346986849412412227,25358105957165891,19149116197387075,1525091963053891,21202157892106051,4293024495747757142172440079104101792687206211,9576441785401155,576277786269312624986463301337012832287116617567248579,95384237147533319817958717225503867257397663838403]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v0 : audit b0 s0 z0 = true := by decide +kernel
def b1 := advance b0 s0 z0 v0
def s1 : List ℕ := [378170009795,
367505997823,
159920418815,
274840148163,
115357516995,
271023133891,
486322490563,
257735580867,
302989730499,
187811123907,
205283150531,
548881554115,
494943041251011,
444032143527212563954442893517551819887197245687523994712849482525353937233456482936236202932140799999,
13598469494259596531395,
413304835779,
287391121091,
223781929411,
94931341763,
522843638211,
1779631021144656563398010879,
699718083,
15701226280317510810269491729712867250789073507255708622401403187457713603,
266161280451,
256803720643,
2624140386628378148707964372120241716888269041502416133459281545777679833535968217442749545471,
3940250476899327,
111838584259,
404728865731,
52678915071,
343534158847,
68695913411,
91452099523,
282000546755,
8834365237296629944062165370819,
600796116475849608445025791,
4221711262830079,
521438943171,
752056432916082068651446211,
265138823107,
71251954751109251366563543405811199,
377899106339,
253060206627,
2740395529586723,
232600393763,
42327557155,
10746218998975984675,
10401795107,
2416663587,
3960060416803363,
252759560739,
284970404387,
11353670292511074455875496042912691095339149037770391451008141468243080294776009231823251299035231326345449334578815723007,
56511986211,
51026549353516261158454780385346467452791285283,
261172514087093052863441459105664850431,
954488355,
148450348579,
1989735585447459,
284665560805288594391331,
195960949247,
128095876601333142343971,
93247007772461660464053407940230127778961348121573061765972864599710103750677205930495,
286574315811,
111598393635,
2392979951084835,
45283308835,
38561041699,
89177768447,
234482564387,
16124716311620915950596859133695,
4002511071920931,
1990530078742486446927787380479,
141642434506379530130211,
10608535504137406643263390664455410742067883589567116765987,
385086806819,
407666247459,
183287059731801360856867,
374918639395,
292320476963,
204480594083,
2510394341134499,
169965406371,
668452294153177376362100899,
97901954211,
91462063267,
237463981219,
860963661880483,
4030477012066979,
45304271523,
358232738467,
180002656718992034843653771082629254477776258175254382830785791550920918743729870005308752163318364048747867782011555,
251611588900808065808127,
535178725027,
155248198146043455829938507701847126648236632172287,
104287229603,
71843565219,
2489904443984107629341793540120723949534069593876788680255387360931,
1529842043740579,
234813815205913291652220529760181108089806696647026816417131765776240619410106858441048526886983423785727,
492877499135,
390730871203,
322360863139,
165601114531,
452109141411,
1219758859539144768926537123,
6062329251,
234304601507,
408186995619,
336625693603,
1080016006513284713851056415725120201196444080909886863061669484130002748519100556524675291568223490559729960804506542244632379758605503806312635268092701891501846688511,
391546068416275959465799858388173892109875976191213787550442019523512378614527,
7670050139000518070943744496410022258690979,
352858790819,
15644084294446617111933531697039267,
133809781992831904369196601043088858388101366413094804954053887,
4081082453489571,
79260038572922531383134395338091775,
23284808000244535203,
201195544483,
105488583958498494458802621312226559,
360774131811,
30076877797737274749472867,
22499352529573759075,
182708434219063534147683,
334113039459,
22725293155,
318427188323]
def z1 : List ℕ := [25030505380011260065645623018310052035,1152921596758703456155843,185211973399974135208882696702768917537987,13546693787366595,7066975234043075,32572254371692341147864853885461183683,7997476239431229009050728098050581187,29654516062253763,28713712243583683,20093713522178755,6379063837810402743084202528888334019,4293024653292388303684290573975363136109442755,25911366719385283,111205152972535512771,7897998803820995,13548029989892547,29654400074394051,28715776052804035,5068682494773458169776068848654080077258802840307517977223944758723,368991194475918276035,6789622902484419,18985680156868035,406135750250999161795,2146693304922571949489981952839687954917102531,27306049878043587,31578819770235843,7997175557522432271638702027729668035,6773084733421507,4293373242638189631889227450631582204567138243,25080274164793283,262025419704658206150471513819811757137955,30762703512612899,59577984253690582219095222307,6773118558353443,12459361340531747,8036301375834646859618630183252824345743242275,25911160303873059,120098929359791809928173231139,120098929668982104069894054435,23653852860559907,5958341699709475,558263161217712744020515,131045356408769733411686648100260909884963,9574242835445283,121334528038852730784390909475,6732337619268616534048291,8332431512238191076090147,59577682912615340548670386467,59584568735946303099513219363,22535920170711331,600418276108762250434050369940365476341027,29851407954768290041378927907,34087746928930083,126297782199340109207822253347,8743859510860299905159335125451852435800785699,8343661640554358457608414852431229731,601224175546375655786211839594082841793035439878245155,15520208101128995,11348803805390627,1152852385438790348453667,8689814988815984340643619,332336690539644993315,21200839250419875,321645690920698377636756093137435213631651,487440294719194357251710689224867,35123774743429537182171059505367732020298861713571,13547996164957347,30479240502916259,14966071898614947,118719122215841111957590550839513434805548731112611,7246040174306708493505282644013271320001454755,7246040174308803487848416331490015259109896867,4850222353492643,168362431117407020151737440693577773958109257317027,4521437123667619,5127297937389219,12748565786111651,23435978490408379006174639486028540805157023424163,22301206290561824522435042309776210792916447166883,811482263595371859273362725425571,2136833071956504994805679306852771,13295325418332971489333472777886480803,1990706703482405196542108783109539,5068856547830993357211724670076931667945293192806802568190560253347,27306252802862499,447380658548151451043,14410960254313379,37293043653562287150146369713163482019,25031703676098703198931022014725557155,32425425807621027,433619874513842014115,16358720673254932492992907139711260579,553962848553467654051,15797371946598307,1748195093887093596815459,23722469858938007327711459666903199843,95375058778633343427362510483054919980461332645987,131639485875497138471790147683,42259997795,34056791823752836195,9485849472760245002601132588446170998473108579]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v1 : audit b1 s1 z1 = true := by decide +kernel
def b2 := advance b1 s1 z1 v1
def s2 : List ℕ := [1921843668763269430462729808299992515566893181960378855017058293443604979993105561265167183002025334402142177687461887,
276123835491,
2266126910207897978246972809901789049548799,
503181254487235534669666303,
226655140072688563808255,
1125821450314339,
313980383843,
315897440867,
29205668183147186992224451438765506265023194647937242131046419748566416857154253519871,
111563954787,
18753500873108309603,
109778335331,
22659471821969644371639048097580481384864312319,
175729790563,
159885844067,
465608130915,
13084766524285238042759617343843,
2702530496815142880599353840639,
2814363903347043,
1746327907,
1692680634672707978239960063,
2533271382518925097108392934911,
1416465647404387,
522918876515,
407355551075,
21116033373455375715,
25822274295864025739291772848638287985074974877756936394633890321600487403752710644734242937910344651680708794117832711640010918695832495944100662966841419779583,
5935095636473162135145513887277223587299565081778198549766217874237833106227537735129097074175,
26275480663458059847968194624183094345619974672256590385080161289230220292816835208703,
43574135743994215584995605783474551129452313087,
2018425915216297655448907024155491,
534636581731,
98883354832593475717987,
2587896266652515,
51813369699,
245500090211,
393441208831,
97060384611,
495955697507,
1479000291,
109972505260259,
208632105187,
22810222460426246371,
1440905394321457781002693488213738600692486759167085190997042075924539287323875,
286078817507,
5785915942871874477971136366813185302883555,
50076523148074247292166898247289894312803731355363833617090009407766105663487329464831,
388725271294458142037824312576047866367,
258553484543560600116451,
54361699030830470976464430465146623,
3264506063026656185719722393464997028071717851097204495453688721151,
925970571941631,
27160208099,
12756742883,
2990004382773183402402090964205836377606883,
66939396182959110496123659826584291,
123154507041074142867224254565224043534475415415136842773718783,
8070309560948390655,
8953212322924414691,
118367016675,
489827987792974477294988407996741568066618814026284881011291462548444378344349366482292451,
1775718591942767748441955994807595558567283452307455196212023858617292451902592875155454641956968241777407,
835986942931922477776961461595341439471677060589706528044576699135,
307787423459,
230990594531,
15480148451,
53823621603,
92656314905895351964786358621594367,
759040531709094829481052855460011400447,
4081011592034787,
96929613283,
119600346595,
8809493056479587811,
131168105857678391401955,
228595385315,
3008966787183185704394732592872581889798265132456319108790060563564345455476241379,
12226317283,
5550108084031282147,
30766712803,
444008789987,
534915305443,
48089986994094282181658194690631661266825669887,
2381030265760598065738112995,
288077643795,
26822807401747587586012656794539877535045025213998562743848301885467149618825955369167975630217455943247326272367905648131709072639,
207814160403,
243936118803,
74418128127,
43899681023,
429461854227,
413617177619,
75759078253680758857965181008170440305909052778779091668275295131428833535,
207411106835,
76103371795,
451131112467,
41110422812667223481453880613421199417517806502076024673027984821702128128443899686459867161099341968692129158790716823052920162489463039,
452456153619,
233833321334061022081555,
11456739520646803003109841029651,
1325967434006620039171531007,
187068348947,
65521570350679655020236791708419163831395064292330687085813474564508762579913504738984832297229592276755479886787596563203603,
443352241683,
172772019731,
221087161875,
328438333715,
378227814675,
446980843795,
5753638849475677347509025429779,
396544352127,
4432776850064659,
353589432191,
266222458131,
2966327652011283,
93314637075,
17432601363,
227952267408906294350611,
2088434495172879101245082387,
596050105191770011228721989052136454931,
166066407187,
2708458111306468253069852872585019721033890134899545875,
396463755027,
11062399283559956243,
804706245792638138023182455434244458983805744284972721287711721946215704333020710019573813774110908046149983170105522722905116743842859392751294335,
27091053785162170515,
133549833353433195139219,
5550229651,
521981089939]
def z2 : List ℕ := [3388094232607843,60943173748228577219149439587,285272514523747,76656732472252519615075,18896536615664227,1967615564682590257169326774101603,1967615564682590257170431603848803,24249867490651747,4294967663033955,27592007453270371,351912245514652119395,156918975108847184227,27589808500226403,32571602900404892912032674198528746851,3477506700818436096816483,88376121080547957210587606371,34355141649623387928272973155805592931,89210504659765307425140532067,18931585696281443,260542691290592841018211,8332041265477003079039843,15992344284551309112069377673772672867,1785206132335819248092691337361251,1791479168386273772314079075,16905747375079267,19538390885540067,11304606356264997429848168996880290019,2276194641762881209901354480314595,35009131496204990837733021882136934627,18771028066207538384324998771309832053987,28150373348865251,218683243750195963289050980140154512836368871183517949261802723,60941351232513711113913900259,75569432168382769356726280931,56071876549638030027065078499,517387382768701344483,568681194966549056062286850046691,447395484284472043235,447379550051876943587,4268726518445341065321975523,23971827931299555,9292717126492643,14682692162761187,14410818528651747,6866551307383811037164036039810629530885025339467064530988154526179,102998620308537152719420524003,28643089272562135766057104867,1687528168979537552126876892589539,126770682224891711708723191267,10137311163737059,10790083057137545811921794389804941522962228786147,13567719800794083,121337619181650875371414928355,23971572041066467,163925844183649415347896640223505291675441336236003,13556792245104611,121479652863741369330421995175321305693795412896335934998039427312459747,2495706802594875689362587667,710126289574359863317020589215763,313757346669581600787,6653823687252867312351251,6653823687251454893253651,30762755055318035,10143772871830547,9977587637206035,24237643798399165662869458581028305942668811770765843,128703578229711937986300283109900173783392576582163,29263805624780693631352350724535380499,138885118022151645906046581267,1255943559747414635531273747,18298436117149203,1241365953719827,2633347686874643,11267693672194323,2476307298524856961529565470322963,664723445040395206962253070579265006110995,151139982393353093154044459283,267896659054451614995,690020611612944073355954295485715,42115516099525828901390724371,18878809150536979,7065588672504595,99192515809600137064402350867,513099955991005768467,3794344261353201823070995,31316874551846675,3636739572956346187847443,3636739596652347363897107,141390012131698879864335515411,88543039977510215827,29611309555840772765886226517897269395,27991951401838739,2078489660389523]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v2 : audit b2 s2 z2 = true := by decide +kernel
def b3 := advance b2 s2 z2 v2
def s3 : List ℕ := [267279033491,
49783060079810017866074229975013815166553610375596085779886822784365870653622951731199,
122095360481239583423872993903498387,
340824870035,
216075132051,
1599836888154538643,
236939408019,
155982057471,
274857937555,
130960785912606446988886703148526119800371939250136023430149431556362574946091244937275593350276716196445227145800617003088531,
188878931603,
1836670736996376454166155938024545574853054443524886971444600093434980884831256822435240214261812129748991,
188343113363,
505893899923,
505660688383,
252489408147,
273734517139,
224969970067,
1978860985865129349437576031626250659168052501113751955,
17327659172347553516745312950675,
282567361939,
2966028428498323,
194741230201043832045437118497211265111031576870193703112557432876909641690154140203260473955977908666813998218511150864181816265519706954152945565452819490058340722929363698825409282807733352773770414608241351036201555719174587126063201913899020214633788215364322445080835438768351802272308223,
73416615558190607331513485269322751,
192895012243,
286876032403,
21548157846331034179081452302149048662023685116838564851187461321875543236678020611871126480479920594857612855700404863918995,
401241756563,
227397641237412755262355,
302146378643,
473731196819,
6345639675080287412101298591635,
304158195971234987205523547473195247985991238495487035324171973631,
14328213668741614423955,
434791505811,
1810137171,
2262845799162879,
68707709011,
26116851251602532396368337195864844529664566518785233143891,
2297511082621011,
168481834067,
307550344275,
8170159916292546047,
515352546387,
211785702483,
267535895266755682656851,
386681623123,
1168486939917657641708223046989499583059,
455707318867,
322853914195,
14883835485203945043,
4277035130553902801952471791485519307781185327532068435,
397562863187,
521021448531,
7147421759290020801544223434566087151309139,
3319226785524257087589390364391151697091135623905439231,
400814795091,
477703076179,
168576961040861719882522811535565189493220058622456345122282792500622602537694388431297582798987984138112202488935935,
2401172134785770456477878126596142915900082160809808762915686841756021787943355731,
217106904403,
2049897900461395,
506978327891,
122602799955,
124145194316152756458323,
2728220349221715,
72367110995,
370092230483,
1166856404602609731290060627,
216100144639,
441723121491,
263316995923,
530628370643,
5848647370422194775088005814867091306668886441605850772813294656230029823,
43533095123,
23519316179,
417070831827,
3704682612156927,
1407076594377939,
14412534995,
471778446547,
1286454266985683,
88778367699,
22688723667,
4019317400814907677025312450736237003688659,
334897928915,
41785057978823235638874690529540513562779064963183621059545759026340680495196284187908003272748849534917427962845501615863203806802984642498611147263,
615595694143591226851078200903588898412399875482111,
15063416534769231571,
4327201166146589229395742818047,
15377772345465272019,
485790306003,
1528780672982482643,
26594178579268265882275400281341051104876940316309930013535222482759423,
522166507263,
395100668371,
287363985875,
335340046803,
1347936150400268721550639329445103296666067,
229995496915,
1813620974772735491360219076585364473784210319191994507481863941671746268448511,
423361811923,
3071649664757203,
4161022842133247,
385395719635,
275141780435,
440543777747,
309685406675,
29888588949908239145110986974742410145710658320918614853776024164700306106207111474633661426251614066699355115477092198970651649627903131857263967501267,
24962205951061157843,
11297736813696053373890045573075,
123719832118558620080828136782719743,
450355649655644636656521171,
180674527187,
65119674441571775498709491654831295918373843036848174975836211,
856812791118153632485767469168886796339,
236402264115,
220003948595,
36796924979,
121242702899,
160986614835,
1207969610382452269272981686191098188868083957873152980338100198451,
192004766028481987035699,
266129741206067,
425598381850761277516491714879927944336751754203903,
365086416632751951160483438972202544366871964157486030759473262906629605026139106973837875,
175224019507,
29708076595]
def z3 : List ℕ := [129362530519524336787,88543040045194613907,26188237235104915,26188237226851475,121354168460959766272060457619,25053524813705875,108976811985483332489610037907,2236669538671254448000100761385619,9575460730201747,156878673712940856979,9646675246362259,4416089513495656067009726893649067667,28823223058637203,2875769111276536819426386500081052445997681891802624403,15346291847223325845162519328545473999758444752365771988152852997903110238451820947,158107458706617661855755754848694960241043,9575528380065171,42115516201170164180841510291,27591093983931795,19149187592961427,8332339107381398407807891,27590823384478611,406123943363241864083,14966071423695763,461217656281329084307,4293089531886964208144752872056122510895626131,222250423955019296659,828842999699,8477469695043954678046803,8481011496082467733254227,2078904879966291,3793919698009681209620563,13548013077423187,13546551983240275,8669515742145546187793669923539053651,8669515816499393897659075834959674451,32296462965479288149134041683,6774539298435667,3636251712419978174073427,19816910950562387,13547752963466835,10188535046852380014691921087102867798259480147,938600190429304697640178627513939,689942603034022099488293882371667,689942603034022118422601933398355,509209387417970045692006700814675,11304527973403010062857818661245495635,111526129857578765028462868819,221942793805817251155,461345142455546459475,589681523354657320338609801530490272943443,22802171044248915,30476043364361043,121334527704805336298421293907,2045826989232138768943955,121344796491023187346479717203,28546088079271763,301966640803618060115,898203579188960493032736782561107,898186520948213810803691079843667,1647525232276260354048253714505939,6279621254016970241916841714754620560882553043,2633468934006995,19538341709199571,533663815845612509137138399812433885766867,4850222892430547,27869236579151059,115497098930061458643,115785329306213163731,34054280345623605971,34058023066011773651,28823216818551507,29512950461331988273739192410373317854931,19849594980824290422334437075,4521284911476435,28055413765521942934723717456986477791180712492755,499471731229351764435,1821985230877089643917779,528168777066076282878616496561275960043987,1967582021154747449575631898089939,88373555958220420275673261523,19888503550487713274013095379,4091669466293224810425811,1098382143945531577394956753845715,6379046222952742236077866438798746579,96901168419604520052072657875,14966019880987603,3422277155819432685116371,62362547360529268364023225001939,6428441746413696293503792788825738525213472723,15378448771459692750225620114480336851,5691255308312979063193555,621858827890160708352786524437134356668467,5170503158119756505231411,3186454034688051,18298165550725171,138927114088623143827301221427,32149239551423539,16351421975129139,4911867354287365144468531,406378379482002186803,63153763696292564033863103027,9578843790764595,9578843706112563,16905953813292595]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v3 : audit b3 s3 z3 = true := by decide +kernel
def b4 := advance b3 s3 z3 v3
def s4 : List ℕ := [503217935923,
234060225189165779242547,
18262729741723489949217405478142073441506179081325728328084529876258379569663596969159057732355645036568363190698623560364825496004468111561893771993813967495167,
91332771779307453136357418119381629054844170239,
35889367145150890274662261441168292194759461181423363991797728474279414760523171325632071405114584603559622655,
142715969075,
746220098813964785303492589517503188872231478044174530242052247328324970956799,
542151819571,
73295491379,
1862793912701150977334298931,
12941327725324915609776678968414745289989060915,
391280772403,
229389006131,
5048894354816290690940790741455224109089947295057655458416549874456215304554717377652216688168120486805431262161160245744390107426884062804663295,
1600565650715454473418337068396012122702690720217906794195420904456083653588922168720543894527,
206122939391,
557111443486134009768066140169336739679690620560383,
8454516716687400249061726441754728993803099706005874922050752015890025481454779903,
3857781463174379390970277346711535709476890483331550719,
182676671795,
10070485824560051350408477613154715561540831380509747210718715671102587923140856286783157148004452481477113343,
112761215255626249160191,
1732903486537554777712959662937322694297325321252709735208172324407735427748226133002415053935715525127844952557330540829466909662314779779453392736952149438188658620927,
215254727516836446617842556565765250516513827448161178425964523602059688458036436465641983,
25019959928475722841592802500108154357411738111,
7153900851,
157762077491,
352103453491,
4477675239490047,
105363346749140516059956728478271722932366844186913125539081772612836617113591894340309512359374191127970887963551893265080458482506153053902393262972670424172702020135394451760269124189495016523385490376660868008131387334726002843815587347381634911527623376578281215,
1470109047184109866603625823168902374783222657378146000893429463596803234492159,
137842933135103,
5553583758274355612175005017855,
365366111027,
58160688544642776481541439908764467,
91372104849952191437829452724992767,
1865198003540390481830539527379716672615708523909429975150952288691039765666675538420652903585217790339839,
442739427596798920689137605058025080627,
13702084075278553118653040553998131119081295234449236772040007658408932876620919551,
295962627768506208651731711,
369789200348577815268892566511929861357382106708576370522324223,
4643861195129121562086123829173073607683327,
33737196763627418879,
420028766003,
490844639027,
250750598963,
130208661683,
98489161863347,
159819243994029603607042415188488856320382029691737184068702924653172413397394919383574129176349863339669953286509748718954675,
1554729516190414071733445887,
2618262150166346800439346367157635911990621563834476409256084301396780783133492471979867747388515499717833138649194761185319862600001183234882795775,
33546385002481965235,
46537160881747612446207424783096608446051368162729765000660926769343884337265096916817330011555598649256213876140444912559868589818485331243022560297850400362089765811685157119,
240552374300680879362222496848200314262067423920232985230017818879,
34994133604740260095,
818238443644083,
1661561789639305762045268097368131930802395239307493061868562437888332158287712632926193510825956081842084605445135214787043719751435172271740555196119616708479,
341329794227,
7591053236030148000008814987703905110750791039644327199933792212262557319466172352638445139782733279063489008733673263566001337963738745779797274248020441952127,
146376065459343885072255,
514751759005281877027128850267242415888802452883327,
4516284360432018352542868230102478516367670373159795583,
78489285410314115707132119354909737138677377919,
7532800315749714576275097438873206571542380688444804240114722105282202423780687968329915167615,
32602160232089522988463092851033058309741716997189771207711109005871081754826069096151493887681407,
318785080499,
3702178003160561077673986708820429187001202889282433673142114264473644528107888070477571929371996293430655,
138620765597059062571995557722762247347,
493060375219,
239903396531,
321285810867,
14664833736625387243330358285336780169336475007,
301080533683,
321306126003,
1265450083547773790200712957583827564211,
290159371304577820708531,
640309279183792377621379870508112668083003524664036554534048032627412467896370601443677665693693841920399586989926231519492056419466369887468321546500615617578518653115104101782911,
159935063308883779989113923575670789505783412804465745231578419986728555857279,
338949839231,
33174129497296862899,
216977946565540531715517028309640609248340037697126991307819303285447870847,
4435785538851199,
115598156211,
29240480179,
96976612741285176907043353426377565757257849920760641624428228085878735231,
93288581555,
11533249119694999300742538459864703,
173293558195,
344291100083,
1697695395829171,
516827985074201128625992901714655031055281908639141016818007196610573243579381628192994018822698165692401380743949185614960323373354457525887,
5554446651541264182546357966463,
94757873029378953415864452127735345453008182872109594812378547,
534063832499,
31569684849896251634799744770783700547646725591347230517744836325983128682409605549513280390258024279404824327362017719352348992084016552661331895935,
25679066887885970324773390579455040821960670071414267668460483351256083586593315927001936728797741479277648511,
3405351672497075,
21534162716008042347626429467126739305445366649448456776319,
7075535190330995327,
353690244019,
521334380539292126735327711611388485563068331865235721607186474879395244920456814312708546813658046707365329322806374684065419758802115224191,
147012832179,
277203573683,
418232551347,
145640236168596103216694304651089934964657350863698694505038113075391214304879095410228351,
8627030423860043505613399357303562808104913952122107587711,
2321328943296742204437977011,
11636856224911883738040227287712924977186591871,
103118305206243144541142038276364049675975073317010997182697939205979174721009763621658952783893860961746942059647,
239673150004941256180628000102379679667,
170891781093667630193347104748654576335459538407317427,
17887117890290535526074868640125111446518667391,
3447751366959219,
309909680243,
143393851507,
27368527147630128619918326308690103338204821083157025038432971053496559039465688841976001840838771,
1171194921224319,
4363084398821932693000967694887543572322550389341990229051352023936248037972955263,
72406058636052969537663,
1706712558198719,
195031942259,
295472059507,
37321391191730059868616099268893996778650287401960190980397927584989394993092393026078930790579752895,
40362960436558725495052317361995323608703727551,
294132305011,
3080495763119219,
164439114355,
1404613168362215359299273471456748694117315173499269787047033806529290469137529321831066838870302032957233211819021802971092632757527794523358100584733635187]
def z4 : List ℕ := [11278435044701747,122998067730520898253499940398884077091783606070835,25911160573345331,1134873649930547,262032801323472694416167436027408567185715,109020781572023655298944215347,57289506271650914137040566579,23971621785249075,2907178020320563,22536038557969715,30762823778925875,11918191102133043,158033565750151639859,1465922800716515197559604026370867,4994087079834876148245887795,16359289774972141454484292664008312627,6235605662316339,23417676763508531,1687421372703189496432196990566195,40939519309619437102377861299,40942932427232114993810010291,449312894229931085013247414266035,284492378877480165836737706248862600790434794997396381064435891,18693403894351979699,27305914594833587,22310466954046643,5403826995666099,13547221282136755,5958322854507187,313762183077837253299,285137186405043,313762181857179674291,6631423824048162758351714025752826332733011635,3034705258936611188472547876159355501199765171,8212005483435894268068800228724932172672286387,120094318827531869127869604275,120096141281973107124165882291,4538978568186291,7343672883526067,27589943799948723,115184113055909515983984801203,1361642757092551152152353463891991606776057267,23417416043511219,313745547466966696883,28716512290288563,14688994494524339,10142757993774003,3636421978832498324613043,2236670609087072414507316242823091,976227482556060230374927623237555,19629987466918020085138197207103782835,309046703784365269107,276972225567907000435,269646952923287680389564879464563,37954071255219231837334862443734956147,18861419893433459,22033390557623411,34918908992826483,1748235429233528810830963,302526443496051,10791002962877273292769606769421201491660861878899]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v4 : audit b4 s4 z4 = true := by decide +kernel
def b5 := advance b4 s4 z4 v4
def s5 : List ℕ := [3683891461567346592435635236950047559288243839459537205946099512364338916203680258162238593125246026809343,
145640236168596103216694304651088487845222087243896004850653809358290529408406293046521855,
430481623667,
101153405555,
2434938769494506840941998799273501356526756761686058172394437202565576864471745593423873728228827308360595815961346738276414346823188010377263512930481502207,
30076890137635444280551423,
146583230030064558322831375933945387394969212315251,
112683606438256036942481856262854681807559623041641199618481151,
3041648321582851404758871032286885532803379890201021439,
2584470769654309120134806027179530685837487389378124673936479184201905187304794747903,
1932701159191933515929135865449296937676180189674191997585675236238380535351985151,
5510288482136875968818815706349380151897840578349006335,
469901268595,
64071270071473079535316638402244211,
386796478067,
195039823753921217366781144445953702031340827901577661052258680089527163288768770918628783597218551412772740412074381884156878846795077883444661567483360311021956607,
102617987386089464158566854164472179,
41311509185479714889621203087973483867986401454526630024703,
141747491187,
64888988823728763370795831099060236735768332883076970735141068231694501945515018544639,
13917728597062176043627791306585740337580938706611008216561795013548112980905196031,
3566056925539299243495075775328381421262075747899353853601353072318758565588232703,
227386541637246612851059,
1425678208378508802370254115597841565310087997980459192831,
690242009708373061919924740118026600959,
696340570254841328901864764133740487114495,
3355726779856158215228740465023106533310847714657824511,
969002287150022617720921503893468025871805685618591726848810579711,
2147972638268302734119585535,
3355711857094009227273927669002396065989541141176285951,
36997401199042022632639820106211769388679231290359372172031,
3177890649905523,
1082540416376966304358387966314950054655,
520671282547,
33327404226212812147,
4109048703583795814306012467688802635062721767232496383,
10732060299018373727316730269293543640982742358960669906321633182100055568095902975,
120717003619233394510677747332303750768765719144881339516987147449367162111,
1368717217750427846895622021134737858485974033621438855096784964979,
31865377361083032666133141366240511,
498166424831,
237760339315,
521464300403,
393683981171,
4173841800364641139,
17491024359251515074294841146480856049816691355908107886856151460059110360521262683994789761981972593854535273409356003583,
235059534707,
320237758323,
519886002035,
359081601279,
456793018227,
317539373712843562025569899290062781206675067423385391700696947,
29721182451,
59769103821159229285753859988199415545306816942653649755834487109645484528863179545037238085502048931648317298044450994436570458019797319266003815981505897805710856902289551615,
321779691763,
782874883283609424661990154646595936514117781586044983433324749557009645332037442320947455466885323945007713385644956867848287673235759926599935,
976393740390966129199075030392363513809966281797838579237832857373540223,
188085594355,
18450253716568941233600680723272645039209919999802656527262834051821185097653396199415675583721343,
362437048563,
28768004145388831987,
170188913272706173882858154777508656523953224780086033768941918261585617204859174453826432888162290213444695250799689947626834751636481852993523171974794601716250495,
118553040115,
2206269995886231161968831675491948918378652125745730530987603675007,
269928659839,
104785607444882550906984979877225863384160016326350134929443392660555710386048179571929144088915236486344019974468404994165631,
20395476425096369182227350567612145960098561240154887975807,
261059071219,
433300888819,
45429392617393399806771101568094050383863488287896853005183,
1036016467490253919096718067,
7696998549844062305487135129981941495775428542113748073572448020172999796109257488887502937645286213387672959,
2204010310755598397791353744269446499400593920736026585190212365160301328578922997907931426175,
4035089415935607400140633759023098517165605444762279212062859327334096866811119001696160735628201423066495,
58365044149918577308192830474827467389313446797800233279604663700581146781471574691154159845590399,
1911105660103057520505158015,
203056371877105517578623,
140127731635744830094126619252265338344725059438932724340129132267893191039,
802437824101632060276594236739067618931008810798155045983050491647788633212320332257962095038620963857477069342458239,
210667305959039,
384279073523,
4819142459670465885990298135754492878221955925514795888039687939964465287155923228014235702685543162825454458583222302825522546580873096989666943,
4182803404049139,
1274123009963973843668775404627784963341345083115844531874621158353707872505982548271115770132351440057574729297458540698015095935190904104058423844297945047223678209009159922884250736852544550527,
2071982856558768622781877100193968024526345101702055551,
1607296301203747758926751612082514401587459110874433374955273976447,
13303754429816818161700414335193790350895298626575360251575733093337084282989046887737494634975291746366253695,
1424973152139026953028426483,
1070206366472054238860566204143059736544864106553504298360232990379569049691705205658779315260527940605399620035458639545784234623,
404433322623,
14208059123,
90993243933112702644552106499256890027239245282426963370238383111488278492250516711587407725080437432506635845906388103171285734722904728864266013539455,
3159629267717302949435695524647445050658871466910363314187520726771,
382562496243,
17235884669763747571,
234340901363,
4057408380400481272326402451469636489433587,
12119403385642142195,
70844689737008690889379383807531507,
445835232755,
250424226716693448573233380539338837119,
394266007027,
272635448819,
133351614074166566624772658517138219095272413423624444520471573785511580799,
185303841415743710005468821311277419285421506812093097666380370928343612790783329564829611316218275795857084007551,
440411872755,
118630514245246157807103305540597887,
17236092765224199155,
26554526672745862532456973887795883390301186859591976090348702231869281054463497465280140768023312304405596997949948257779747136524939799426408701251672112916607,
4200413799633907,
2268732236958707,
18756012101501629972338487534304375214210790701197129969791,
434237758451,
6480539418356991987,
78935929851176946419057186345353751734918529985709245163106155463245227096721619574911,
128197888672929533105084547836949823423,
34116987447015090898266841460462615931858743231,
70477534626109591705457595427189423503495044528063,
823912691385692853078710259,
33401721986593918387200432146632335431126397057105650676893025833286661504299441844211,
7486527071575554482163,
195310796811,
171703881739,
205009635339,
255853844491,
453844780043,
172489462795,
151144475406852423579914517324154121583518990083590089026134880789459418967972668763490043708648639499]
def z5 : List ℕ := [31316908913650291,102998620308537152719348382323,20093988501775987,285035723994739,751275919741218872607902062487300384791063988700220843216731147891,6509455244595108708040307,508578341193575891315,60941351237163359007218446707,109024278257366246306882988403,102994900153090950464048077171,23417418182731123,3034557198952383379961921004802758222380348787,13563702351564147,2078353015389555,6773084642100083,27590755734614899,27973609266012182751693812139885374323,27589876150090611,7246040174308803487850627025634294289835140979,20092529394530163,6235365158596467,17364036761458002356997286319794794919086314873490379063155,16905610417234163,13548029974950131,34641901654518003,452973742964375060314889726162916524366067,27647323289179860074669801233227719923,6235640108774643,11334679324323059,2316575851962809164385523231440115,88376120871797124942599938803,20268811692552947,121593119819967591549443709080506356789343809448691,1214054570141732281809651,898186520948213810803691098416883,826856773363,3636259384231726858497779,13546397632855795,4314653723327558268953075,8681835804579360105329742323,6509450610141902570465779,8681835732058762779390540275,8681835620248988885746583027,826873550323,6234370071457267,2269738776526323,13546397624329203,37359090487608325107,8778598030079270523571187,2270956600048627,95009744140791341568590047537264756043203407325171,95009744140791341568510657826879038979064201320435,227037543318861934579,1822640469669930249502707,3464703500247051,15520276824731659,28715911352526859,625718209329388642646027,24525723760174091,29100241937609739,601111251086370775522008404100103058146734592166620171]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v5 : audit b5 s5 z5 = true := by decide +kernel
def b6 := advance b5 s5 z5 v5
def s6 : List ℕ := [916974077926411,
92821004234417420308282371232998127597514117448529549496298970196337910072400687300607,
21074314051342734649563042645008413163644989129780558812311551,
462397850123,
104192201227,
1396031960545933660354144779,
512627137035,
4745633475028019731278244514037950132413963,
751859211,
2335835046170123,
1127179271569853160933890155976029660993854773475236923070388381519369133013538386239287646762335138335326763008509649311023892954827641507891538364752876196537627799456067525610475202290428318411643809683455,
29508287851721156607,
488456192247033271224096245910228304224855345257471,
100872715241791123447307,
7833483806264330874052268259405134442656283769906405895681007733134681011629097716803402886143,
5397372065542144749182509818208297573079143423,
165250089227,
1952240348941446844738756623224606391461597286594790443523766608702717190814700915481759675428827713717247,
1896718615063226041673474555523497944176281576123518542235752292717458521862331903,
178523766046827253552060348464319506807448855246958296013669218313929665620603771995735364328594550838636450804559359,
7253140094135440895,
4214025314064982767823594000065996678177009174127207935,
256869757626397896044654687251464800532772504040401214868703555386237190244250990772479607453071788920047797172735,
4196487682786742914798030114460803088247295,
199376326923,
118521710859,
362825111819,
427476674587082370059328896079954326431007434374926353212976190270268232873888799974029358293088498175,
155582153995,
19870455915907876788581919248257315413485541200813502422535190414362042938814040551041889252602627632312651917512947599233220561974698880808484410115048464077053844626343622832400863678150913818130498074550100479,
6350762466769778600808576211261960460697374371045644417078144715305395689787129599,
451036712703,
2842495201433343,
8515246906640855604562860596320141169288959,
699266161808858175132028812415312976639,
687191083063601919041313720200783094589964683168511,
302134035859779647203159035359686449014640272535531852754204506081950967238288956480320255,
37200856279132752757209272553781370573255389855890116975640088058223510271,
483334280459,
55905693283506768415289213685946888259176633378456266380281637739510633795778805226576637136989522724870483007173597591100372075863727594751,
510790625154670058077269508009918299018865806601770967558784817644723738356589356213768307919386733823,
720479656679719179490740930942973471566910208827414533458875783913747953377660218760741314117146612095038459216982780185724877891550612190463,
157159368889760894817739812913538303,
828899347167487,
1530420703127774233633477973845618837711478060005609357353716525451519,
2438836221220566551137357078775020668244223,
2815005058067859924978505397152058646311905147324785895184570573900895978600718733060202538738904362639615,
4156938023348697583474248034232097879418859611662348340795283058603863407939828732800742707889907070566271,
214651161867,
203967826126040606014731,
155582284555,
400646304523,
201925840767,
266223569675,
2116039727203931236694199116720708873497132242887539467,
312106141451,
3534084433196566571427235704358109727981428972604903337006696448817023,
8187989654529449401881117248836493718873983,
52913908907957883198335,
89964226248491708779687027402727919684957363793511693951069055,
568946938593244209003848999612583011998927003670677302878575886129430190355327,
2397370947962905047913504279034254955408739482681999255848076469119,
17369355947241667967,
5336077654579532863256677420354422832359604301619517998482052974862972822219005160527162471833381161929439480998178033253459417065722505058331291546090077926438057943231871,
59764496139,
10884322377065551231,
61364922695981937710182129327104214526407755135,
416116797195,
3291435106706358225898759944164776591063423,
141702943721163229950118849791816935271467981459734826898748008379043812115317888936441064029173959963074198852096274768801890101250334292209885569971981610401379496363104007336404784202541439,
272067190539,
4809719457769271887883630443366392797763313453951869981414448983201952790965877225318623156591692871561638271,
69451530589995630981915161138339702209620058320645141499144304669229048191,
18032468358849970315,
21269996987143929085667292093177471,
67680907310619142961189583317221515607255327978749003385794175,
658689807828559636133310603,
672642644279259436596450001165248382737252135892607,
545980607312716345807262845735556301762863034430045900295978342922767803261117112232477841018182518399,
6913457766315172307484798955657279343859050390879472397219288949333493456426177153849772456569399382347078271,
187413488287043484854608158019890400371161475332390333462912161753690185934786957501033087,
5531981623606848316818820684408398387507839,
235839211659,
32072765792542841003758967531947007572567740543924688151167,
2929649982471446849587078045743752572022306338756988328609947439267872204273638191528185362794820167490687,
848638162255523908890440793272443989119,
1467922164077695,
1223529845849523198007889910761798124671,
10628358824897133366805754606038685355752678755110710176353262145814987294910609535,
9476760959201664630748648208523,
197453038731,
595118169179725349147252254020389531703759546537099,
225381534859,
1152658118772193099545500174667210652099017272829503615,
20283682943,
841572994981003,
219237408895,
185232261771,
487183033527944864811500410756323540755534447918546879,
8868791677395736176528627967770636538770059,
781668482311473026175970797296853039492440110403817074623,
59470581053176719137675005529573652357299748042687,
109154469823,
14511460259220736651,
344510752135729105168088206801124073875416558300671396719070089257366676667327,
76496753849940929829305356942410895170634499118812565825743807,
442640489099,
2929454521796235,
71400560493169927174253796727632485493879583004761827572485122011353292788743366487179858603307512722367,
2779547394209419,
321536998108782948298956353061389410408447862096831,
85503386944421897904408428304145284304013535698009791087744432992114895394604706288959326466055750031302674293915248179521362918122937791,
511083802047,
154870771417724206936692464903353791,
1585638023458442891,
12080518664437924748575819696395181405650050408920286783804479991037992437720540607,
50680618635,
1181330203033033286656940479,
262669844875,
238634290486902973655723744700434502790571523077217384697645503,
40853464846471343879045813685182543164811916369040022884712136564805483300384065910501930625978059389513309749485190807530251620142584132869612005656147508045759493753994736011,
204460968331,
163967302027,
134929008011,
22745609611,
3113218098892171,
380022119819,
34062630382813660043]
def z6 : List ℕ := [1198194922635182842903634970188811,34088814303666699,7685231071579275231978619169461593220331966987,553779262966800949037265137224407895667689709748028226506467851,11278688731691531,33796322460733554411926241159620357743889498664570736485899,249675362983414654200709925443083,1185451456880263276601866463916288118413602315,102991515281117514103133445643,34087747808567563,20292747335708939,6234369536649483,14676095171459339,2341054761280779,16351525809059083,11641096730979595,120093128412175050959570156811,21200834971968267,284968084452107,28628438865566864967209849444593838859,2062987036390228489008214256171011825413544556749724427,14966278044657419,15797370934802187,4912253300424718109740811,24772428246843147,33809542731382923,5393754787676774954201227,638215713482891,13547877812287627,23694752616866955,14133949319492747,24775422375914635,37172460573806878192163814539,8629968071755483656151691,156925504319909982859,329222710166837848715,28715775982598795,143824096402223727700042909323,88371278003134576620795434635,15377150720555715233659786778101444235,88370135784584541565771611787,2632507947458955,88371584748335182924586693003,2270686000589195,37183796877659945355,2269485089531275,2078215510357387,5339957145804082541891754140149886347,1801276084157835,37289578192467392369572731783882081163]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v6 : audit b6 s6 z6 = true := by decide +kernel
def b7 := advance b6 s6 z6 v6
def s7 : List ℕ := [5008013897990514228714415087326658631652547778326724607,
177414763403,
70491725804547348201397537387069782647692973139697712553138427430422320856525935898623,
430874971019,
15302946415927433823449847978891,
1065738428012543,
90907610584261382637567,
286352983947,
1301590356242728883871249928963712358491386147979774554380357349262146216884750317003380637570356710511934782047395736333060045823,
155387484043,
232600752011,
21467122287814811531,
159251951101595322986508620741974397130890263495608738918457419,
78519139827084623026932488774444653626184688481140195128159248284048050806697918124647284355567937795331413295999764371414327856528450275498971758029403816075473579183062287095712767,
377135329355,
157028646150144345788799052888031018620961423223148669535993063130152962537724492761078201548884975749716317252283064935605124856057059378748628941105022370187588066672443035481087,
17142147199990089803,
218879564456262103903751338511727017740720802478317908902975909006550758283959129624366205131612042355173253287999429309198454943869798071000623809624410486901335039,
132156089090522445195503067854437887,
53946464009917041248087016109764095,
1867309416750034477149943883,
417405367807,
2680443962485683446094322260349813743088016184560463190843631060479,
294408012875,
2744566397253638672600410112077980093700607,
4573740528173648823828809091211072724471991979936946380606861417375203245823868163658954110282661316553215,
236094051403,
488192437323,
298326145180297733152743203625799963135,
216747175912442359810895590965851497563858498411408034096963397431409727342021932576547346042591068671,
20697908100885183831728139510316755129651385991824768112530173944225558459303516226187680014528353887956688639,
2093108086899756079821560803839741826534756280949604026868180700927,
135715948881454201418169474116123723,
99042122121999396114558071868902180991556223166469275868589939202916775679,
8807109568813360895,
344399438411,
18729749629008780245593480756806425191135223448792056009212219627755886577477067884215131548665767735853055337711918340863,
254997356406548976462591,
93218742595424017599387985506629593826326126031793919695799619503647956062086383652204850251834351098037913121885105315304191,
2851432844340166214064883305601202228449549433255955914709327433951689935386950206877662178498584636521810871529029347043657230836479,
1790674374876475174944931071,
1751705565887640017210250783999,
510705889867,
2622389178540263947140945428026418709954017475913880442184033972717325027217687306218395152908247363114239,
12678452267746059519,
31246677541337950795,
5939040943924454889682958253105568641454415572738406655,
210922948863,
831918250093193923445224747157952242833013006946025249255774007310946757001340882503487743,
908452935058385202656619697531934097167913648914856573734252934711460095,
36015851822602814294751747692466955182514288170528833462666413356645571189683736540168138797638662323979259737976372592038449513578061695,
1638122164042730116785482997785637274562754514733764937827622981691892909461375,
661632273519124308445816454841983202524969623648127,
8881838697051813365118529202047,
6469894648070852106389056272784517688709917080126893672322123401624447,
258693694535259694721919,
1773176225205400197921694353439879774556828450173765707155704023672603523470207,
3037325662874375035285637219199,
4033613099074084223,
10869927098535164625043276178731161485405578454534820421848832445362826323013702367092124846341942979334701615528681447846435343137355,
17018962363219069801939644585926104444075796043,
90631609194000843107711,
1010441243648535556364915554499807445332365422680515252327218593852881744328063,
34668730052455130264843167665900281273181625866638599443371165315313094756313266671437183,
65364646271,
173140053030685945124427,
11917189379652072847113394399775208958814274738741263950788112622726980048714418559,
15708257044306576087023356494353556554604343750412205992087503608645381863658254704027237470659767963027717911888008663077350283118502905728594766017243446337575176207455699236632850136933037169287656931528659327,
4367645849158015,
950207910710372004405284994687,
5520699064366006427810700103115594389184642793894244581346495392910268905821546804164027555698242936801986540570688065859809310117050326278753919,
308299583051,
534139948935839844756383042646099678287664010211508854554705065204938367,
137978019403,
169282673901984921660292736436159984498711783749228525949900081470099066260282656651995975458723533149702910273151,
513932509515,
3227253458437756987571480879579327977319516267641469567,
37147028302291561832239279477546572224826653597144158894376263815433446957385664410926822715645524540814896772544308583041849067698850548682148035477938349984087640918655,
168335405536483537456951917448360323441645425962687560848339583,
1842610975741433837563365282802631760447407823768446061705932428184362138767429013213282525891982546271687253217567394674141019395855210487048804770035243526530357761434239,
4843149547397051627906669889799667421113900599448601177500298502775802854871387268980685740654981509114799488127,
494097879371,
221001187043541211576916131330636724949560383063987943240419949408996379204673349925264306421454546294523840223115917104761919851615105262725159974627529254548958335,
900529191225152433005931917547016454523232918031731968679678212570545669053195139999618175,
408130497287299010731194194468240082047,
178680680425138331737171164266107713979967484090459057955370798305218842639715752297099198938528367937387914144794930319186973841535,
32512900124473312506361420643412748376012500083493246070837777889247535609791973810081843958624447996543407206858764713882540280395123019,
80666286411,
451721020747,
31670639781191775563,
349548333183,
145970777419,
78007426379,
182000254894941173198054377340249321084832910880405540317526937958446228067468291651931130488093067062972038881402670484697174143,
4302100441670276332859263579969038360072496469943504901993057693406239230210760831,
1938763068431446413933854361046878565164237841820863404610098637514567657343640567743,
22673519442272255354787902512277725708749528450725189349311,
270568252235,
451772109643,
3095756498627403,
418920487755,
8044909116035887119809134724051827131880213834689225500801083255539441306603910327808766277238843020999181602922833879660286602360029068591984798613002927737825233591597181085945853887,
2202001564522119639692126371010190526561933888245352810030350985151,
365827483467,
451376305995,
348493999947,
262745980747,
4632899877553473015111377889036581175804107,
15271495402320734409405914706123,
21904636856956620382100583467474162226306667759405819972907483466783695832206686485654810498034857140989236054109512580444238060759972799,
129840367819,
144302504139,
201862938097876058411588846467107201054055484317774990158462193414735731144815467352437193853273300621628827773991349179821581515,
658926468598173742826120203340982348993833916663838818696666189238351528115374066784523467,
152092962377212640662991311365197003,
42815528139,
149507116101252263261636270328955595,
544013210315,
22161047687214975935,
68732982565717501865883469602504190147475814691536097735381248342361943378595582078661174562587977971181526145118764671431530115516754635,
326845749963,
310234990283,
6614285420568770548028274801587313946203456044489003504021676315676369645805062125911117668032904422110032998848370935846299508626367,
76721789772029953149899789371090734119893896937782047749990307474660240774328038291147,
434924995519,
64406310603,
2507673281639035920301908274040293108322960781428427292983584522985536451238808743857462114791141654404811,
9571321711224497288737991521554206129315071752503410421445678098891211]
def z7 : List ℕ := [221939191431883436939,2156818396342555954585446071167883,27423608156042222159205112715,30485678126147467,6234369447868299,18861149307080587,185225997527778044020937321804266688823179,2546383106643986033785549138482011773361957817359212619,13546110185451595,18836892889559394582734164062140620425047832260749148883019,11304808407573644626130845564332480587,59582596748404859818840491083,20646768403690571,6234369986800715,149772305017453827247661170064459,7811536704394163075097163,37954192190359850306024635314022257227,896490670667,862667807307,3719675840538349348595275,167810246090655081844862660982347,2269667690688075,659359252651653082917656264689482395205195,2078353550188875,16351421707727179,827957733707,1136208373684555,826816947531,221945286982658725195,28628704865078239216880254153153121611,1129285085592907,18299756589744971,826831762251,11304808407573644145801452282114607947,29101462566288203,59577984318218157680059688779,15520242462930763,562901806721671724952573911698089171922763,562901806721671724952573911698727075233611,7684959456246078869636366835125397182798504139,976097670597901899001376833581259,10172258781948107,175956206565590235339,149808263167349639747338995074251,6584021239793619357037771,9573854673609354341032284162806134139456482507,528200667400857066444420162753823691054283,528163449769599335004599688077987415089867,10532840998908619,28005613961497516171413642887088239183276829292202654067403,9301411755047627,7898067519170251,388660992950411786563175996433212470736587,125547430148445051327702118091,7137841344806880971784007314485698141671800523,12647496759729607668321317813065075838460497806328595158317768221131]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v7 : audit b7 s7 z7 = true := by decide +kernel
def b8 := advance b7 s7 z7 v7
def s8 : List ℕ := [6270640578165619629957622603336482043195560534156067758080360780586683266069651455,
3369701462013208648513697758745646957002849944974901308904522018815,
315063357899,
31175829963,
149123684811,
997878993731461078200200325149012796775305776902528725539953302566402857231434899010131229344189194625769348094194652776887015610690866104676027663125485870354420971303636354794698104815931788114995951847634586517840589670450941303071402883285299361841643650344054519807,
909814890309023286734350232927182380859591891202293454812960671743,
85079653375,
6494449002599068351251465647362528910797823,
18258701489526404818683629005219352653780930685982534052152032912433874804795944271817578053834747843721658187862400551406292806849945004769349640811736622424219957038655363044023108936438617484317695,
321559158498227482914413772444501349243349987124223,
46625998283,
2515490314874102941679599192127575039994328080875205625907911851519,
223268296139,
2291703932312992498764014320763734978985570451161385734794549827107215259290660969312149032749605886817255032471252479,
367668317643,
884236086713353825244349751160987045124095491373203874124632145215633473675343235927852041528019427124150221795325439,
478440825512669551807635112190466616218567520315258436629878418610293075551218090352541087436080052982824441124745450280164779519,
490721500619,
7912954464453193933713300857805248095874317925367268956441832112982659899024939027062362817661330802132023346429561404626049535992311437146762676473998125042407463044580585123999111679,
191139303234854979070079171804525732937276197367969659347448145028228999679,
536764072907,
505986052607,
14778034921731418087703027713946363952779166158063476185550800857025127449257468415,
768166549623114530675439741363303161800097972773867626928201937765649570312696366925774591,
76307870571116499521279,
485602808779,
1531614094917587915963463423,
21956578133915366614783,
14945215513862172980712261168974199944030391447033882608535885859308929458764457724492704237083391,
425975377783267299856404197183788092182269861359168632486651919872383198770645785529707263,
151534193611,
456475630539,
1495707252516811,
620535705671024650872406757233731852856943182299111220075281231004543969708267902966868873530173822115446057882410765130737678610367503336982780424141382315699285537921463039,
10232594498567338351516756204509565331307999624667533513329697796138017112933163775,
116950194123,
22479196107,
4312389700705535,
479889194955,
118518051756589799561285341583863039,
473829643519,
24207216544101089323,
196823187932300543,
864708506320461056494606024991900093656316259149521423435900883150007407963390156485783004667366706084095,
3518110729326635,
560738121775855230920276734140409636108114182878118522179774927228702006656934690783673934379816008418806985628682501491359677574714663749887,
27134463637250700963512939981070817581028294418481483636979606398857471,
66046440866631115671527371564839676530153265232056745971230688380050907959535050973439,
26726029362593510158841905359584725687110413259298203899750978449530751,
1781553663674522253215713323,
1089977296645925538539288028737821525489785725174852593721558697571471719487420436819306836382142844432697677436818494444645178733677964820847984740360070910795677121149068460265451954563302276826233984321555071120658303,
472636545067,
20618344165437545062264373350130747613508869608386715110407575697275174318096805395512056316909785463328789119383893943023487,
48034083141179927557613073974093896539875952511,
5115250902888370846870778890464129671106735556705770367,
2705203578627115,
4898153722422987029537243268529949334296683282942795979362187578696174607855027024261191429368267967569161087,
31067229930550585102094939080103416594270173642482091646490792247084953790791445567843945236296575,
12547954240373200512917970332555715042449269034131335710882865870693247,
4164421220714482769027886682256877760993986176027316055500203901115775,
349144896555,
1684441418529665122447419588315755454534055914669307145760776538812708934937983,
52760142469913559152989730308276132636406267302937174326418562161800951941713863260358736998299007,
462254308422515359184052279335116585559423,
47936259624958837459119523555227835457250720684429920860543,
36933201979930689932130041035457540336572343899298538326384006801475406764860137570303167635058109758565247359,
141332218502809039635968759227197663614462434376203166805258986198253613957644475295281079731831084236796960028281575785435079991491736945082265405845887,
17740200512615131753918626330810871297007335261779696454191648457556867398174378384635601796121377269563013759938666294664107880464270689867218820681317106049407,
280750735216728410472480081219122508296626331803015748287782780616870800938704076070380571094914182008905450159054439856911718966375376404205735284377026175,
161805422830534357973141423119950811129211855261149076765529966072457281542197462970654619886688195809297351411224891173300982667116681653887,
147212564377900058539673313986504200376174246014611695992428159,
491694443563,
3729530997451751151255973893673460206393082013754615423,
7929058939286359423767567921027072769022156245885712613730979567757094781212497013721658194559,
36649327823268170326889611331191770692788249885595108788089904604199829727592964746279805256886911,
14209602178607510143,
207441312792985943618076887774402859823557368720444633446086381807225317182048307732316840575,
26960508444390698638379,
1428300377248401293594273220740178514536455686708889802860354721684552387255692973314632397049846575949910637760032938273773940527214619528732807679038094463,
2213369653440852010965572027391057300804179145948285452204469732879305314992507068590902285482694310764460000823897215,
148534141866015021830383186756876019404741188507401072543501759285096972013947651841791927122017683325398183234540750054651007,
1720025311198012238252614856756638838283841507346146944320886329247191054562557628696365200507669407485893628799758987682343921666528942836598216341379754617533718578399543514411630357081756836895518334895231,
34114466770061612508461917952593303306873562658080531405006954669909473407,
1356892980252922012079761692474451367020671,
43173449503734582999891268428428173260206433180661102516779244188207388921152499619818123670542006896372963640397658463561800593220795280884241027199,
10173973200332352107467186047491499743353474709058570903410787845735511649172840575,
353250994586410316452838789210519231627248116077078326657730178643166664575112255386448336517420974015,
400781943100491289974102293057675419943798406795699199144212629081078706418180229528524146092440844186460899979196228170852617960251481903039,
400781943100491289974102293057675418821882586181239674385050904754211872215201241446243897300746968878082454073626878909345397166091188950975,
29473110652328101823,
1225487040096616533548443201445567166155175284484339535693356621769574000228222395728624548526144565320275709285517081515113077249778398636179950275329096932864362685563898698505013194796532257716770185313215,
2202001564522119639692126371095522027940139818582977591092741925823,
1753850869054251057691637359825701606920547878133707051241945250520828580230079,
118371934763,
756145185107798769392992665699086946034623,
3234276972832687493374423273997163933786172507219151237249818939749326685361855254994723722617853736123839,
616568249069796928932958763,
7308929634240542771762756241963,
399025773925522762559279138054184340512375091390519800970923455,
3406985726115336015759836518831323402793106255296845051327,
115568444615342789243118425867403944289317641005048075849657053952499430147519,
166405805613953767422260272598010895511774642806870293531025521786177976767,
85581688179447103821309829598017299282840135371395929070948029155313489505201447700680857704415095231,
37940633330100916793915479976164787204910461056504591888083855828604551456277772890517424496166039999,
542648375851,
138709274827669166180323845562085327039905927077327121579643333195784198207086490381915483250294870489481175919875436579414463,
13359439788768526379698729615039,
3166961432753526896596477878637248305006632970072683806666080895728710649618823045194014107514780630653896889857618228241011472637635511490985891412095370943090029631205055,
76584029308015832756276276047115967,
202757563244052867760704984833007110037494393269840905098139348121390075583171339188391643999949911303172291815103,
465164949601766132235986892939774343105567817996115639936008426952028983581375,
2816802810705116076836679541160477905799685260564144548215118521899,
18097164715456942665237537584645639667422080938850199541147325590172538145394409142050168333633749425038011590117049327211216662698019531508239400323471685601983,
26178836011,
56685051324560228730161578595482480221506775841176655237405113236099822314437591292629549181223915177879305985759664175259344197887217463156870805968815384497366789229609808179665581507481910060100721922143216253976058554479295,
174963162802784402339803028503481561440786565386941264916124656855118034964807464152470390789969975077110938604454591,
957116301725096496703268033047984601394731,
10274341546823060446120375081456584422779727046883603512516385918955641204209110802388106218807594309627538225164114174708807101160512703,
3048772068779151499545623111242770217439627710828695638689373011725503,
4378762380347203375951270313715895153261495394104615906989613674287677014881915009499467248831,
4861239614281828449648037677137576237223649770907263458669576004159774989240417925843692613974387092809738435866115209790723304982389731406234815,
38020574751602033504562021076500194747736838862457147893207240809903747618258262881996538754934675284580088918694262844293069855434135743,
2205794490373006787399869267456160754481453200040694543736689925959705019099857391290164398256198871959743,
10846159002017510702673125037766019701404944684195257707988113921306815,
1145909031410345271995586291768270540111962087379630045308123917636384426287802832021341914258166199187417386812792127100713853119,
1676080170036133226378857521863402149279942631979706103603296249087254140470058539,
546438398251]
def z8 : List ℕ := [9648941966979531,185238923250306609559422573271821399902667,12749456448764363,13026567468197323,10145836688274891,10144026558819787,2522824157030621006311060547744337976249771763343588811,29276577647059915,9397809766595850977764144992904784041096582091,30485751395609547,586487881055179,897786722297592823840578293819339,15520259643832267,22526933296353227,95112021048868860960715,707065416252910529126443,2454029753654165119067226445917163563,41032868899148912406943330535467,4540247120853035,354617098559604231533747624195871103951915,24802921294296107,567711686093867,95053543267875237731371,120096810806725102661982519851,32238182241854325241257200959953580587,487420802597037239639896785750571,719554364627191308204707672276380012239927851,27592075100948011,3740816742004267,3636379088784802215865899,2454336477957425049761601845203066411,2341020936347947]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v8 : audit b8 s8 z8 = true := by decide +kernel
def b9 := advance b8 s8 z8 v8
def s9 : List ℕ := [130694238562728612243188315365416957711128540642005349994297073628319479943281341314941174527340515069906766151042927636407883400761197203770237850944103728035590422480391298047999,
248056934699,
7423064136037486591,
7778842010658476474625806166586116545538495289168955275305483084486854351128689776665034073208831,
4597340764429094626727138406526144053942884315079460863,
68894837035,
22042041366095832506813443149314361094003899812645832514559,
1597239720576316075007,
120108755110300537596013978972509947851726232369041474592262507487076971519,
6229112144708488049582053142872765909656499063369539527623258633943809068634828104558778631167,
5286910413463260784226473393672088550607058690038389047880584669903101299266515663155530461302593553955027598506734695799067846930050585790676479,
26640021073280847182323663649875139107535100767469921241077017381676449458847604231267773661081087,
10580519167565168919021298060292841734848349960704442315525996581419016452547573247,
270659904348344049255935,
9588205622566576504334724608859288627414038134758454040041935553109532668705072770670645304562086185237072789953579970369435599762002622356905687551,
274373174562884127462869503,
1189466176046982711683657342271051131852250229913442671623124547883,
12416410248790172971,
4290185795462101559378662748671,
465260287275,
7106048259307973187597256304840910781276671,
34303958783,
476878826211335506762727254154473127206592788294955,
7434763563,
18610713575658275627,
54446641963,
526563765035,
146122140021930513988355561416391467,
692366643895259336205231915,
228343576363,
266743410475,
180554661675,
1848558070811975913689272063,
638000303431264556390302845710812993279,
546184659115,
30040072250902829168373054273222534161355637262627559327487,
409551073451,
339220981931,
148949530795,
876232050445936711770172324577389958426337700770839295,
31127637832872905471,
525331583743,
29493345011263070975,
32889634047,
143506367659,
199931196715034514912427,
512593743019,
10311628001999113040444748963334616700920210636658925585486198050548991,
303374040235,
210908832427,
548063769259,
320718858923,
20789447511999193631611563,
4965820327138715307,
14163063687485090266907921905323,
30494935084231118507,
2314121731716675293192945323,
3705380155974059,
355284472235,
45060801909356872352403720767223411321912134898642298378886060520649847245731130995149967561372317179503751286256365064554898085332004806482574065514337590166516991,
1624761627223126484205266175,
2181276214383444216285975941078645766871295,
279439529871932627728253085090359780866218454771967,
696169624189235061403414783,
1230672728801535,
2847900947429231621605818699269871463550246783,
240391283315621938351999,
4556359516372042759542629617655883740305279,
136779975083,
146552674844420420983211,
82866169259,
67840994048839067210042734605033387923852904319,
3960448329217451,
448286138727334855569081721918789584040173339859839,
1778933150215338659900660941557460681079187497087952270515829230463,
4129322750291257429881220490254107491146323224084968319,
1543856387710630751643805736717364823454963801702472100711091946367,
102359189777835,
240705174955,
238160699409044659859250559,
260645340075,
14726275112493922224963763321072653693137558699587759721855,
327731653735506215601229736325271781257655100610972620447307135,
59602359211,
28804364887894009774568959411236969483539763399221258796239101412973496338263466498991188144981189712496127598892055038141158373055587443587388281358576838713919102187345965502388145673324299040478283135,
17008944782947323992863051215837466082902933862008820866487824077661360517498120538617514067149772647942958185587604978047,
2809423926225835,
275640581035,
855852437375359,
2935110474133887,
346721083775,
25760720811,
47817891451616180665461644175242328190969510652930584975560891897140904452050509552911802957135487,
11975436689028157241763802140287,
24331657473323005867,
1771956147508531492861024771611093045545447606647128201495802789324245632316600350811251275391,
409198493784428707455714425141109014474293219681919,
3947920683292374726180840690293189754485375,
261148209067,
2080712502385451118647388531367300735809537085198686571135,
83152090022811304754639505524396732507010977491721298564307266384098062975,
258687205291,
260591829099,
6934365321377690354127405936747,
13825329259,
21703784555,
1925782344012273556469671019,
152680363115,
1182150867920450827319701375216762238883510164760213163977101609517752820253311,
193231277194385445094870123,
4327752721734545172879212920521501515218047,
1306480349065170322016266208991483031449320480823817956431912966982825310617591768002430797519778890683959208515941360107664264319,
601302073579509500562009872290190586398074995081654417886013572055162224340378692762391679,
5372880419025568068234310677669199220126333431751936298393001190577478824289625215,
5555058428210677766257840727759293248690764501637658751,
420895254655,
489028690649316782878492875021301578859,
3814694085550699,
87708176248321224536762750063178347,
108486280080742227986427305046044799,
85654724155234731063737429916999807,
4699355731332633558975,
150014947023232773064056180694151103,
108486280080742227986427547199302251,
78069463659,
2858039435421291,
61747418731,
9859976811]
def z9 : List ℕ := [5319017257391801799553323,21756313626388779,50469163,365525449575470753067,5393737148705806785705259,83111211,50478379,1218536734297422603248427,1218536734297422611903275,277099850539,4540094958730027,896461367083,5681245924308779,50532139,584633843499,74652238035992862891,602615918763,1702068693163,879641311403,17032363,1226402100395,14082443449625771,1152880055555797429845163,930370052779,653353317035,1894540012203,102992027294642307029187902123,24772445131015851,2196708679758303547874187476481707,6286559554911361767059115,27646813886451746887149177711973547691,487029529149186495354582847381931,3464630742888875,4538961655720363,1218583965556723570473387,6286134460972597913085355,327150755404908504512619579979179,913466240427,618723032491,50561963,57293114713754262283022013355,1911452478379,947282525099,254260069536063760299,73945503027069728683,1429301563307,1213666791368304760995755,879632588907,74666077918738788459,10147172947462251,1116843784299,69965173950612398953740367242347,127989053095319514023875064939,7329718970773757521701995,35683435,52650603,18613999930241659499,346771630699,4538995479624299,277246846571,27646711770369074418392681733758785131,27305892969262699]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v9 : audit b9 s9 z9 = true := by decide +kernel
def b10 := advance b9 s9 z9 v9
def s10 : List ℕ := [247024541695,
173563219967,
320778698347,
382425457003,
333300142443,
1144362105855437163,
122940312702331832723152687530366779624490783800179657337632767,
648516974293295236368039645237120145385641628823564166034818872872549708629686964580484678536973456683338916480600063,
263311358315,
218163594603,
2678552429649859947,
1735513205534059,
398008352107,
18052476838246966123,
194490602347,
1558593910094313456355232679002111276682450024256106924533696826654785491175845167941531415287182940947319590268709932228327433758030349830959199580139007395171806512985981844964874226925341460353303596194815,
34881603139910073618944182163347498973959796227760408637715784341095105809859115864472496224720072006744734152782588295669323358430918177129461001137754326296789765251058323386546145119231,
1461516746010962075031753500856147290470745148049521552773524911103,
19845413365168876784872592667294654969171985407,
2156847474494315,
1804731875503974974360509291,
68317399700742564906928183567359460729366079339,
385398699883,
401896992619,
157765435243,
66772099307,
3986839499010283,
2381461346535659,
549103433963,
56826356971,
280433620203,
110252936427,
108629325454423183162879,
145652207800092390641151,
240475864299,
7746452008728504304020785488619,
4345962483791835618490248282676631812297451,
3945277111855188398590091939110367455782535731204442859,
264936086251,
150237693675,
475049326315,
59056004153225161045503,
1072450024500971,
348861921785894553057445422802406605842732855164651,
119063273963,
4920811826142225975737750113791674847320629388457031307768778570753978474585944555,
96125577048462304506268396902499839,
15970904810653817601324234111898188287,
378957253099,
111891282411,
5542533226678982583618998832840424541530706027796383211,
55913769281774311208427,
178971831787,
1171708776694554740120943268338462190079,
171746185727,
309185576427,
402383528939,
4197453008827371,
160978026584266477460680013771533291,
270060443002967887281131,
260115300863,
2304863780747069419,
382939789291,
545060573163,
145358294884450556531439142136045547,
36799785525231582975,
244697415707,
545088065563,
60175961432504568310628394022878717091769175807,
141658844554380994107135,
31148668614501533723,
462295037979,
6155672710436717977495960072916450886968347,
432441133016687195662791707214305959980329597352620209074198369307,
142100147189724668128406048299841899577901220115205049257990398764814003227,
258635974167491075147598586342069888004150450628011669157868134901436073689216040064419612098758748642617263536605813202005842971,
44646228591204937623367897509517052456526529051,
49752049412793337366271,
11102893961920042698378324242971,
8746997062879747205998370186707958385815535761096806972743583404814649401065413708354022311107181920404259467936738818156979466234106443051199606476550845697696746543737371,
488242575899,
22990517595440339711,
2627746867365403,
104904709659,
2522638390733999834564619842022506619001351427237141657354746272200662361129648319561628601181019406342283658262811904892753338739721521068003113015286196991,
811837467005695,
326361959963,
34185836552812387867,
299305622257192540111131,
3399677277157554353277306313846724996513816641192708424082151063772771808344652025817968811181090427905431322037882020607,
3125732826734531521145795076693095058723099,
480130058523,
8719131891204443785126633734517375467190948404100690893396362920229147,
3766041748906630399,
441234482459,
620009489640307977931179189799274206845266234930505805317196797211,
4571892322875805458124851160547008951846995851355604581223204584168994071791889663,
5143922498207468561363438671892025035583382327658297195708121700083866949509678242793479689471,
81480040155430303130879,
85866171675,
693575477476914000332544255,
3623029006113864987,
1486089205748373264938518599915243356581876248368831062524680131640363910639593606212210268331325374182922042118974556083686618790455551,
454948069252746078555636339824527422230712607044626388438621789028438152826826052214844498892945191167,
276276029027649189788506979719937479983861044648345677879017917133239129499675939724100079040052956788753225310463,
2696170342522751,
541124379419,
26731737670330571281534882437974084110856451299074302449492081374708264831,
533816767259,
986533522344695213819885732435353476886460263430514165909897196749043034040967673050206041983,
403687435035,
900894824596009416948177691,
559298445451730055042797516945044597923140120692507,
281115696940927,
1776910690998043,
10349183803491187532121740632444207677553757979,
364681027355,
4273832094974107,
1475127227642068729672331419,
120505796127150930796152649666140810745628732839825590855361172150264184963572345672279181816377832322334220626322418414655716093741497086634404253567253530014306202766815779711,
93819914395,
8830054692470269220038296828059,
283574516618171217942488845450979639865648776085369812871962748454690614034615937492010139,
14144845308975019163,
566680913931419,
2544542253542271,
189942201499,
4168371924074131893236751709352984679837246094720815682886639179466336245109822351186836731822655147958939]
def z10 : List ℕ := [136518189685353074885347524203,618993574251,49873329866866454981367771499,918718803026626582138839385680235,1198144344227218592932848527948139,30410072652785003,2970585812380429548424737161193027099125863369836615019,41007283944079842762760453713259,619125710187,5653622369511882361932368560100008811,26595533623217944915414150712477897579,54821995800112161294496459627,152247024722910591851,83073762039033406925535929209237431068523,930305349483,43337877560099861801669390187,727435255659,1787824529643,43647362726848012117530931435,304935481440130087332075,1971016322572474058619115,5691162208958011334272235,1808350065899,23694547009760491,1340181659799473117454336582163201259,18891679057172977985502847723,120622228430085456034467322377992259580651,63313427027205689549229004227415107579913988926187,43337877560099861801669368555,11350985969870571,896142448363,1084613016757598151489120902157869030074595168969985771,17770299650728311223849470304500582758154303915408270393067,34087854562886123,118715698920032122843802073883924414619695621091819,2332275578661355,1198098527726030050832994403678699,129971408575894338205467629493515586711623252045485746491822594702099947,34888934328036395623931962578911122238943302786351365940377954468896263776712171,585495490027,14688652885114347,930307466219,4091553678459056453727211,163593964860472662433549925100523,1803574962352825838373126115435917551738781648155769835,463175820930942560235,535809875721173923819,12472379517530091,392380906554672498279166997063217847566315,10142622694039579,29351124584984603,7421679959270726131733008222406852669501392923,27648500192552932202155269709977753627,155050570724341345924806882287503861213089850631195,95015127082025637552510280297137667946936204932123,95016531832659510352980662642942824757294008437787,13087266117971624878211359144152349723,121599006868261818770580934648549573819366906012187,309021072104639066651,6719249380945393228784802972998532310730336795,997949078043,1687443519454280925827073881155099,1687443515091252449909459452442139,186164182105126546971,369512477616084565531,401849161451474837787,7421460495996464446714227368116219257521451291,15520225282025755,1803684769777773913160927888232005571803080446378604827,29100894729667867,452991600588898576170250165508501448701211,7421357688185641486730604445460998405706812699,6658477709933377146174747,11363664081986331,278723244827,102992026813772083753499372315,476791625631498894107,143826834877301220894308435739,7881058048495774249006875,66951902613513010868498513158678617665307,11918190841052955,5309306197306783057420443,15377150702120749825218228831690698907,15519200057845915,121591181371198139950899818716855864231700769872027,554015832125411903957372723782612884193466284260926619,1687468439495852023721736029942939,2028819324240124201419781017250971,383677171524060593307,26627196579998689700357338315376370331]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v10 : audit b10 s10 z10 = true := by decide +kernel
def b11 := advance b10 s10 z10 v10
def s11 : List ℕ := [265766897349275,
11041914622020219428899986147995,
196069773112125356892159,
216375510690036683337727,
45665701524539978390232767841399783981274986495,
11043027489887160466710392328224005969853076725301756330056805857690510689018531300404203192548084256753557093214545209343,
3200964858093071445211376487989115799284484075403130021275332330148898497110980000767,
3171497523571711,
135193787035,
341774132891,
2302327215000554989046234447430700502374043,
64527199851302574135560637902436748076636923690315354755046488407491752160707496465407,
299826554743367455035035,
308203815935,
32932305145506807853431292027517386898097980330959574481583623444562106717411149244025186379554229188843843199435169693660223557783879167,
397513424539,
3997213004054939,
1561334098325915,
150800794128849464237937838275578267,
305768117500141821006070658475191545235061239510129895823313034895285489605995747342241279,
44323067391,
454654319003,
5673945746805112741114305927651913109628415,
631823053608574219907724362694222484702723116764100419914122156543,
296521917851,
4178440684268031,
336275010971,
45977009285584886401755645766627884018348420507,
435178610075,
343120110491,
65938740173424101164212866976883481527885570403809849425804032734940320667,
9960330112319843227,
3503510283710975,
309214927771,
260755240026347166066587,
596348895990289020878456648001721272935270986930075,
3585705766178715,
13971275319722597652382637957019,
89488103179255466622996391241578034775592741200537248878936575,
436389377178404036303737154838749410322554931909767411563595678637751569823039970339344107466720657499,
260032524379,
298122616616505027550975,
1318515881694789010345373910127939440383,
141641792149418823411803,
361985555636887677670549257299642286908907518704475806404603593343195486068495759151725319920780880703248723561602937298023667455,
2247897967144164706153733642697799175773715776665251753986186144379017761599780447999,
984738993698907,
26501035051456895736927778692805758656077383564538064828457587566921042042406474059991070019779327,
104896492776901789310305585568474695768264876931694481689498951929948951026301412469503,
25104984424311013282803421367733635790912455813734227505919,
135504348251,
282485562953709047669503,
11206105814462945030844404489379071,
846757149821459724025594083477824361563,
6451988100726381704839830216629616879824127,
17768630731387055140276844942591,
13308001126202844529251212846335,
47219910521452838942975,
334162390107,
478816861275,
105694398495476224742608337266524763,
282743571656696107418149372841913985397661212828314785928479139850841019909315316871257105579095705855,
760126239699547,
7663779866162521970955813824258551593318747505730912401744746631802187675328270591,
14136636669866468079885590327600214335300769956548847582905841179339007689332926781645834465394943,
17320695493214409022139453669247,
1605719869610339972176507144142981742096255,
18785779992975120254211520793527034310736367330379900699009176050897222181161397695375973970729445892951865215,
271398310426872504733914236892617031837338313647999,
2527480847302602621583282112595681792974444149747203742835318348671,
2328363234633123148186368590533584233549989222647152488243353447295,
132612783854751095042069141361199457304498434266339838142113605351980344381492479096833121002751693711990397991174115698561919,
11892952773743047727915542453793353178436988214157568001104205953493041218561729407,
60125571675,
3722526206287231,
479075859035,
718631985038939,
66437964363004608693849766851498944747237078780900955,
2197283921091097489344025068884721371943379338896960895,
31718172161511453589290145108555135,
1016381151211099,
246642277979,
427220615515,
4021663709538077532724779243540018517277035245371057826482002758269248394488553066201230446260308900758911,
15096841297235964251,
460863007067,
112804041103096296756605289897924635217657402510074849048706848918764039184468148700585488434020540355902231429520278517635455,
664219755751887500035370688728432370184223409890704626383500459953325359745407,
163417782619,
2675898050324634989630464550235,
10526490619994847120750969517403,
359843195925945358549735493722769375037513873255395711,
20175798256030794111,
11539269543991355518402942284094910902881844050485825982807720334355423390873754723624366105267727986113896063,
10626961605317274408294948285048086080736895,
3590532366807300439879169297755,
9042551216336979597616711933646711252809343,
24035292561621089627,
37735903095233225543879520483684517057885483231079801111387,
84548164378628055294700433407619119055781985573191918552251487692123221989633819483391795837264943538795500358227776623551070862389372543,
480131765083,
2129241455375313755,
25762084537280527195,
120849953169461629407629257768361802431103,
243459299352659603080611405272446162909175639636188547852348899579072783509631047173427090904783055197017487025027552380072489055932657207884217502100095,
1584583028595361503531200254232186858348258579818029107350546895487,
2649000802994011,
9536323136834847031809172666203,
1807181865730421249328639835,
420747578447690431110172291053046922910906665024071107803561248855474882121338387795765841481020956507,
1818757769873472013803495009107018373213242043405723987518138828415615,
1664657458595661513197216272829941360263263150412671667277033452650072608373887,
29305703128344322267,
145981626179591902560893746547367163729660386161778012151247067,
231907981249590169546254555,
89615302820198814626205704488093199872198285330938986004051808825281089680702442363099,
242836399323,
83448722651,
3714508397700607195,
2487497965923433034217871453179881242075742005055254044717369747522658829185572666104506337927099079919624259074620635,
190813805437515706516268729185107926951259546379882600020410307568046293723,
473124664027,
510115599706791196595326502307223602908287,
48553201124394205196849039045337773862808308443,
2590563035,
11066894188285635665438258685285914485838975,
191817860827,
593166549467866505157398149714485387919516294986066169305129756927491480704497302743059978822381135567381042480070589146349991712297040317763762685690658359287567295365284156797119032329294022065250148330705482206759847596944674807420908773261282531767599911983703971547]
def z11 : List ℕ := [9292750864290459,99280335994595848289024805531,99270360926677562779287894683,449226195277590386632551061202587,6059188980971531317450395,2416315703887673084172170007277211,4667808238210662043,659722142107,27647197335974045800255319119470137755,336021387681377051590747969299818907,3741775669852571,9292591891031451,1791580468635,3952306388911753251771829553725669096175070619,11014351706231632747691803841005399121307,9224663612412190058980251,25081974596055963,28637111530781803160112933787,49904763736323624362271873947,305902631732047413020571,18691075128639698843,69400376728343014674343686043,469048682159265558354844858630760947531675,4991301653266428510557315163,50499675,11634888838712641572292002227563882587,1414584640311520479218232254523604094603093381985122395,23971572057580635,452969670236512692592739032174505386587227,452029205573583121499,30475730894732379,27648111969682251795769423321234473563,383690752691619820123,14724445287604524356954886398952999515,1718175808091,6054457532185117749028443,7421395832065263830687549913026673301791979099,4416946138263638274033335222146346587,14707262746908687862138374465978187355,10146107254694235,771958392736215405425787632803839416327479840077131547479773531,34030233693388020741980902956943616347,1078431804875568574129306592262491,8332354571634847365735771,33815010966126493836743169662731573730476917323099,13713161557236438716904779099,102998991747656772178452626779,1253665921531887764256072539,15519199523042139,19429407899642408055130960379611931404229013613403,4128318228467525694672198529306289059143891803,499260333144127334235,353975459564694857146580009002133506832219,5799190856826239848786543398500388759787384667,10970494391067871970721678858431635291,4463564905790236786073819,452959707477046358977775096011031329304795,452990602124457911421640111251135714748635,27421160402672479258059765979,99192989674222226512106693851,99192989674222228456487433435,14707262659847005386804643330338942171,1629415493595817120170403857592986037091655196620111067,6492105000972746280781358195892539944016567927891451366777563,336710386372218870317140318978634459,18242097331806854609744257724952620830486037325314051533106525984318637482216155,10183473686985435,3186456173913819,3795735982198602204799795775096616173686015401508741130966175725275]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v11 : audit b11 s11 z11 = true := by decide +kernel
def b12 := advance b11 s11 z11 v11
def s12 : List ℕ := [55840513329605877974569340209855439608913882254959325904050349657532185227383113914218893447242226530851913661593352800218038730905394844279688403041004085831697929199939152331759338081973841326244829791491126158849959461617663,
60259601642483474100855761463463935,
11692494556327358838721241368397395352525182059273747552255,
376472978505809975582328365894145226828085191236149936417022467490499887030461168234485806725393775935810812962544017650185093350906550518310516918806527,
10469070646802904741796042994710663224056831,
363426538760300752159474366969401370842183690577160946716559072678727545531721591244934875,
10048284619445945495166261522809139802708834837690229805324939803186578724919578180789776120810912530198611114419186307917694253190143,
903910183474922087585338857868720942685066388505991252618710332674402434673072103737824767237420407366755220672697343,
751992892938667190326365759230884181662824725557130756101767468771661415921902383652972312333201331283846002196154977711220483071,
1500570645046137358675778882571565490835028364712881413089790446720060970204671,
13249508876045385085379743432635674071556342249127981152494997347495423,
177935824661244898836796846865820642494752374303772941815168529319644661071379502126765856071011090592154947508595052507219037717197239400915212173190264763093054975,
1081078069294274548098985153691179205503272447,
1087724820065938426257618860414597954047,
4143532857168811871409472939568767180298957839657252679320901007357746568275914915589009590783,
11527532731994993151,
113811540133175071434425095812112895,
2048400388808447,
344731454275291,
525497762431248978208976871100548548213013558385423423011559064561911608735188826097318817356075495167,
23654224840956897838356149614062176146197982306197582903740840054716159,
617432465447842189046629937351284588443576868195054819118770128105826344532103644351417536556148321360590842112407445866784220927,
587145205625534316335101022969496953046623954197247,
26512841285378910626744435367469531,
741155266382591,
291679597019,
3098180773571035,
165252761960513246866880434771579647,
6096750841398044546456548255379724814256563721303480795,
444208956891,
41601103323,
3417889439267696792521489139324675687631243643314289993546214533956206372695937353062965404461598425137919,
232298747418478534446555,
43889887751117375587780581105958363,
2573095016211506433209267825422182252238967385158294840110047724957222154971113968413180169755404600868095,
234838582235,
169860625371,
283661659099,
1516782445352568699453525247,
2855301310408074175569194455573623536262338321631720693916170920683932316955879632950576703057114085186523,
110893428219533705648842366527829247,
2834114972608322547865532851455,
509930340204167036929836042600531625762924552781007198092272174982941910071551,
321365020252262996729308473011792342714603769988770396529084671,
190728464347,
216585172955,
8110106772511032975964443405059553037055851450623,
584557830449733464410063959956759033530344411087103,
28143479232841613218592293812289278271383134079,
97961712571032818532497148311565488346274701511886019104698239,
202057281499,
974167787185746654424272466153657063012334968300549300830563810308070283507583,
496258473947,
19581207209194654886896644874299,
4018262075,
939895150718376859133397788572950027702631905621099902399920381817190672263039,
183318439995,
6805393196831928540588223097142337489410112648552349392167709905338499237800462089087,
57970659756882101128624949044099201198002519925119801262733828470600767708482508254079,
153216473147,
29106398529674323373090595094212618241643843382886293345209337383420579483131080878118801797895039,
451393143867,
458662138939,
252491689019,
214026401323540508390757160388605159751834702799586458271673199368432746518804660176129615089085342591,
2013183562145361525863641166996567991961006449790622942689858062628184313664978903011885873282963726228863,
196220910651,
140992291098164310142701239330022405578039894307002089793514087136758644705732443566639760317393143966592609573574657983055319884987221757311,
738103084755352584844604048912783576487430593598847,
13627205048852059065930318366079,
92043698747,
154299065090574040068667,
3377108668294201872189367423404920658645315707375311640720415145587595494942186649756854704511,
1307754886954719887130334476772698088131131,
2254596108667933257882043402555358794087219911420645570985518947291937650255971494705608339759129593131002239,
1525416415255099,
165283857274745304488769855853344380124242018040530390961508735,
153198317692122876756351,
455805001333343247251196126225550836079578126265221704230562402061821481493437808095157371064939807527291058526990421143622394419953558732311898541445724365250926367920027137836026473941073535,
29107796074394073023539492327093336972508036810031199731087078223444760824593724212025681684164223,
294105957947,
494645114427,
394618523195,
3711336089444792749836629203880726559846768803781512296911645901008327678952431824231183316607,
1220553255224005784489479026781474942572437675724841769772465468773127423582666604613053247923933932236287544638002107315533053257343,
6097898169114518494550887819747377316457473651612448966490517794978163582988049023,
433739961302192107193760459528764143176330441618389379328242797804491598270449530400926335,
8558160862715694678463863157375,
1170562725837084506593886626431,
13609622629441829476672756726925566992925721414619864794188954655815713141391459689174001611885424118864467585752197309046517441592033619717236692414392781290914341721186598015,
27861134316303212091,
5791747855989346486280058549535669194605470762315664511,
120226753617409271327822405240709366937866041312113380228125453413337006594224516290311414556685243372509546443903,
69382437116607732212027,
427487390659753325160167856605411989175474935625106559,
862030329114939,
429747808191469148791460269398328268150911,
934178389598238200390765652747542036443684912388210660115204283503791402207176122466545945997627720811963628511545471,
5726136913121701763886693055194868980506242069083222209556000629158015,
962319174338537824417621019734659209152611499701703926470223527414067600121633279246712959,
51192691335112018251615318681045307,
1038311152510818167378415755888723350252493577552392860912618559803,
2106635807536113714509435621578820853404543538879225791,
41564529979,
10234665047856697279,
346584357119786059959763451214238936820555437788374730247070966896381387545990773019645747694027611848603583,
10061801420270794618482976037304985813870527,
44861639133003638988788243784449785394756176122368520062851427070163188723904710015935,
120981998527,
54694383370809190615291562856386250198455571814075894229544666677519601894443063932267335215215551,
61180384295375462151062658485150655,
677045571129341026302493813442279595455,
26627125694558914762494909793160639,
22539424444649842840863673509387890191660042971059076317713186078695422849084212737230439126932209726943704865027370147316436925162747327,
216526649438122358715385614061452845092732804150454956738787735826015433583277035290472152967582969096522497222079,
3262388434053534700197114115730332866162786082279069748877362610593441029696805166023740114533115772828787554982417877168721162018634785770666431,
35577159072291514815,
216609086809157691087917105898405980214561247758047879487228150856503444686355997559266550807783503434714023948735,
2613261266618898709669001309868980597219063467351114086290478233511917305551406991156826202152760306287039,
10019848099358656193017849252547110925610211567761853354610195488294124439483838117486488192340049655208819364050808008351497233200443,
807902291453807244525947544215682383551,
25976088307075375799415401744264507,
314260627041354407000438012361782557250153600212283,
188210147666535364195867220990059361258265155970306616637605342271389501440827,
27289071165489107771,
17670327988159138619,
259350944571,
631428785014662926378266948023549052731]
def z12 : List ℕ := [3950455762930983213584039047193760024952647387,7421679972512113953691687296773611206630063835,102991113548511401276900254171,879645438427,93245898857754692679813589467,40865561331424062431704422875,40865561331424060437489051099,102836370748461825485211514331,5691577716435403762839003,30264500431243370585297738658259090907,14966019889243099,14410818507518939,618982837211,401830308728155601883,36136923,1687468439495852023719935189489627,760725409755,27323574418358235,190722975907420774459,190722976683437223995,31040211270043707,305072548484125543446587,11339111194731579,22032048578573371,269536711759510207609808961498171,73128927337119688615763418171,8332354582303663719653947,463700654568408167289476469641711091741243,2062908568447773776909750806358799790036324638384073275,29292708346567227,15777924119930427,568790988347,19431384804094899145143610965727062602088109321787,81720000222967333647272721979,25684589052514525191867518608779256123,5393709919928650200846651,410099800146114279032579102076111635384635,63384985235557251465586342203,1856025716027,304976341507598505268539,1687421368387785920440318405315899,19962087962233085980648455483,19968069212166537561296372539,63379221241641793373002175291,898186520948213804929809872227131,152482444521695071679804890578963758711251891460923,452997624056437575746618735011774963164987]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v12 : audit b12 s12 z12 = true := by decide +kernel
def b13 := advance b12 s12 z12 v12
def s13 : List ℕ := [165367834162785629529877440181531554852298266948980389896695785379161041632739281413754665557528248319,
11528212286726047032987783817426470430709095494648449193560726036933059040313005426319040785903433435184110664375506109281880955908222727681133070803059522368376104202952402521629842127803998126436351,
3052745091897343,
1523473183780071633554294783,
12899434852211645439,
723016581847873711508475694238281639730665769438135444556904540484601678613373804580187720162358975611120199366380307057469589507176791895039,
3076336521237503,
422241616410714933743025440727195772665880421876617527882469977265224555457009167692743679,
116921816891,
6072475239069289129370058819397491002292766554686643711,
476207055635420479360512591374586719790294474506546282550763915319319802610778815802227001258907195624959,
788223141637392141630071789592209677617084884616348173906374553718013491879926589579228671,
768090785629989609323815210189668098530319377729095685441913350010671996618239,
28702046719,
221656369663,
62319788507968640538645493870088703,
4435377383376939749159344083317119811564710913367837824416557605043134975,
556920203386586049754238485846227682242752539025160532666967162329178721148375476764239566059539005183,
314145266788056717320099492375976225538488126488123628955346583460846686843271586589339391,
147208411434541973099373634306186874462096216026399619376423891037313088571255823340500735,
14576252675910220703142798124799,
460018169337959765533667632364412558079,
39085117705175888848727055519574985215119177304831,
6971691208531320943688099681023,
2047989206239163712957276927,
24184674248403758017630011,
970234483304194313974276225568394037259720197158148192669509010983340833406207,
1442040863305308865589252104552104900972892911319741038671105731316991,
552953635763948879553211001608263955711,
1265948298172567026540776252671,
500809064251,
40152224376047963562280448547767166151381186815,
28821086337097779455,
6047433372689070248160709767624694508466273557815126288998550575755943738965021481947542535302488517790740954718458082771454032058542682313545969919,
11857474727514807807140778351320498160985856515510726892693765487157786467553475877882143776098020784679679290456880918205241199473643732661243759454167123714303,
347827505373623572419660386536864920633215,
546454061243,
31604105299897694716385391297907361437471499879727276555609904637462925183,
9822622539577037569271260804991,
122006388762308325024679233656448895,
665193280279434335045310215393494030531733727321643896716477832925589895422186680790745901797311501638844856111001933341790305151,
45404432192947402434545293564058375859602554340365662907263,
108614385778496540341119,
55659500153471724958270114878531374907611145087,
57753910682254485350907267877292977771901427961300287734676647576076156110125943685017546506635854884238649696960739507436927,
7418127189571764774444391151180023593243060952313940918714370422206883076567879039,
6709555054140319419845374834946918560722397926856473837151909622054117399572156379641412550011679665681915952839937819400572006236659973548018440964551965353366398020089215,
101244040985803100021604903436674431,
94454176127,
3375753133683070986623,
99874599295,
105922610119117018179799081006084232776007649338802703608074393565468833228197342566433151,
27920535382127402742825865134464639,
419221565627,
203586550946575467624622587147405995015631659685579410474345947850500605324656663575169797759508782116219691845669268454027577202042534544752056084307917418584076348752422839821325515074548247462539322834861320649482273550347881664693421305471,
2765545673995192307086717845266057966848170531482072205499,
8462284457289276534257631098602739259975519552508056489027993087062625723948373767491787110763200649300204402079470582691758842541695,
14072786257713557257146932553343,
2071737656014092584091507528955997688647912894960335487,
1211535544263113843393590817051852976143639679310635361477721429620893204981472673715862553393815759088255,
510450118521471,
6194649168121257812341133024163400039117876026186319625129204874573536254705541309055,
3589106550275199,
6198004359698998286419726417024799219548172611911023225684302603274125000294132141183,
207557296827978517010574428521136557416889345635455,
198640614036662840542335,
97692156168157488076107423200934075,
94839926301608502343547443964632144583860114126975,
11618473947681038903019447461398791460409181290769538411650408294410784979723733119,
28143479690153233351929429582093270809388773503,
867718113902335276881023189838430446658412950398387687102308947518010964114206104101686165631,
1426010891722115455361031072693064769216708543,
262185872837091154055103,
494637139131,
269412315963946171,
239012944674185670832778427,
48513432374444412909949572566827148020329633381563,
684312067772051325984731531828565064145453405945212047276950476842091886821899100205400394182454542091446630264905248023018016058396477061055,
1837533709647845618646140863,
48423981708494008098793689193842553476857807937954680593343,
20427320336543794143188954292041522817596948082528098012939117519552113599,
4405325403426115099469446378431,
13279673567374169020819019416707915263286556755799063388135844557996599607073694655,
384463595188449607770430761615630866289600205496495145594158820893544474836415,
390224019192173814895615581641008586302273568351526054408037444447679,
35286112721896404361382882686621119,
426998107381950714276094725668499494959138117904972248540923305467054319728654322115721767580744647682315120927630677500044338623,
2948404883524258218129491316018805090345097862889533789702126041535,
55438807383869253140621572879326566327014501981583253414848385317152675208396239096255,
11860738136811522632500899957452509612053362558266559559533091559633134757581249413575733246691831127284428110061585648354422139170668432347655139775,
17332859775221152305803689694098506052016474151830800032191,
263986843404293677514431,
11381576119917557593998260955503819891499935417365569004210075273570670278703017663,
280337169205126577465812518311426450615323606959205483727110919511943172527656372132599487,
3608776242549818386839574109589746899691513703209604522515044803117399910480078527,
34246240440744111125480332958042662996614838975,
459507851963,
321314910907,
63854993363639148636863,
631742954717654868833644991449077356502907761357503,
97343827651746334225962250470253247,
464368362475230217229352249043530691725881660308671,
67526609595,
2676555110406843,
4317812551542459,
74250652863,
63058245307,
35758073749818919857071751474933346386682961814519978478149418634819659063550712338652909536112944688608347532432762202626946239,
134205704931458125695950073129904605708449256959389783671742903871351651655865144463490518479410537024255823403560379497211071,
157467058331902750044968362528761775317769262627007,
21503179959975874235,
724734273849535,
150290333371,
266351019324235678835131,
44284342715,
20443757943448914363,
1793816821875126262831843099278699369818644580819340654527161439718592466301529591609130916942708534929029571107069880105580000240333378183786899267583096850225386016959,
9350096783281608211100273047995,
268558049623221400547193766441855877311,
1200809777431020932387225727767961749162773819093802815,
3413427361192987567169251158317677578388326350880696116354033462351333795437740487259495990131292489604586817281811853916160583074209172791545996204004059214951062456768941969001456111031384336563985944584717347356753134269879219050614899230269861695,
835848111243942394300249295467603574225918087169266408054381616837056005304003509649895379750443350548890906190921677939360120939932031751477055,
54205252652542150712700914440971363219158956352997725054141605767297788311354048072843910659860287,
220952288074909075531204625753337242391834985896841518339636195770782987997947058795310458635541486410204151173304652281857019050045176158628490190315864973326817203357164127020475,
5030957029242411472007337057998497424694732264702230940053377705021040222298882201412635108924231306934908347,
321255861691,
18666681386325727456781757177275,
1816446931751442733587393956816457346374213915506696645329098806696751755713463521366084110525875406315078312012144034747]
def z13 : List ℕ := [11334713149257531,1976236193464194286819323747737530213010124603,23694753092828987,293730352537787,35942587,99196529498435840567802915003,120095546263814281058558752955,29655754945569979,22553286042432699,2136846925056184435045155926461627,5504066805692581753016666350384725523643,1136125406274235,313762182115209130683,21200920876477115,2115570362930431688834648958606011,392073834424765062044580833766600572438203,360981809052010165947,383703916281629806267,25031134466239211057202806565468511931,1116829327803,7030391321748231753339323,1889850655028606381648315,131032433734419171917346127386851591469499,5140679591802466781373883,4540213347022267,5958583405702587,27647972216085266659257269554263604667,74386856232632796091]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v13 : audit b13 s13 z13 = true := by decide +kernel
def b14 := advance b13 s13 z13 v13
def s14 : List ℕ := [4436612360221156676130140911189809166806536150641716142884684113517758218921201043189909048503811608950434333499929526871129863979007,
38405758328689653390620162885972551301510345624315459105019257241324597080767802215815447670804023447018610370182003701190424286828500672244646124508297530927319912174126442429472809524491024169277657689092390382041557721923695279113375311524632675767602388246921140545396057213766738455655421721823629311,
7765623997870109254238047842066357303594615328432566503729601683748863,
541578657253559164566666064852958606233918707059669759750150892520292033178329640598784639411882542316709152758760748136718103483,
960056931084287,
70567230463,
891169279199790312427029068190475383000578457534342071881752166800719265646001824414256127,
1830074984289279,
93233790401489349191359083581061141607726777995313126220063743,
40874472980571412382713711572018236249121583623879239948053827398045490687,
310214144265429510519698958232096530691486168600063,
16437557519830736413773635143832762941079757100993233381980353766621826787085818210843766190428422319178741247,
79453047450495364209036264542516610518446631740990831957339526833506354868327658669567,
29639202638078197410176506589207227317571919430645712714239,
8361495198530652671,
8629391274610617458021742031145469026914815,
712089320296736946156320607544036564655078430071164544644942070610795021659982986115782840030392586742914618988046633752824305046047518140064024862785807602797886356228098970059832389357050000019275457656420736438854143,
219438602964399594667217848484075079547334116540159,
98942570171054375080788124074879355632841674959290129591711823072276737791,
1264711966831887068998047333979275654911,
2233045632496289753379800073627842010306958569334588014378492701228115764273105836835170140186004541879788780526492875156198241764297580525266132364479546738409830141684450238817887999,
73512621571575212354816662820311895746020667238640097543880964686217045903876106255103,
8878233459610437059993076008364261864490565146264358821514882693205904100761891918888474576448027176835265377516477573887,
17527351460244960583217639355252689164478566471470953769645702869281418241807040931250070540315602855913776359912332817151,
2435560478896604608337306367,
24027767251621333605395732205712074436543511979814371042079619006231841480877176232410412873823911252673113204526406332958303954258978380384820458138105285176235408002468027559540606880382369438210065466452403605307173824875561822808177919,
146163715003,
25237694932854471611,
5175238285047028948169497706970718546763758553211038975,
4001995932760402540488852877298199978833388107240702353108738455658360547540255938962396380627620014945535,
1620247321195796569746071063767572556570515403831209713267158873531647,
61900011286120116195078272005961983,
142870984773450170684106787437504767,
4004337302335743,
205530354220856222898704209410850057144182256908005529200791863551,
955859076213411243889585816613575329239139030818781899400623783807,
4358742172549584370077633244450371439137894596514495663599119005725779082733780007714792367833889125575419874264483884927,
1277279842039679,
2703576048781392723413408049714211800504894901257368124814000984368769106312185727,
38940323005583554502949887364037503,
314664930894643039436112711297158306361332197576277035121389739681170664239994551404574894368550605319605158907941295966895249368018019747505435857382271,
2314970591611444448644294587,
921376382425335104182900667,
393258913723,
84940881888983109697274576980519853280255022567957218644054911,
39743196498685757011509086572686199216537793078545089323903,
18075229056107566963484888446219004554497884348547364521977031488031507614645540432247586936848113620246360461258467728767,
37173441603276982678026062959618295533591309285219629886847,
127480972342025415196603,
101544192891770169004979346054775288528258928882001511806383490757347389774810762783325338377371720596507575654812547036000970751910010347509475242139304861929240076790149903743,
506816782459,
310987108065687489662432426103988446599302516904186873754642801571513635162654262640800192048362113831794956802113147358060447834433695682300161182811519,
18073088700771637464711843333555134614865768210185568614557333910223125905150988895130828283856426696493660543,
507507992959,
7804536676393877345345559512830039905167921275,
6176497397755610585133203012598951570133977712989272217170498036367972409790902895904822227327,
2040013693252590649122895524999991389069110445182086135744011893979560432281245768521655067795071650128255,
63717019080993100159556688970452991615,
279929427240805250442116916262404563541131284303487,
3362155932641403,
109063823054397100862497520227022826774333519304312980593727103,
25724437223215474279933431759125508967890034755422107558923356985835227575963693002732261322209042221551666815,
7491526457014876799,
156004518666759550606920067805342335,
1055500395716820641198622998702365208106045085193848828571949154107606072521343,
227872533536372844559901127974668734234345281394102662090188471188329652503611198398229238329983445839480561164927,
31208675381556215202832393291239169566312059115329242505009329592256186362188369230975,
3564079711803515,
246454314107,
7131151443838727598107382799026925420207448367531363451479796341548278813589683021624150881919978623,
2438588626979178666223020127244323605979831190989357654829677463790871143656895332489247728505758599674989307439272562022923344833968613963035775,
62458025083,
36501276878451860607,
18401269130908405741765120290595064476273812398332962823846937065126015,
91814250623,
145987685499,
5256420899782782653745092568802512850204829484248771275295653618879332843967704846461278565792696680907619339598935378132342717063851345588593343893045620936172061158618239832562299007,
16361281126506605205758255332475,
436820913547500709088697177159338107259397990563967,
208705795606692563346043,
746591557434749334398353429001023090001961118415986154349011052742890089511266807924736309429135850223416121272367002295278731199,
2519693358116961093742752161698994936852366198898979798545590725723465121318694574748699112239061632282559,
2603586298369983,
7980192546732752054083105951162022838218219617830130664759731446115151967857217913791131774075591079926613951,
640258343190732488820244154380332872780367759224575245842295649447577763989646906190379323692222615621327807,
472599132072895,
346669364947304593196937851,
5817935255916354667048198009325914791767108634547636929694831770099045795646110590502388705794013015492788298137071493250732582295855293392772566748002740011855671574072389310502032319,
984135180580575470227053289809443275711,
2335646959993922242774330556870596614593021842387635285183468795795227948075368332635398464248564906098176916787292750943051640589245333021654463,
4170989443943871,
795983006957006889324560980208618227396327785352523032495215698233208774063551,
18408766514760853681327190828479,
127086941742232873190521279,
4467763799443903,
9257444482372422251891004633535,
37958252007916695849162972045291568835640506468749103849948975510980173753611524324679177419681657898104423841458016583201946901024134774705388437951,
113958537851,
366473992827,
4011090885719741748213816601280459632471372246391007047388357081480742691136998763850106425742017898066460387182857349052459825164375260047456872832203369373720711180755053830821824325690781551689452555459618587015536429172303725231255809168739478234556123921854596076249411282002773512019154126674682646112036611976003429885374351929966282645176934166819508316072642401722047,
6293709557123849708092802320048203065827583474579472619131535321137591592611674839160757109910382982814297000486476097055047937992080693396938811731647,
9348559271550599493268247312063,
47369323268757905458657670677259426007568148740333291812597703987688092591182829704735123254519781244433547112047068765063638100372439022244533266111,
78965167749536432154336673065567106986589164700433828097308650927246160189000428364921535,
18799943676082087547,
1535103915945456071021603362153656871613512982017567755511693855423,
2634430673290925767278250781793027402387573278301642468772591105337122129425112807423011968684961217538327739746505053454147695010830179889326527975412087065892632373643969751312783923059454997183,
279881518590363765737814594670961801615925673803292076189991274494892562318251952883967647244390222093066433946303,
1288925590961483353253502143,
82055998841857633419371283030446106298884517055,
71548237045680235022321601060914199362068403835,
444848885371,
1848685316453665973397640383,
13149710420902810837708765488319,
160411453859168694552146403859463803,
281881362811,
27613385417573272319003022374425499745033847022005687342290606270738115097292512966408413104063142385738142312356918178530559084200505620256469205054269419643107519,
2877467684811930853531429398178374016591602188804539583724184312238012309930651452446172968526863310248130741057128554104646503603005611016612031,
1768396615471483,
16241659589606861179,
80886919975315899239090462815206076700271051212495944480369303850273634230981611606064834073195893076439783983346156426831769519282114278470256389453768153495779183412360401087,
67187109254294985391582938193670047723255417608436571615759927109953691656935238426815,
249748752247133153939730335542448745053279902759291,
62060853576303410423131449840723323,
364976659983844177873420983245926037638307129558499649433115983192845799612979139369473544502006740347,
27022963306568510843,
379539272896188251465458449810431447274399177760575,
30487340287878524393854633460488371592328574236760282883371175930028787830076867832132629015331622240000073083]
def z14 : List ℕ := [277112632251,13026670366731195,106704687089984797627,21202212507363259,19629498824864150916879367190764533691,1673641154842794097061819,146203433000481467328330263500837883123563379179451,671963056593785542557342422765265019,99191619622221089155238137979,367210972750100646463667587844885064001659,111526129455968122222045935739,177000844952172514687419968956387314598236449612923,29293002687100027,335981541745518776422422595774729339,176990851475516153367664565049020206215199090351227,153977497473669207216685544112512713312281032942203,95191802302082498033048395650691877648214965629563,2269502001998459,35009549775112935746860442805940157051,229633079749045018203098915817083,2347074137952264182206136603043530460515979272225052283,22552976189012922708340641403,5127300924341883,40571269491503483669115549210650886523,143259394478169112437997498552460777742874711568763,310911088749867377212250071088747021363579,383670943391196313979,249735686043225826683,7811768149228944571430267,1687531829058544405966032547966331,1318533974213107229029817689062779]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v14 : audit b14 s14 z14 = true := by decide +kernel
def b15 := advance b14 s14 z14 v14
def s15 : List ℕ := [7758827244979276345013521671790727830953502843298885758317877531045259256190422592463660681058662636911034367,
22376721661641485781699271845462560153521770495,
418493178626006850444029692852743164125297773353347480833993760975795791147251678634674093115286870531825440297479917276211477071103518748455721101849703266174158367061301590111426074255664607761819835202838489849559039,
100833461844682397225205446380865535,
82877499410585350708995963528087015407919303418780624763393519507281426410826118454271,
46318050508303364523957589895357709184672363734189097574391072289169834369310286514784923119724722540252086056061537326211676527176986432457765055487,
274276020665012870194984745103312006762723073437593844773748613697750322239406844794846483905710169349103793494266325814984495946995109532331244148388863,
1866731798385802990250491810052995797163253964178933092517371789738099138451169261785526207670584141479982029636264959,
10478565808514495958322986221318039217191230916599309965510324495918688444761859350843847041785414351785036889095093149183,
278698252543871920989051,
10321052365376993718979894579201568985474016162155564061952648430842813318839221350906888391323257064945298303425909853926228219710975,
451538998139,
828739812377520801355612744332892141055,
2792819705891241989509400247981929776615506006560065829248812965759553229674105450962836574406014366344703,
282586855317355983010303,
446637108091,
443614354299,
163903924091,
437282111715195,
128553676667,
83641728891,
136385605256810454893685702767709256208034084343926009259974907,
9293026021955998077179,
48472372201241967540501982614400273505323501819,
240398385597969857865480443,
89345975547,
2109888702744203224082916920318454708027374488274077595670529141247,
499515356411,
206383836411,
223046761723,
345651368447,
309194613499,
421870400251,
395445232127,
34298882811,
12987353237869699819609933981649304255385795585864152170015168271109096234223463781724694409530842151657562368357291839055090634857013259453272798055925014321480967385826435015122074999753059568128031626228629247,
9822762359020153978569947341614847,
80468074656988069492962076483606509311,
395115644671,
120234760955,
281511159547,
507031549691,
1420438556287995404275858090234535078424385949019094672326422591263132063585456576178906921186030310415103,
224637447931,
17271624683173609211,
268318463676487096650495,
1080884250375547223359209979,
2253675329188347,
85802838523,
1453720235171485274168561274152468709122693941841346486974650654300876132817135883035357712031714643091359377074607094230510966755701502303892223,
288681654450397050141179,
64013207991173639067129668250147660398781956425762046363706409416558864964008168754638964187478963288320502806851212686508799,
1900188166628291546400515783935,
2767635207906811,
1425361365388543,
11676872640116552959,
14999877943472704688596326549185791,
212514780982000468146791589867641362687,
97119739168350799769776801691350700591438233816652397004383806419556702051367995402495,
696199741416632251855106303,
22857265225724712443,
6619895632873615501583699294307573786566911,
1025401671582999841784781409851938269198387941731601220905591093214810721715085909378907983257970485247906245427212993642136338303,
289048426966996319445267383532192748952799259780702256074121182752731910962381245177608344209299099131,
16388542257603756638965274241171136859418865435275379192998570379530111,
296459596363049838470243245856686243323,
71394718710130700654408606012235378868798161239109557979210953797835699604632301363920267670747340663623844451050535291713407,
17272279992074920955,
166618534907,
106024475723687973833805317995000619452870062161119360413032372808240734788668959031127035,
315722941493103675597576669511604835632999608876371708873879283583,
175319389771576746600077475258002555213952172653439,
142779676253832038135104785346456447,
9663664065468676954915340150884390313381392971150620357320381495540578247587179830379740322262825800762017758614169482111,
7099464102295622982593149927267369396101256453919506434338024783931595934567129983,
688739234839547,
849673652147940317984972159,
67555422688919526173543818878427524718584229686655,
7316251440116076395831840338720429947843967,
38776687562979027629227885349752926650620561144699260277606894168946331700134454113439985069719678923410490983483721475789650760100898175,
1052869771585686833963423592715936214528540338333677951,
773463519463587950278371711,
28491038389154821210068096085758282164069681877272566554138845440313094527,
1741995828639720879145607551,
6336213151466521009254493579259,
2302009531430759574276452485587752955410427,
13311148653589524475,
380608280839494967703653668847949546342495722346720233858760319,
503810326523,
423481008135,
2337552851300359,
185789978427061584219775,
887580118348480613789820935,
9258843812283873287,
27701911546992157703,
324679783431,
2014649416174599,
2863081321656439579554219459718394801639433812742736270481533099185038541645509538933655107199,
8336300177135257601368379134392454831869489985218596246525317515571903714791545863,
4467637719803156147177881978447244678054407,
48324640453311873170370098116385363890436958115929673243773269284937653893275340906973684215771722780249552853046528682209980086180261774975,
49839330685735297601865050189144332888529558666184593898867264435770480336619470045371007,
111215103375878068570674236244259335,
249095211527,
270034787834491366906618830195364974083128242153646087648718993758407694001292095580830215,
8550247564192981477700590560687855445869773538468625963649703536894655075342117503,
860680571199581070462029765419361014875661107566026016484085530064830762913882832317149823,
148920105620363219155093329508557439,
90911753735,
281869874695,
3205843948584067944262225118918549292406057602426304295815401167999,
233601290522119,
411208450932231,
42679320895098648924978927628761995388331800908582376586987410596987352366631030868411037035490431,
456599227670466197732952123722334722275066199058544973923571571493000749170599334377680187299432723583,
352139043967,
77250650375,
376514244871,
15013864440180303013906433800319,
2320394553547942432982723954401677428479647816087703387599055841543,
34167239207447834619248864882885460335112795913098867050376524538291859118346481099183752574252974257536465159,
420883621127,
2052852776623280240037164295,
457687452935,
2023864864080165861349017727,
145971572863,
283434605831,
23151626226605449991]
def z15 : List ℕ := [94129865832494577868624421755,32238791450868636628453612504984073083,87239547,21756314696006523,12904315,42334075,74373579974142881659,91373435,32302051055485123028032266491,1971560748040544214610171,312945543419,4850222875392251,1463111681275,1152271070459,1376616000763,1376607354107,73624101627,12899067,615980612696351726153251792962012700486395,9150346171530570623892219,2494165997664603067254523,228372526843,2570527105683949517909755,22554992479403771,406376144683278639611,70267387,74459643,42109536625473433208828148219,142347707899,3346050917624875788219899,56071202758901874113658727931,278484101450568055707260948148069159350799903361926304465255931,16351114569032699,2347171813427132334802970313586767657942243812120237051,289474648312916747732152773926233888214011,4682911024629726203,22553749648066555,102164193298385057787,8034774647439037414010875,1391734079483,95494151,57289134583320623801829437447,572119567450125920263,1318572373528291825629200377731079,4912064870923864074462215,9592037942178823,10890485784103747255782138814114357715872525319,83495746857903330256472013831,7152982820402966354715510961730574368716694023,1084605819672379594794815973321717673284388406348050951,3496894204320812464499207,80583843661924865594193031870558599672590738078215,2910443061683719,19943492358980135340643122886581990919,95679485392711334432837078535,208879030689012399623,6054226058942601846006023,4389015544761110056956167,246577781561638277879302620583190063048967,27424491893415642161759664391,179941810836494925161459835594065045530764551,38455824177592673215108776380575184283080678776764762273031,4652282017297214727,549407974605823687943,549431839183886066439]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v15 : audit b15 s15 z15 = true := by decide +kernel
def b16 := advance b15 s15 z15 v15
def s16 : List ℕ := [379332645639,
1472191925357860043627653895,
1178247401027291481121883602777504152247887473343923658286739521391660015583034518697743866624618913604999966543985138792010689829390747057630089333013446029706646618111,
2530807226882804437187562279374814486187115397220196910512161648639,
481036842597127,
19528738567,
53433964000941763090183,
596605539782236739867956729855,
169610022291368047234277755198784659430318267547317319978561326504447272959,
4427251443850020640875752786459271145495567635734097490903201014660645406524233332572359933848837472647800158971036571964084079623745118553335265816976617567154043903,
266655800932678023987031369169429024519,
29786811254965763847,
35774509737382669311,
47927497682080413372774871924587969061395695386807391363000808299871990958192515838687597626389192145467799192920542686342983798299074660226416486740229734716531441693724044205196323025919,
27936536805639415283600806164774319170070186491844285828095285522443497192383995019608944239666175,
37706630420304359550889231890275175759020345495179812142591,
2435351860602416953223132848602984969224001372746979234843140002074190128206886540656274832011042546780225023945093713020198360748965798749400575,
67795912946783083401001036143859448408218498559,
4069349076535346091123830285487009863714903398223560485438868043631095798035211775,
56656377832114000722431,
222454420734205826301143906278044806948038188775644343888211245653735763859899123325057325659405770618118151166342137375170476199156033029886846653511839341695441651817759048465652925933251071,
171750420991,
710550687454642216381513229388712854771700620375355536890663595031920935626354698912358911,
7874606806819701694846516665792831119056656551705162507071823643836650358189545241281437945448553695239148002851364104543141433237505632960109166506053611215284783306556715583877906175,
561872577969841359290150802502307332111320750223103,
9152750369608369025824588259045359517755653892196101715289877276140199556606747495388892012027375223945787135,
20903572445921927242925035422964787711362439176155766146475646067141865155678708514363924224830306989047711278153737433274481929777538872161516807935,
4532839150205389006392136578687048074881118210966209657599,
1518058221724505944623115007,
3781723779300215061073072298762525856905605032182302534533606902255363961399652830697264607999,
134274053652245967028284051134451408520445362511400357837366784481980015359,
4665605370293832267852237642925856287640586597621698516678407169904216317013560943709889224662961159757201892051736153570485410235748519604018792973623685658060408862377827214612999018569652091298893200661707512769027491490676267164323007836138915073875225050367,
916399629680890827760044769353938690103804312003043626243270649896546385249177276479437877820838645130833463361038781513501204444732389255134236431708157782526605204810355483569407,
160311506175,
1237625872998698406272565958473206121727,
1030940354984786680167272735455805961721691015292121989371391951109691567129343843958085467528389196655748123286468181051251553666442816252302020738817272296175185131775,
141214028784846385009529561717256392867204122910375112065742792695440468223,
435326636287,
10369663161713350435607437990084291507089610188932835596524901864269240320398966444960000305504631859482362146651260313855,
140574533312647,
4379208748278603536230865821567,
66699867226327574321988507651148133516765197610443390173934340268076405474628839062392703,
18093718704438843783883064929071276351050935213251370961038562101534136161936436425892010537249865620015798270399966410623,
999455880337979919326396859000278738815,
1436758684381085300687670504968950429630832271707839970321860675104864545597371870895489189316259920066337614209964927,
1622700815003959279180751799295606408037790204188708612519981382234547404524415,
1260535641894109039791147475884074634614411365781735254731751383753254266826128688743110991103439559680881905890205046982441923455,
16203163075254717759771974609817854250511024857970161090736316988324059205354119324543,
353271729659254573045243476403229425970345401346571072679510736174867857384173296270320992343333879319563869734632831,
559439645578726536335476039221845202424228169792687088055372188115566212737095941082598783,
18783444790454343554245642958344141164636781301822293620284827463298547366006292585492812656696121509658084456289267578239,
111628667740156554043031256574190975,
4547553138680513385229177877912462964763558720250611590053656036814668542094642476141121737935348262867984298164909189872142091157567871,
1520299132734838284889999743,
1298398690654175175119974210680013899559578955470410293064170796155088308608047184816483114837466068539053424021048990865156010367,
890740665180543,
4332238396497175392212527323587649894702499438062146632961787488574799308471498725156677322878046938727467985081115014886570462263582899601847025214094472553823495190387126984975023743,
619091650241131037452537532161622265216670629446716181674834051840463803846804090050697123786203855976055479139158955801980620928697608791642450073073883959483601141601434973995294887461806636915357146563772047474814591,
25567152343599110158830932455200534529856320942676880704275313004904944972005842478855663107128738261617124290060440729248772143940325141252828838107780422719103,
74159682751033935412719852456516860853491689087,
4188882946866331802694154761726815146457961404024496725462593757431736196146887009180853551363338523983420338487658190459190039256563357949516415,
115282500728978509961198276665203463967171023055865309451632835452739619236412259484684765520370150271863948987007,
1063975446286666163421008740456319616209056219833651459071448975791914570614458448742964136116744876377194798681989398599444645850256592551095342871457053978118641701503,
194270534361376515964930681519647922198662046661046664394706085207018300754562531993838606273673304647333477874929053274368631423,
9766275298072080778658935566847617126166663,
194548656263,
5820620713547298477128483973401547099121671559097536464911109966493774758012537300520010810716642776601384692567820434559,
327394749567,
332023231615,
9864868288241133300829611633895237592032049110139304129920614376814764918733434526749041400638580858207608345115281856101229379889491381707108157029759922527671957463295103,
2831628293736056458153196330249020516566605743029475455,
19125793334995931162751,
2247251232119926279864940679,
1241013238423630190878387106329213628079274236278983865395914346290617066535478723819599852857107056612220420516387049762585612762914764171466667183157801334877278492580233150649296278443465339007,
8821517327456566575917857005656048895986763888369330231339394672552959849657399167257311957147601943536601571635964038080561677394047,
512538104004543,
1624571092896551083963012603029754654545439544727007167,
35772819238279477183,
63568695023896248648120321484137590654332370755934120094007799684803133561778474341972906178834489837715756097533769350180143279714486851890567551003363650032306246760511006655,
73177941076635155397567,
42230643043527760221691490460326612071143312641585575302365403220662499421838461701553029620956713435553871107130679231532513895916341376766971910490270898962684962472699470409016586700057535,
283425371071,
226646742263458049369918985231483654392663235169785984501823739525394351733051482606866060284221514687,
45571920655033287624457059645951317874707791119499696476513837075565879985942917729462722118757905425701312643506221090048801329416927296720134427216904310863412827353626325379673788775871,
34296394687568637375,
86077007078112236427796586253964425044645295398146840155079474888551784899033930220792088843795639279659432556714491557566585866608932287,
4366328943986111,
249013416811745417621870315396241942184009859885152485047729178254582555915611237847389877625624365060888272396848135190743611839,
3850329463415943,
4648725015694390079937011532340589284790933658045041087,
37869229284026970724666326500585564423822059285937825857796855953431957351191312593343,
136884524487964207125940527866986674739133152998654048190539787064355999811289753939766379611659424976070250405286417826540755121310828847551,
3753033249120401582305681906970691688848372713796316840363705648963889101497134292663071138486181045436095,
41123187653167984500761876894676736990349096071,
44996463789158397766484357561797767,
118008667271,
122802657081593133822803430565370700391038550427355263772008514002410410072737204727487,
1965122984567431,
20026950712331245136045199649650040746380588735,
10778215507832092971603250037679523600385228670342943651837296554568931151414060469429146632508777572633798970087595632319,
553007379384945201936236702342571741541847717102856114058640184455131682119055061108170262850101412222325585586649791,
2395632864350961907780948361231286724763517606750286249065231379135,
3903297246093149994119697251102962932089140308170586425077926295506956105968952018524622349199206905590873716694662862518207195968191,
1293234771157695,
37964787109051175757058219952824444942843880210499715627993620720424534143332735416378978799512048351333500248613141801205191264484202206833069784255,
270228720831,
9831453786261640383,
531465896913320796862489089586738513351435940382101405985783845377809041698211857376535611913658276510295166658916563787365636577744189754128689384018590632416032179391,
133401645990576560603908988937976578840154229894678671679537765142036543076842664355827354373292292583992174440043418724215518975144688274116616354068671,
79260713078572438455706752933550089701716353730246260148918012123498243199828544087823960510887980163526702042579856898125115104880690784447,
214840867860672308310207,
9684179908028387606930966951637178947334956651365479184359506341057654028877488319,
257972881489074476700295,
1072855479074000803695663481799360354465392629820303490046888097855597637069447,
1632185465722615757640750861502353596036490742810881605808648294881927,
164060780234216609743696746508667801089852516034183,
3371545953437172487027119186561122180520831835212828075295612023880330556836647228497825070911,
34745330154694735495,
4028575129798561503983737922731186884052689836524482879620345689868000187233275983741314510580969219641151,
27449375253369026367,
3271929956036231,
182695364380838413704627380238756382653544060897509441659635924903563404933039510364001195080935849384394185497124633451699410816098829870976294056596677217854032644227105514255265677609751720517672920713583757591799615,
1890141093421872556422207463375252368619913783748884261399303162103815654482762545926187253383,
1306568604177142586135516629607304877384635983512258588660197902212511361594395792030508835207,
517973791111,
279300007147325204711815,
1448213190351679,
504265331223532892068534663]
def z16 : List ℕ := [1450906219876708254757639,33532922986523399,345004029359225662298254168210183,508571259291926177543,48760516172320503975932630791,1988073539104160523808887098388231,7333827892467307264276902371457338277276958471,16074037546459271,567153922183,452006339223685761159,7329707728126127820454023,15379183845473549556262004623513134215,1376626324615,33534301169650823,5957330443467911,363680899719,35011437959511754655270127013154796167,15519883693460103,15519883669518983,7410440780588465528317575,110310724263601982431812531847,9222692971948737269696511691986477442252746375,18985115023711879,99190355091976858745614434695,970888251093383,121335309145766851951278991751,7912754295209939716977096023892562446820448680327]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v16 : audit b16 s16 z16 = true := by decide +kernel
def b17 := advance b16 s16 z16 v16
def s17 : List ℕ := [71796909257563009362432263389508370182399612958566884892870394408633823354269305497077915240208514713355539259506068909092316864247724768970687059064127349809258594829015657804710516021349470180649540321279,
24363197890429336590819441135039607546283872255,
1684720824925664761588838124475407939927523206731724003840330102783,
14905760505380549251880495887491359865557342220150473871010274520138039833011984628116875961669387769451515370354296326697609913644279850815783495679,
1402070864308604454238938024490344911368854860635922259498888166399,
5363606421486891862385014971994426476158884543600847871,
19837981777827891622686013877185870362708806802587084437994815695611189657669115539697716204373605493589128110922176922286761050634963098319019111168474808221497370869418513407,
1547339011798745147249845247,
262490223561684578111490915098284147035365738875283440091069951,
18400161574738911966877792068999,
2886665058077829795313380471570854143127039,
3081317599368703,
377929168263,
71558712711,
1904096083764735,
69318129565740999721122550735563051842558917119,
3507434842639788543,
2032505011928727725084070458743287257285796780185780538875328088221251996008033781848379615282665535979172332403415207283314711103645065738768942345936261631,
69487964183208862342816904042986340191891892184170642550221779352603019351724448348480199275669588976668298336705620521584019409761026559,
417294515591,
6392340190494499810948684983132651928346367,
499270674140083498118301176458530247490407434434400597546041642280112698330431605141850951756629167871,
42817287757431007090290287494981428394638440191,
1779201830528284313220293652861292638075745843066014781623540774036774595938047,
161340644095,
35245455469149031167,
494364906239,
43162435311847256825890408008303359,
29934854340370459113116460215777686951261009181160406948117023404128371568231596562446832223900397657796486570201885711963650279118018893051485054134387689529962041718522480275950731854823558472778616261604912271569374528183669730870930885221212260703987812549057508510998150518603336473730303,
498209975551,
11041937910063801009318386496767,
3095228218301553715085925298051038905798874708697257100844568364099226067972593304462984013055,
85883648255,
3049721789637511,
2694112414233479,
13199058391751571312052578696643446779054650905880061144485953561291033505777306122536782792184931294454032696876888312063,
4070292806188460935,
27093113516060244335495,
1539011297564967262080602227646767002771877770494028406269410958398309151140808564077642897793929607706201735048294655,
11704937181105866869548713865954298434624271023985492699197490373714120062792556588607175689986303,
54440978311,
3253416462421613052635425999406848965628715216360003463,
476119625607,
342071727958212303354860233308157466324068575126304990455947135,
2096731752500146190506506671418799283505162065987620160634563353291766072036757824114150369307308621136826347397541759,
27258103483265794932588239496887604239726628155052590637182918067058559,
18115882158198658081683622001153301024075497158878426542165332715292543,
1310942779478797577271611585777001935953879013478360838811047656192035604188033374936872445423287747519471593120530209873126481651904543869339437590842933127,
12576818687790843090097663560931544418656722103238802794436309275775650089932271213711837607576408400373127500583140293503,
544254325134942759681867847,
770277465824940103,
544254325134769856581790591,
56640955955841120336390466323648879965429890598129934142405797587109412770745316016145719900830986383224780956566016591736953712568920135,
640552854028432980847883135,
4596132911839634312913204866495712620551354403704272174479489369543043231893108087999446442879,
41087715953031967767691869080406177188276965221300632911231,
749426022356045665100664038381642119239,
523675329607,
613401017650865128872981926190922084217103448326084769521367700492964097740331090504526608019260938112383,
284059229475779231965727015684578680930301195997394232079775103,
2418659149466899439832581503,
668975560858440715197328793424237979851743138718850365777249324227213346500056237701185287180376617253247,
1972740556281137756874205567,
22728880367275833766795051992450777665956499841379239752063,
37649920722030880332232908090712414251641444355640683012042300234862520424791815672586449436270975,
27461840462867016316701683251879960210979174390391665286783,
395099410133302262314682018485449121032518856768473028730539647,
2125208494412803283388583222245347646399421436753669051489778565912258927276768510591829853118757241800493712618778726883653697387718711019165961312875410503,
5173490493143533219357750689409740472475240431340207242861321510591995219871039606612097242794764854473113614438262752293476412548128243037529664044208769892023148574886258770075186815,
386524269639,
41756802729273962811872587073749690713387277237016727643775,
72451200552615745157759,
128646342292693797198919,
5097265958167783589843912214058414950353176852662667903,
1010954820088447,
225860330910683174835854799558486665501485025871167430815604157562152276151195699010953855,
94718551654688232822239092352717219078530470560367960572774551988091288703,
222744969630218823523795610225832667131040205394007368648606037126657085141479973675766825646823217655832139991495079086008032984119478807069620622584959,
967025679776478846755271807,
1185229289745812390897932944787237290352295919271680328885823108828806888830354559,
402508178042561439588504168285854981862416085382347668684013168116803696144976584517142987707259178331650319941144450578646832660478815547241636038815250559,
28243550820226820223,
4026250202264830743221325623429420117109881110223417820036571377692799,
229428781639,
12894172335385362366971518432949099390076825454622789492721621691251692703956552095396862268858945141510037631,
4978974543860441637718132131819290416236404511230701502890549779003234553980485567,
8871197755176452042272036581311,
397482056313473562378184250418889345105981185978951,
60538261970100544281505595850719243302858849047513294165174459098006091711,
593626859521357772710101379795783697102808998725567,
12042580885813336604611922801614724631307048187998034196547677688545764119747335616842026458506951182371844906012820070429216426342918237463303208950882229566685669030318935925966261609879578572190453397168970687,
1606603846681911844480232113413606462411603064921864791324248816583896280492991,
10323909668883228146098044843191364472207499063694671578773007731566534641288189124369112657750053280439295701109414932094174079168414701455720565367721923859391,
1527912229192802355408495551,
50092002834635462907669615878004902961908651751753466524117461795609561637162968735167,
511041859007,
28776732030204721278865211412243003235131291071,
1700930580516827738022602175,
129861654489736056138311,
43954185354808137328957382790920305989511853704174273627963128747784282169255825242695,
428153634350663,
32178361479902899271239,
3344918204387250468703782684540491473531603448486859600291690347224204060636771199482928327358911,
2451103622191743306652383188420498578532799,
12922649920592818171554326066698003705773636783797564229699707054263605712836782377536165796633020102806457042945441419711,
386532025707958474844548365848016115418335134909784511,
30019575487,
528266653375,
3547407564353364163288852655687,
60273826220050578606072214384408505259902435431932148654105995502599796415,
348248455371601889611330082354079478343870571205519147973299168799516081849151496881825132899161510269167981439182527,
35794665647819993933315413370743127977118595015166225749231324181241588745247030733907154486110726442519165631,
493763184394654339940943580237101135629970303000974389489740967881242515557055,
1101892525473251284038731892739810314866406672185784479642831451844365080905970367,
5584868100769515446021812754206448067701780083027179059946667779905228052840886950798706033343,
786362355686591,
7601728545084388724098480755635070285504115639224327115912729703312085270688314254980124668813284621692164892481772147083241774402751,
2783109420186826390956861813520909560984271503596516543,
207878308672433335140132802485338809499945185338559,
65599728877251295181929657386545556584722944396634050383663485369693662593074919906209365282529831760811723649979428081578611761721867847,
279170473855443481432234191714616566087,
221400947878957300535825944529963707269597795882043691766446271,
37399778072881893328571743105637874807181737347143101619693759,
2507134204727487,
7478941248173164554644216528194963810684890440008519930737584369804038220620829510400978719382049512166668233768716394124028439748799,
222504218951,
762383821926941666020615476097309188964204550821608324669464935437686836798489744312121969164927728749347348320015673859513627813661635353631032119408547902189430501557860667061787607548632752538933565902443375022691849474621218746572389195864109493528997362008409153444459401536162442675227262783,
880678013797069318157874906328914829597846019867929855721642223782124772818339825507511503085691762171767111]
def z17 : List ℕ := [84018567,1224057839533706428315015,575243758983,138596654471,1218731535245026615493511,2570508948277461254288263,10147325070576519,619326028679,74373579974134228871,569825187362695,4556621466333063,329228652798719049607,25684594199904658096973314726776029255,286065875607347212359,120098856937859885749769742407,19957911599919397921846624869101680711,5127300924343367,1218190291102109905759611580200007,33533032540712007,21938123845340668174737519069772561479,2907385783165511,46461511,18065991,2046687197767,17932002887,5839871134586123558458951,3741316733496903,27307250805653063,356461047181416079687,691813921095,166185095659405912391]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v17 : audit b17 s17 z17 = true := by decide +kernel
def b18 := advance b17 s17 z17 v17
def s18 : List ℕ := [1156565035065217075561828080836740005365885626545887387647931383807,
2038377188151295,
106786453084840291989503,
24820784366257268735,
33453133117849664511,
165684039370016909151231,
8352003979613030567333581894586884679496703,
850655198123367013099836555254456968191,
2104147973024418710887784265734762158027269010965716479,
123167622761729719917164623163354623,
3981462219585023,
174444263677530060416511,
57449315278056048264548732928828235354978124994498942166129078527889018619422816005308020957389489910230609694144646993929107967,
4780808883690016932280740823233725541585812833287143995790015572818175730245701866519629181707345516726019617004191932792479905146872376268483071,
231558998119195306160639,
2887548003435007,
18855284005340736085759,
1628909272223487,
11942277312997721051642386527843350271,
14873859266021935753730849928605164733153156059513653323519,
6001134734303696524684566828060155675474687,
87345556988225871245764043283732576621115693339275433379627116525816606851277095382663196303302402838089947051536621119269631,
570953755872782421736861859259177842864895,
21969056125882488812406989251121797506711808281336031011583,
1088023721572189359187228775042877614918868012853221429054964050652098239689572187118439231127384469431858955135676234118108342654015603410211342708604598655541287024722820640542186265194019749119,
260593667327,
435761295640981691519446568783013662847005968431398670140179288302040774288654340344158055272243676565626036408312181241920932808103140619519,
29790391974994803575783597923048441100335761019050506493641421258625646990085900644929109257143598730955805524128744766920964665776171172277109974271,
558861338428655764315559749446519960252948715466390784734483522076116987492041195334569193005912401377535,
12248834448083243993739898515789331141917344613123364501426967612999228134493085463095401450582141938991609832127084404373894086021153401316499111298930881894673768660330751,
696319278479467274276172031,
542944769799087877046904580349578762071239758927579299026617206927145712674522356194245721992114790655,
992744047279382363699319209855,
3060005233931232226585482531369662139867961733646348253837728768336325873230725704720901446552753340935106271859520672361267709477196022301220143195548086143,
172202982959540033615743,
5825819806965635037858843059931212130079575389376195356593730575952918040261224319,
623320257547475878192987664150777919874309359439866002335664681491497422876373485953874745663244956321076640030219611397736692452930051111807,
1967091665498112356140300658340873177433991232715975551,
35141787836499972991,
26768720899475616883308202427351519337089080659029896649032266658374527,
31438012630550404479,
1887333415310128201058512255,
127501012075481064658303,
130452524862916405356403382895256694671576616232319,
1540555629636060464770555265727214252413027009352411998222235430828748785116057192932591073663,
100144985691393598590918224648046075150312990887618866687193886269462367954671929011305513820489936165782317257733073000096745180935281675322485029100101609363770271214325522844031,
228900974128657324974739896413670366786485959301779792382559288485233547510510439019896797472735949183,
216212583745578283025460209272314810163583,
318400829533082073353385100823335930458339433083179249166777581518502810558079,
2640645629274628582839582713844917011646975391319255625104270226220920124016825015850640217378263166611071,
2040203911886463,
46639683579900798756479,
4408999175158399,
972186344177219065747106431,
123316424132412281608732601300586383208530754154384994571435105815126286007640123810453374647454787925924013766445636460194130010136504696610758377746990056001943306948927228962839186991083529135731018550186880266879,
26708178895724222161876876714390878013406282706706075696980607,
12931659622258320841769572905764498712678816751740937802555380919960879994179778025445594678730777248086835079147282300031,
1137622866991944843303680883095702605222105767828900985900159754160635491970175,
1547727117320749033381089891486087327106652434001224487852469417087,
1229741151570566902518125203006934412578364404925021682276463399716862749432652662805029185627401282700415,
2411386358069547494496118242937530700024315961149262477777497346347448475840311703794104108361538384890592547733156119914034148126776097832742361739073312895,
2836144283784226016050272352471158432196454146234872224609989052755075899502250816559893338712191,
638175129038999360717546396557993206861252976085987455,
278347912445044176166073839672009814368548369515855212293147939522774308452439818646279919744163466159230777395071643431689264000951678509571514362251295423801536211283543137439859669373228093158896689279,
325255958344678177093298019596638224026010662272959,
2743960963240574868195333109099828561334814699773611686400630772652549592496571673936024695741771711,
3016452381562745226061297188860675531825140249874921407,
31383637469504889803322399427870566571663886175597592307647,
1967091665498112078331649539293455740538315634123962695,
847031783666403187703542316890777882001831172386651071,
55499601134850804835671960843352916455557758307026150573185522394914796724659171093439,
6142233748185359397393716442047,
701335973705775815746723867462709215810404119133071395698161569328593355256952826329228517258149423938820682267815766656916972479,
5879954342060497854840662543154766662405881536898277113279,
55746123670662393730098117074315289286057389503,
296901297696025267440107052990669044627422355611427444707975317359218584250541062057620927,
2029754696235753367791962990079284876634808166505562505714721506067127546835690943,
5240909693355582610800894769599,
1606556678396050002055906426009635661225402265177774280029123608916207659903423,
26236456055103006844242785510708483509351332414538606406621165402081828030149487991698218068013503,
38011520803266958022883308171256255,
37190516064550264021215985117951629034497013208266242120043780605975895645812889659598256487072803224486474660080398105116351,
42988337917030628242792816425520831,
8091013893634749384866717565282659168689061125526532223733047969871525054187104729789737260735,
239675284537906249131711,
48696018556896225262013796055231248707577265581432558320319,
4806219187493604193970703411382293083665199382307573323636855023862066697922203520799182121663,
123521432190932751020735,
2218650310595407459430783881237873890673657620009116351,
201537153811056381957564393942242117047801063361329589828448789626469181828354349555509561490196306055606274882751,
1102066128195054126378955002438785256078206291873229188716671191397994200274287557754704075812384837123175687955528673663051164863,
23111834711936250102462628411868353800599073983,
12453394445098208965608179563191261783114066654642487361654234491352740937526304360303676325238455568203343794757983407230084910260151487,
4474535190690222284830711945852837108634349504814381247,
1706687102392107022771515487023144798372928898781636799,
3765051252316726281277342182425809484705530534566610289785924829032896886300538275767838479122542063077764786507672146875082634575843130301962377683737637286079,
51065575997062881153675042371182141781390527955851806015834118186921639800309131429891076361354091460159872009326332888145362215134444368784303510356218039661748415,
79911353231755631115084868493903893701248707928378908394075580920041930559,
177501351705155879234338678780684559687685050198222162020999113687021314222553333027421442774018813759,
402296904590879683041369854157869211546287094912308249146084455916535170807699442594477887,
2303313866248874209670867960990845744981893351436339848582097854527088374287350214797731725367484222537254303715288895,
140366835741713210198477516841033282884290740256618217237805379818226561666510102585396649909499616196458201681393626397909902138551979120126616371811452330167687793863637303902296456607890239,
88919179286132331729474674804452159,
15917231958014763884930514889738047958548548888881705470723525987557803873392645884680625305926221835969759212734686524223,
7565256674894636405001420906031878585477274692242292959712699620606682377304486730442738295615,
307373407942948716122416494692479967831732714323161674646816295877546870264040377575409974011485343988011681345766308641095810367,
5214077341930690792234392606497387977496014161422904639,
186631876227115742622970268350402587243399366792907055411919416508157926745498645284283411779700199553151685702544861536341446892368696964415,
21647319482794798109298334775171121171119130524540977279663894951523884638027160939841482632595022538803849808873870804155562745542534463,
840966145060768705425606944645690764407887595972015266549954419993761494429299210661194306807662299048800516143817553577634288892223,
39413305616291206850477892444790277116424510331397721621006477491942109563169545589766971281612315426513888917936111862595133077175274566101921950015,
12103311215166518423270488155462970412880544285401750251568821462779424087217329832444291063633869801981934674047325794623,
47908037913507404278217528708967698778395341305265261626408077624714635829567,
161264002289215427639347745873138598701977639889014696925754984998873905028403341806114805994029158810292531849297326240163143,
90674525511,
1232354295372723823840397828871111802392470354503915427855978476637132397535100175912542045536021265820662558697782847,
70799667077732276051096278307499673881082076743698131754397601528128631847928203669055,
16948292771261952291324186579684201835238439736768399999509508944690729229068694835076023911678291890546685090969157425320304095701178652290125362751,
51346820689741993671494846678296127,
77425162904134163324072181467371418404749356194885069944621012389676668977429014935336379366858007882140130198655992465502137019384696109631,
3236349298315545778849691590823363054246013078428161191235044305471,
210124843884328161636927,
20713618068547024587574200198950002601544873453180673117891222959378546114293586253454392432187835380090790463,
16424944470294789183,
247555449476933551258064802247957166085373311955434800890476230626502728554958711334665448775,
1868774876183879,
655180131497566003950957424281327064595926076568953671,
11387431959859344201354199157419391793325923510674833371759753765909418114546339329628247275700745464091040745896537027399]
def z18 : List ℕ := [13941063,71337287,89306439,26324295,8461639,120791879,115635015]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v18 : audit b18 s18 z18 = true := by decide +kernel
def b19 := advance b18 s18 z18 v18
def s19 : List ℕ := [360189086434691610146671419872941353243575378790142325277850140671,
27604952408417432053921420611084800020929990526398820572989441998547783]
def z19 : List ℕ := [2887]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 26000 in
theorem v19 : audit b19 s19 z19 = true := by decide +kernel
def b20 := advance b19 s19 z19 v19
theorem all_slots : UpToTwelve := done b20 2887 rfl (by decide)
end ShufTen.Cover


namespace ShufTen

/-- Even binary words with at most twelve runs have a shuffle-square cut. -/
theorem twelve_run_result (w : List (Fin 2)) (even : ∀ d, Even (w.count d))
    (runs : ∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) :
    ∃ a b c, w = a ++ b ++ c ∧ ∃ z : List (Fin 2 × Bool),
      (z.map Prod.fst = b ++ a ++ c ∨ z.map Prod.fst = a ++ c ++ b ∨ z.map Prod.fst = c ++ b ++ a) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst :=
  cutSS_to_goal (at_most_twelve Cover.all_slots w even runs)

end ShufTen

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1.H2 := by
  intro w even _ _ _ runs _ _ _ _ _
  exact ShufTen.twelve_run_result w even runs
