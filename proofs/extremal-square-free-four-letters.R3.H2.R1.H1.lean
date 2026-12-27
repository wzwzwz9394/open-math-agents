-- Credit: @longvvy
import OMAReductions.R_extremal_square_free_four_letters_R3_H2_R1

/-!
A suffix certificate for the missing-letter case. We read from right to left,
starting at the last three positions b-1, b, b+1. At each node we either
reach a contradiction already, or check the case that the suffix starts at a
and then all three ways to extend it to the left.

A charge has the form A | B A c B. The first A cannot cross the missing
letter at a-1. The second B can extend past b+1. Even when a suffix admits
several local matches, two gaps can force incompatible letters at the same
position beyond its right end.
-/

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R3

namespace TernarySuffix

def readAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => readAt xs i

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

/-- Queries 0 and 1 ask for an initial charge avoiding the second or
third letter, respectively. Query i+1 for i > 0 asks for a charge at i
avoiding the preceding letter. The first two queries are available only
when the whole interval is visible. -/
def gap (q : ℕ) := q - 1
def avoid (q : ℕ) := if q < 2 then q + 1 else q - 2

/-- Check a condition on every possible pair (j, |B|), where j is the
position of c. We try j = i+s+1 and |A| = k. Compare just the visible
portions of both repeated blocks. -/
def audit (xs : List ℕ) (full : Bool) (q : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  let n := xs.length
  let i := gap q
  (full || decide (2 ≤ q)) && decide (i+5 ≤ n) &&
  every (fun s =>
    let j := i+s+1
    !(readAt xs (j+1) == readAt xs i && readAt xs j != readAt xs (avoid q)) ||
    every (fun k =>
      let l := s+1-k
      !((!full || decide (k ≤ i)) &&
        every (fun u => readAt xs (i-1-u) == readAt xs (j-1-u)) (min k i) &&
        every (fun u => readAt xs (i+u) == readAt xs (j+1+u)) (min l (n-(j+1)))) ||
      test j l) (s+1)) (n-i-2)

/-- All matches cover the same exterior position and agree on whether
its letter is r. -/
def forces (xs : List ℕ) (full : Bool) (q t r : ℕ) (e : Bool) : Bool :=
  audit xs full q fun j l =>
    let u := xs.length+t-(j+1)
    decide (u < l) && ((readAt xs (gap q+u) == r) == e)

inductive Reason where
  | shortOrEqual
  | empty (q : ℕ)
  | clash (q q' t r : ℕ)

def reject (xs : List ℕ) (full : Bool) : Reason → Bool
  | .shortOrEqual => full && (decide (xs.length < 5) || readAt xs 0 == readAt xs 2)
  | .empty q => audit xs full q (fun _ _ => false)
  | .clash q q' t r => forces xs full q t r true && forces xs full q' t r false

inductive Tree where
  | square (p : ℕ)
  | dead (reason : Reason)
  | branch (stop : Reason) (x y z : Tree)

def check (xs : List ℕ) : Tree → Bool
  | .square p => decide (0 < p) && decide (2*p ≤ xs.length) &&
      every (fun i => readAt xs i == readAt xs (p+i)) p
  | .dead reason => reject xs false reason
  | .branch stop x y z => reject xs true stop && check (0::xs) x &&
      check (1::xs) y && check (2::xs) z

theorem every_iff {p : ℕ → Bool} {n : ℕ} :
    every p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · exact h
      · exact hs i lt
    · exact fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩

/-- Numerical form of the assumptions on a counterexample. The exterior
of the word may be padded arbitrarily, since equalities there are used
only where a witness supplies a second copy of B. -/
structure Bad (v : ℕ → ℕ) (a b : ℕ) : Prop where
  wide : a+3 ≤ b
  ne : v a ≠ v (a+2)
  small : ∀ i, a ≤ i → i ≤ b → v i < 3
  free : ∀ i p, 0 < p → i+2*p ≤ b+2 → (∀ u < p, v (i+u) = v (i+p+u)) → False
  supply : ∀ g h, a ≤ g → g+3 ≤ b → (g = a ∨ h+1 = g) →
    ∃ j k l : ℕ, 0 < l ∧ j = g+l+k ∧ j ≤ b ∧ k ≤ g-a ∧ v j ≠ v h ∧
      (∀ u < k, v (g-1-u) = v (j-1-u)) ∧ (∀ u < l, v (g+u) = v (j+1+u))

structure Fits (v : ℕ → ℕ) (d b : ℕ) (xs : List ℕ) : Prop where
  len : d + xs.length = b+2
  eq : ∀ i < xs.length, readAt xs i = v (d+i)

variable {v : ℕ → ℕ} {a b d : ℕ} {xs : List ℕ} {full : Bool} {q : ℕ}

theorem audit_sound (bad : Bad v a b) (fit : Fits v d b xs) (ad : a ≤ d)
    (start : full = true → d = a) {test : ℕ → ℕ → Bool}
    (ok : audit xs full q test = true) :
    ∃ j l, test j l = true ∧ j+1 < xs.length ∧ gap q+l ≤ j ∧
      ∀ u < l, v (d+(gap q+u)) = v (d+(j+1+u)) := by
  simp only [audit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hq,hi⟩,casesJ⟩ := ok
  have len := fit.len
  have hh : avoid q < xs.length := by
    unfold avoid
    unfold gap at hi
    split <;> omega
  have choice : d+gap q = a ∨ d+avoid q+1 = d+gap q := by
    by_cases lt : q < 2
    · have e := start (hq.resolve_right (by omega))
      left
      unfold gap
      omega
    · right
      rw [avoid,if_neg lt,gap]
      omega
  obtain ⟨p,k,l,hl,hp,pb,hk,ne,left,right⟩ :=
    bad.supply (d+gap q) (d+avoid q) (by omega) (by omega) choice
  let s := l+k-1
  let j := gap q+s+1
  have pj : p = d+j := by unfold j s; omega
  have jb : j+1 < xs.length := by omega
  have gi : j = gap q+s+1 := rfl
  have ls : l = s+1-k := by unfold s; omega
  have js := every_iff.mp casesJ s (by omega)
  have first : (readAt xs (j+1) == readAt xs (gap q) &&
      readAt xs j != readAt xs (avoid q)) = true := by
    rw [fit.eq _ jb,fit.eq _ (by omega),fit.eq _ (by omega),fit.eq _ hh]
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rw [← Nat.add_assoc,← pj]
    exact ⟨(right 0 hl).symm,ne⟩
  rw [first,Bool.not_true,Bool.false_or] at js
  have ks := every_iff.mp js k (by omega)
  have seen : (!full || decide (k ≤ gap q)) = true := by
    cases full
    · rfl
    · have := start rfl
      simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
      omega
  have al : every (fun u => readAt xs (gap q-1-u) == readAt xs (j-1-u))
      (min k (gap q)) = true := by
    apply every_iff.mpr
    intro u hu
    rw [fit.eq _ (by omega),fit.eq _ (by omega),beq_iff_eq,
      show d+(gap q-1-u) = d+gap q-1-u by omega,
      show d+(j-1-u) = p-1-u by omega]
    exact left u (by omega)
  have br : every (fun u => readAt xs (gap q+u) == readAt xs (j+1+u))
      (min (s+1-k) (xs.length-(j+1))) = true := by
    apply every_iff.mpr
    intro u hu
    rw [fit.eq _ (by omega),fit.eq _ (by omega),beq_iff_eq,
      show d+(gap q+u) = d+gap q+u by omega,
      show d+(j+1+u) = p+1+u by omega]
    exact right u (by omega)
  rw [seen,al,br] at ks
  refine ⟨j,l,?_,jb,by omega,?_⟩
  · rw [ls]
    exact ks
  · intro u hu
    rw [show d+(gap q+u) = d+gap q+u by omega,show d+(j+1+u) = p+1+u by omega]
    exact right u hu


theorem forces_sound (bad : Bad v a b) (fit : Fits v d b xs) (ad : a ≤ d)
    (start : full = true → d = a) {t r : ℕ} {e : Bool}
    (ok : forces xs full q t r e = true) :
    (v (d+(xs.length+t)) == r) = e := by
  obtain ⟨j,l,test,hj,gl,right⟩ := audit_sound bad fit ad start ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  let u := xs.length+t-(j+1)
  have hu : u < l := test.1
  have same := right u hu
  rw [show j+1+u = xs.length+t by unfold u; omega] at same
  rw [← same,← fit.eq _ (by omega)]
  exact test.2

theorem reject_sound (bad : Bad v a b) (fit : Fits v d b xs) (ad : a ≤ d)
    (start : full = true → d = a) {reason : Reason}
    (ok : reject xs full reason = true) : False := by
  cases reason with
  | shortOrEqual =>
    simp only [reject,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have da := start ok.1
    have := bad.wide
    have := fit.len
    have e := ok.2.resolve_left (by omega)
    rw [fit.eq _ (by omega),fit.eq _ (by omega),da] at e
    exact bad.ne e
  | empty q =>
    rw [reject] at ok
    obtain ⟨_,_,h,_⟩ := audit_sound bad fit ad start ok
    contradiction
  | clash q q' t r =>
    rw [reject,Bool.and_eq_true] at ok
    have h := forces_sound bad fit ad start ok.1
    have k := forces_sound bad fit ad start ok.2
    rw [h] at k
    contradiction

theorem check_sound (bad : Bad v a b) (fit : Fits v d b xs) (ad : a ≤ d) (db : d ≤ b)
    {tree : Tree} (ok : check xs tree = true) : False := by
  induction tree generalizing d xs with
  | square p =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hp,le⟩,h⟩ := ok
    have := fit.len
    apply bad.free d p hp (by omega)
    intro i hi
    have eq := every_iff.mp h i hi
    rw [beq_iff_eq,fit.eq _ (by omega),fit.eq _ (by omega),← Nat.add_assoc] at eq
    exact eq
  | dead reason =>
    exact reject_sound bad fit ad (full := false) (by simp) ok
  | branch stop x y z ihx ihy ihz =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨halt,cx⟩,cy⟩,cz⟩ := ok
    have gt : a < d := by
      by_contra! le
      exact reject_sound bad fit ad (fun _ => by omega) halt
    have step : Fits v (d-1) b (v (d-1)::xs) := by
      constructor
      · rw [List.length_cons]
        have := fit.len
        omega
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          rw [List.length_cons] at hi
          rw [readAt,fit.eq i (by omega),show d-1+(i+1) = d+i by omega]
    have h := bad.small (d-1) (by omega) (by omega)
    interval_cases v (d-1)
    · exact ihx step (by omega) (by omega) cx
    · exact ihy step (by omega) (by omega) cy
    · exact ihz step (by omega) (by omega) cz


/-- Relabel the last two letters of the interval 0, 1 and the absent
letter 3. The one remaining symbol has label 2. -/
def label (x y z c : Fin 4) : ℕ :=
  if c = x then 0 else if c = y then 1 else if c = z then 3 else 2

theorem label_injective {x y z : Fin 4} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Function.Injective (label x y z) := by
  intro c d eq
  unfold label at eq
  split_ifs at eq <;> omega

def symb (w : List (Fin 4)) (i : ℕ) : Fin 4 := w[i]?.getD 0

variable {w : List (Fin 4)}

theorem present {i : ℕ} (hi : i < w.length) : w[i]? = some (symb w i) := by
  simp [symb,List.getElem?_eq_getElem hi]

open Classical

noncomputable def charges (w : List (Fin 4)) (b g : ℕ) :=
  (Finset.univ : Finset (Fin 4)).filter fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t

theorem choose_charge (sf : SquareFree w) (ha : 1 ≤ a) (hb : b+2 ≤ w.length)
    (active : ∀ i, a < i → i+3 ≤ b → 0 < (charges w b i).card)
    (two : (charges w b a).card = 2)
    {g h : ℕ} (ag : a ≤ g) (gb : g+3 ≤ b) (which : g = a ∨ h+1 = g) :
    ∃ c ∈ charges w b g, c ≠ symb w h := by
  rcases which with rfl|rfl
  · by_contra! hn
    have : (charges w b g).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ hx _ hy => (hn _ hx).trans (hn _ hy).symm
    omega
  · have pos : 0 < (charges w b (h+1)).card := by
      rcases eq_or_lt_of_le ag with he|lt
      · rw [← he,two]
        decide
      · exact active _ lt gb
    obtain ⟨c,hc⟩ := Finset.card_pos.mp pos
    refine ⟨c,hc,?_⟩
    have prev := (neighbors sf (h+1) b (by omega) c (Finset.mem_filter.mp hc).2).1
    intro he
    exact prev ((present (by omega : h < w.length)).trans (congrArg some he.symm))

/-- Read the two copies pointwise. If the first A covered a-1,
its mate would put the missing letter strictly before the charge. -/
theorem blocks {z c : Fin 4} {g : ℕ} (ha : 1 ≤ a)
    (mark : w[a-1]? = some z)
    (absent : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some z) (ag : a ≤ g)
    (hc : c ∈ charges w b g) :
    ∃ j k l : ℕ, 0 < l ∧ j = g+l+k ∧ j ≤ b ∧ k ≤ g-a ∧ w[j]? = some c ∧
      (∀ u < k, w[g-1-u]? = w[j-1-u]?) ∧ (∀ u < l, w[g+u]? = w[j+1+u]?) := by
  obtain ⟨s,A,B,t,hB,eg,hp,e⟩ := (Finset.mem_filter.mp hc).2
  let j := (s ++ A ++ B ++ A).length
  have hj : j = g+B.length+A.length := by simp only [j,eg,List.length_append]
  have hl := List.length_pos_iff.mpr hB
  have left (u : ℕ) (hu : u < A.length) : w[g-1-u]? = w[j-1-u]? := by
    apply common_block (s:=s) (u:=s++A++B) (X:=A)
      (t:=B ++ A ++ c::B ++ t) (v:=c::B ++ t)
    all_goals first | (simp [e,List.append_assoc]; done) |
      (simp only [j,eg,List.length_append]; omega)
  have hk : A.length ≤ g-a := by
    by_contra! big
    have h := left (g-a) big
    rw [show g-1-(g-a) = a-1 by omega,mark] at h
    change j ≤ b at hp
    exact absent (j-1-(g-a)) (by omega) (by omega) h.symm
  refine ⟨j,A.length,B.length,hl,hj,hp,hk,?_,left,?_⟩
  · rw [e,List.append_assoc _ (c::B) t,List.getElem?_append_right (le_refl j)]
    change ((c :: B) ++ t)[j-j]? = some c
    simp
  · intro u hu
    apply common_block (s:=s++A) (u:=s++A++B++A++[c]) (X:=B)
      (t:=A ++ c::B ++ t) (v:=t)
    all_goals first | (simp [e,List.append_assoc]; done) | (simp [j,eg] <;> omega)


theorem counterexample {z : Fin 4} (sf : SquareFree w) (ha : 1 ≤ a)
    (wide : a+3 ≤ b) (hb : b+2 ≤ w.length) (mark : w[a-1]? = some z)
    (absent : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some z)
    (active : ∀ i, a < i → i+3 ≤ b → 0 < (charges w b i).card)
    (two : (charges w b a).card = 2) (ne : w[a]? ≠ w[a+2]?)
    {f : Fin 4 → ℕ} (inj : Function.Injective f) (small : ∀ c, c ≠ z → f c < 3) :
    Bad (fun i => f (symb w i)) a b := by
  constructor
  · exact wide
  · intro eq
    apply ne
    rw [present (by omega : a < w.length),present (by omega : a+2 < w.length),inj eq]
  · intro i ai ib
    apply small
    intro eq
    exact absent i ai ib ((present (by omega : i < w.length)).trans (congrArg some eq))
  · intro i p hp hi same
    apply no_equal_shift sf i p hp (by omega)
    intro u hu
    rw [present (by omega : i+u < w.length),present (by omega : i+p+u < w.length),
      inj (same u hu)]
  · intro g h ag gb which
    obtain ⟨c,hc,hne⟩ := choose_charge sf ha hb active two ag gb which
    obtain ⟨j,k,l,hl,hj,jb,hk,ec,left,right⟩ := blocks ha mark absent ag hc
    refine ⟨j,k,l,hl,hj,jb,hk,?_,?_,?_⟩
    · intro eq
      apply hne
      have e : symb w j = c := congrArg (fun o => o.getD 0) ec
      exact e.symm.trans (inj eq)
    · intro u hu
      unfold symb
      rw [left u hu]
    · intro u hu
      unfold symb
      rw [right u hu]

set_option maxRecDepth 4096 in
def cert010 : Tree :=
  (.branch .shortOrEqual (.square 1) (.square 2)
    (.branch .shortOrEqual
      (.branch .shortOrEqual (.square 1)
        (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
          (.branch (.empty 0) (.dead (.empty 2))
            (.branch .shortOrEqual
              (.branch (.empty 0) (.square 1) (.dead (.empty 2))
                (.branch (.empty 0)
                  (.branch .shortOrEqual (.square 1)
                    (.branch (.clash 1 4 0 2)
                      (.branch .shortOrEqual (.square 1) (.square 2)
                        (.branch (.empty 0) (.square 4)
                          (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
                            (.branch .shortOrEqual
                              (.branch (.empty 1) (.square 1)
                                (.branch (.empty 0) (.dead (.empty 3)) (.square 1)
                                  (.branch (.empty 1) (.square 3)
                                    (.branch .shortOrEqual
                                      (.branch (.empty 0) (.square 1)
                                        (.branch .shortOrEqual (.square 2) (.square 1)
                                          (.branch (.empty 0)
                                            (.branch (.empty 1) (.square 1)
                                              (.branch (.empty 2) (.dead (.empty 3))
                                                (.square 1)
                                                (.square 3))
                                              (.dead (.empty 5)))
                                            (.square 4)
                                            (.square 1)))
                                        (.branch (.empty 0)
                                          (.branch .shortOrEqual (.square 1)
                                            (.branch (.empty 0)
                                              (.branch .shortOrEqual (.square 1) (.square 2)
                                                (.dead (.empty 3)))
                                              (.square 1)
                                              (.branch (.empty 0)
                                                (.branch (.empty 1) (.square 1) (.square 3)
                                                  (.branch .shortOrEqual (.square 2)
                                                    (.branch (.empty 0)
                                                      (.branch (.empty 0) (.square 1)
                                                        (.branch .shortOrEqual (.square 2)
                                                          (.square 1)
                                                          (.branch (.empty 0)
                                                            (.dead (.empty 5))
                                                            (.branch .shortOrEqual
                                                              (.branch (.empty 0)
                                                                (.square 1)
                                                                (.square 4)
                                                                (.branch (.empty 0)
                                                                  (.dead (.empty 5))
                                                                  (.dead (.empty 8))
                                                                  (.square 1)))
                                                              (.square 1)
                                                              (.square 2))
                                                            (.square 1)))
                                                        (.branch (.empty 1)
                                                          (.branch .shortOrEqual (.square 1)
                                                            (.dead (.clash 4 12 2 0))
                                                            (.square 2))
                                                          (.square 3)
                                                          (.square 1)))
                                                      (.square 1)
                                                      (.branch .shortOrEqual
                                                        (.branch (.empty 3) (.square 1)
                                                          (.branch (.empty 0)
                                                            (.branch .shortOrEqual
                                                              (.square 1)
                                                              (.square 2)
                                                              (.branch (.empty 0)
                                                                (.dead (.empty 7))
                                                                (.branch (.empty 0)
                                                                  (.dead (.empty 8))
                                                                  (.square 1)
                                                                  (.branch .shortOrEqual
                                                                    (.branch (.empty 1)
                                                                      (.square 1)
                                                                      (.square 6)
                                                                      (.dead (.empty 10)))
                                                                    (.square 2)
                                                                    (.square 1)))
                                                                (.square 1)))
                                                            (.square 1)
                                                            (.branch (.empty 1) (.square 3)
                                                              (.branch .shortOrEqual
                                                                (.dead (.clash 4 14 0 2))
                                                                (.square 1)
                                                                (.square 2))
                                                              (.square 1)))
                                                          (.square 4))
                                                        (.square 2)
                                                        (.square 1)))
                                                    (.square 1)))
                                                (.branch .shortOrEqual (.square 6)
                                                  (.square 1)
                                                  (.square 2))
                                                (.square 1)))
                                            (.square 2))
                                          (.branch (.empty 1) (.square 3) (.square 1)
                                            (.branch .shortOrEqual (.dead (.empty 4))
                                              (.square 2)
                                              (.square 1)))
                                          (.square 1)))
                                      (.square 1)
                                      (.square 2))
                                    (.square 1)))
                                (.branch .shortOrEqual (.square 2)
                                  (.branch (.empty 0)
                                    (.branch (.empty 0) (.square 1)
                                      (.dead (.clash 5 13 0 2))
                                      (.branch (.empty 1) (.dead (.clash 3 14 2 0))
                                        (.square 3)
                                        (.square 1)))
                                    (.square 1)
                                    (.square 4)) (.square 1)))
                              (.square 2) (.square 1))) (.square 1)))
                      (.square 1) (.square 6)) (.square 2))
                  (.branch (.empty 1) (.square 3) (.square 1)
                    (.branch .shortOrEqual
                      (.branch (.empty 1) (.square 1)
                        (.branch (.empty 0) (.dead (.empty 3)) (.square 1)
                          (.branch (.empty 1) (.square 3)
                            (.branch .shortOrEqual
                              (.branch (.empty 0) (.square 1)
                                (.branch .shortOrEqual (.square 2) (.square 1)
                                  (.branch (.empty 0)
                                    (.branch (.empty 1) (.square 1)
                                      (.branch (.empty 2) (.dead (.empty 3)) (.square 1)
                                        (.square 3))
                                      (.branch .shortOrEqual (.square 2)
                                        (.branch (.empty 0)
                                          (.branch (.empty 0) (.square 1)
                                            (.branch .shortOrEqual (.square 2) (.square 1)
                                              (.branch (.empty 1) (.square 6)
                                                (.branch .shortOrEqual
                                                  (.branch (.empty 0) (.square 1)
                                                    (.square 4)
                                                    (.dead (.empty 7)))
                                                  (.square 1)
                                                  (.square 2))
                                                (.square 1)))
                                            (.branch (.empty 1)
                                              (.branch .shortOrEqual (.square 1)
                                                (.branch (.empty 0)
                                                  (.branch .shortOrEqual (.square 1)
                                                    (.square 2)
                                                    (.branch (.empty 0) (.square 4)
                                                      (.branch (.empty 0)
                                                        (.branch (.empty 2) (.square 1)
                                                          (.dead (.empty 6))
                                                          (.square 3))
                                                        (.square 1)
                                                        (.dead (.empty 5)))
                                                      (.square 1)))
                                                  (.square 1)
                                                  (.branch (.empty 0)
                                                    (.branch (.empty 1) (.square 1)
                                                      (.square 3)
                                                      (.branch .shortOrEqual (.square 2)
                                                        (.branch (.empty 0)
                                                          (.dead (.empty 5))
                                                          (.square 1)
                                                          (.branch .shortOrEqual
                                                            (.branch (.empty 6) (.square 1)
                                                              (.branch (.empty 0)
                                                                (.dead (.empty 8))
                                                                (.square 1)
                                                                (.branch (.empty 1)
                                                                  (.square 3)
                                                                  (.branch .shortOrEqual
                                                                    (.branch (.empty 0)
                                                                      (.square 1)
                                                                      (.branch .shortOrEqual
                                                                        (.square 2)
                                                                        (.square 1)
                                                                        (.branch (.empty 0)
                                                                          (.branch (.empty 1)
                                                                            (.square 1)
                                                                            (.dead (.empty 14))
                                                                            (.dead (.empty 5)))
                                                                          (.square 4)
                                                                          (.square 1)))
                                                                      (.dead (.empty 11)))
                                                                    (.square 1)
                                                                    (.square 2))
                                                                  (.square 1)))
                                                              (.square 4))
                                                            (.square 2)
                                                            (.square 1)))
                                                        (.square 1)))
                                                    (.branch .shortOrEqual
                                                      (.dead (.clash 4 16 1 0))
                                                      (.square 1)
                                                      (.square 2))
                                                    (.square 1)))
                                                (.square 2))
                                              (.square 3)
                                              (.square 1)))
                                          (.square 1)
                                          (.branch .shortOrEqual
                                            (.branch (.empty 3) (.square 1)
                                              (.branch (.empty 0) (.dead (.empty 5))
                                                (.square 1)
                                                (.branch (.empty 1) (.square 3)
                                                  (.branch .shortOrEqual
                                                    (.branch (.empty 0) (.square 1)
                                                      (.dead (.empty 8))
                                                      (.branch (.empty 0) (.dead (.empty 9))
                                                        (.branch (.empty 1) (.square 3)
                                                          (.square 1)
                                                          (.branch .shortOrEqual
                                                            (.dead (.empty 4))
                                                            (.square 2)
                                                            (.square 1)))
                                                        (.square 1)))
                                                    (.square 1)
                                                    (.square 2))
                                                  (.square 1)))
                                              (.square 4))
                                            (.square 2)
                                            (.square 1)))
                                        (.square 1)))
                                    (.square 4)
                                    (.square 1)))
                                (.branch (.empty 1) (.dead (.clash 3 6 0 1)) (.square 8)
                                  (.square 1))) (.square 1)
                              (.square 2)) (.square 1)))
                        (.branch .shortOrEqual (.square 2)
                          (.branch (.empty 0)
                            (.branch (.empty 0) (.square 1)
                              (.branch .shortOrEqual (.square 2) (.square 1)
                                (.branch (.empty 0)
                                  (.branch (.empty 1) (.square 1)
                                    (.branch (.empty 2)
                                      (.branch .shortOrEqual (.square 1) (.square 2)
                                        (.branch (.empty 0)
                                          (.branch .shortOrEqual (.square 1)
                                            (.branch (.empty 3) (.square 4) (.square 1)
                                              (.branch (.empty 0)
                                                (.branch (.empty 1) (.square 1) (.square 3)
                                                  (.dead (.empty 6)))
                                                (.dead (.empty 5))
                                                (.square 1)))
                                            (.square 2))
                                          (.branch (.empty 0)
                                            (.branch (.empty 2) (.square 1)
                                              (.branch .shortOrEqual (.square 2) (.square 1)
                                                (.dead (.empty 4)))
                                              (.square 3))
                                            (.square 1)
                                            (.branch .shortOrEqual (.dead (.clash 4 13 2 0))
                                              (.square 2)
                                              (.square 1)))
                                          (.square 1)))
                                      (.square 1)
                                      (.square 3))
                                    (.branch .shortOrEqual (.square 2)
                                      (.branch (.empty 1) (.square 6) (.square 1)
                                        (.branch .shortOrEqual
                                          (.branch (.empty 6) (.square 1) (.dead (.empty 7))
                                            (.square 4))
                                          (.square 2)
                                          (.square 1)))
                                      (.square 1)))
                                  (.branch .shortOrEqual (.dead (.empty 3)) (.square 1)
                                    (.square 2)) (.square 1)))
                              (.branch (.empty 1) (.dead (.clash 3 6 0 1)) (.square 3)
                                (.square 1))) (.square 1)
                            (.square 4)) (.square 1))) (.square 2)
                      (.square 1))) (.square 1))) (.square 1) (.square 2))
            (.square 1))) (.square 2))
      (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
        (.branch .shortOrEqual
          (.branch (.empty 1) (.square 1)
            (.branch (.empty 0) (.dead (.empty 3)) (.square 1)
              (.branch (.empty 1) (.square 3)
                (.branch .shortOrEqual
                  (.branch (.empty 0) (.square 1)
                    (.branch .shortOrEqual (.square 2) (.square 1)
                      (.branch (.empty 0)
                        (.branch (.empty 1) (.square 1)
                          (.branch (.empty 2) (.dead (.empty 3)) (.square 1) (.square 3))
                          (.dead (.empty 5))) (.square 4) (.square 1)))
                    (.branch (.empty 0) (.dead (.clash 3 6 0 1))
                      (.branch (.empty 1) (.square 3) (.square 1)
                        (.branch .shortOrEqual (.dead (.empty 4)) (.square 2) (.square 1)))
                      (.square 1))) (.square 1) (.square 2)) (.square 1)))
            (.branch .shortOrEqual (.square 2)
              (.branch (.empty 0)
                (.branch (.empty 0) (.square 1)
                  (.branch .shortOrEqual (.square 2) (.square 1)
                    (.branch (.empty 0)
                      (.branch (.empty 1) (.square 1)
                        (.branch (.empty 2)
                          (.branch .shortOrEqual (.square 1) (.square 2)
                            (.branch (.empty 1)
                              (.branch .shortOrEqual (.square 1)
                                (.branch (.empty 0) (.square 4) (.square 1)
                                  (.branch (.empty 0)
                                    (.branch (.empty 1) (.square 1) (.square 3)
                                      (.dead (.empty 3)))
                                    (.dead (.clash 5 14 2 0))
                                    (.square 1))) (.square 2))
                              (.branch (.empty 0)
                                (.branch (.clash 1 2 0 1) (.square 1)
                                  (.branch .shortOrEqual (.square 2) (.square 1)
                                    (.dead (.clash 4 14 2 0)))
                                  (.square 3)) (.square 1)
                                (.dead (.empty 3))) (.square 1)))
                          (.square 1) (.square 3)) (.dead (.empty 3)))
                      (.dead (.empty 2)) (.square 1)))
                  (.dead (.clash 2 5 0 1))) (.square 1) (.square 4)) (.square 1)))
          (.square 2) (.square 1))) (.square 1)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem valid010 : check [0,1,0] cert010 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
def cert012 : Tree :=
  (.branch .shortOrEqual (.square 1)
    (.branch .shortOrEqual (.square 2) (.square 1)
      (.branch (.empty 0)
        (.branch (.empty 0) (.square 1) (.dead (.empty 2))
          (.branch .shortOrEqual (.square 2)
            (.branch (.empty 1)
              (.branch (.empty 0) (.square 1) (.dead (.empty 3))
                (.branch (.empty 1)
                  (.branch .shortOrEqual (.square 1)
                    (.branch (.empty 0)
                      (.branch .shortOrEqual (.square 1) (.square 2)
                        (.branch (.empty 3) (.square 4)
                          (.branch (.empty 1)
                            (.branch (.empty 2) (.square 1) (.dead (.empty 3)) (.square 3))
                            (.square 1) (.dead (.empty 5)))
                          (.square 1))) (.square 1)
                      (.branch (.empty 0)
                        (.branch (.empty 1) (.square 1) (.square 3)
                          (.branch .shortOrEqual (.square 2)
                            (.branch (.empty 1)
                              (.branch (.empty 2) (.square 1) (.dead (.empty 3)) (.square 8))
                              (.square 1)
                              (.branch .shortOrEqual
                                (.branch (.empty 0) (.square 1)
                                  (.branch (.empty 0)
                                    (.branch .shortOrEqual (.square 1) (.square 2)
                                      (.branch (.empty 1)
                                        (.branch .shortOrEqual (.square 1)
                                          (.branch (.empty 0) (.square 4) (.square 1)
                                            (.branch (.empty 0)
                                              (.branch (.empty 1) (.square 1) (.square 3)
                                                (.branch .shortOrEqual (.square 2)
                                                  (.branch (.empty 1)
                                                    (.branch (.empty 0) (.square 1)
                                                      (.dead (.clash 6 9 0 1))
                                                      (.branch (.empty 1)
                                                        (.branch .shortOrEqual (.square 1)
                                                          (.dead (.clash 4 8 0 0))
                                                          (.square 2))
                                                        (.square 3)
                                                        (.square 1)))
                                                    (.square 1)
                                                    (.dead (.clash 5 8 0 1)))
                                                  (.square 1)))
                                              (.dead (.clash 5 13 0 0))
                                              (.square 1)))
                                          (.square 2))
                                        (.branch (.empty 1)
                                          (.branch (.empty 2) (.square 1)
                                            (.branch .shortOrEqual (.square 2) (.square 1)
                                              (.branch (.clash 0 1 0 0)
                                                (.branch (.empty 0) (.square 1)
                                                  (.branch (.empty 1)
                                                    (.branch .shortOrEqual (.square 1)
                                                      (.square 2)
                                                      (.branch (.empty 1)
                                                        (.branch .shortOrEqual (.square 1)
                                                          (.branch (.empty 0) (.square 4)
                                                            (.square 1)
                                                            (.branch (.empty 0)
                                                              (.branch (.empty 1)
                                                                (.square 1)
                                                                (.square 3)
                                                                (.branch .shortOrEqual
                                                                  (.square 2)
                                                                  (.branch (.empty 1)
                                                                    (.dead (.clash 5 11 0 1))
                                                                    (.square 1)
                                                                    (.branch .shortOrEqual
                                                                      (.branch (.empty 0)
                                                                        (.square 1)
                                                                        (.branch (.empty 0)
                                                                          (.dead (.clash 5 8 0 0))
                                                                          (.square 1)
                                                                          (.dead (.clash 8 14 0 1)))
                                                                        (.square 4))
                                                                      (.square 2)
                                                                      (.square 1)))
                                                                  (.square 1)))
                                                              (.dead (.clash 8 21 0 0))
                                                              (.square 1)))
                                                          (.square 2))
                                                        (.dead (.clash 5 18 0 0))
                                                        (.square 1)))
                                                    (.square 1)
                                                    (.square 3))
                                                  (.branch .shortOrEqual (.square 2)
                                                    (.dead (.clash 4 16 2 1))
                                                    (.square 1)))
                                                (.branch .shortOrEqual
                                                  (.branch (.empty 0) (.square 1)
                                                    (.square 4)
                                                    (.branch (.empty 1)
                                                      (.dead (.clash 5 17 0 0))
                                                      (.branch (.empty 1) (.square 3)
                                                        (.square 1)
                                                        (.dead (.clash 6 18 0 0)))
                                                      (.square 1)))
                                                  (.square 1)
                                                  (.square 2))
                                                (.square 1)))
                                            (.square 3))
                                          (.square 1)
                                          (.branch .shortOrEqual
                                            (.branch (.empty 1) (.square 1) (.square 6)
                                              (.branch .shortOrEqual (.square 2)
                                                (.branch (.empty 6) (.dead (.empty 7))
                                                  (.square 1)
                                                  (.square 4))
                                                (.square 1)))
                                            (.square 2)
                                            (.square 1)))
                                        (.square 1)))
                                    (.square 1)
                                    (.branch (.empty 2) (.square 3) (.dead (.empty 3))
                                      (.square 1)))
                                  (.square 4)) (.square 2)
                                (.square 1))) (.square 1)))
                        (.dead (.empty 3)) (.square 1))) (.square 2))
                  (.square 3) (.square 1))) (.square 1) (.dead (.clash 2 5 0 0)))
            (.square 1))) (.dead (.empty 2)) (.square 1)))
    (.branch .shortOrEqual
      (.branch .shortOrEqual (.square 1)
        (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
          (.branch (.empty 0)
            (.branch (.empty 1) (.square 1) (.square 3)
              (.branch .shortOrEqual (.square 2)
                (.branch (.empty 1)
                  (.branch (.empty 1) (.square 1) (.dead (.empty 3))
                    (.branch (.empty 2)
                      (.branch .shortOrEqual (.square 1) (.dead (.empty 4)) (.square 2))
                      (.square 3) (.square 1))) (.square 1)
                  (.branch .shortOrEqual
                    (.branch (.empty 0) (.square 1)
                      (.branch (.empty 0) (.dead (.clash 5 8 0 0)) (.square 1)
                        (.branch (.empty 2) (.square 3) (.dead (.empty 3)) (.square 1)))
                      (.square 4)) (.square 2) (.square 1))) (.square 1)))
            (.dead (.empty 3)) (.square 1))) (.square 2))
      (.branch (.empty 1) (.square 3) (.square 1)
        (.branch .shortOrEqual
          (.branch (.empty 0) (.square 1)
            (.branch (.empty 0) (.dead (.empty 3)) (.square 1)
              (.branch (.empty 2) (.square 3)
                (.branch .shortOrEqual (.dead (.empty 4)) (.square 1) (.square 2))
                (.square 1))) (.dead (.empty 2))) (.square 2) (.square 1))) (.square 1)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem valid012 : check [0,1,2] cert012 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
def cert013 : Tree :=
  (.branch .shortOrEqual (.square 1)
    (.branch .shortOrEqual (.square 2) (.square 1)
      (.branch (.empty 0) (.dead (.empty 2)) (.dead (.empty 2)) (.square 1)))
    (.branch .shortOrEqual
      (.branch .shortOrEqual (.square 1)
        (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
          (.branch (.empty 0) (.dead (.empty 2)) (.dead (.empty 3)) (.square 1)))
        (.square 2))
      (.branch (.empty 0) (.dead (.empty 2)) (.square 1)
        (.branch .shortOrEqual
          (.branch (.empty 0) (.square 1)
            (.branch (.empty 0) (.dead (.empty 3)) (.square 1)
              (.branch (.empty 1) (.square 3)
                (.branch .shortOrEqual (.dead (.empty 4)) (.square 1) (.square 2))
                (.square 1))) (.dead (.empty 2))) (.square 2) (.square 1))) (.square 1)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem valid013 : check [0,1,3] cert013 = true := by
  decide +kernel

theorem finish (bad : Bad v a b) (x : v (b-1) = 0) (y : v b = 1)
    (last : v (b+1) = 0 ∨ v (b+1) = 2 ∨ v (b+1) = 3) : False := by
  have wide := bad.wide
  have fit : Fits v (b-1) b [0,1,v (b+1)] := by
    constructor
    · simp only [List.length_cons,List.length_nil]
      omega
    · intro i hi
      change i < 3 at hi
      interval_cases i
      · exact x.symm
      · change 1 = v (b-1+1)
        rw [show b-1+1 = b by omega,y]
      · change v (b+1) = v (b-1+2)
        rw [show b-1+2 = b+1 by omega]
  rcases last with h|h|h
  · rw [h] at fit
    exact check_sound bad fit (by omega) (by omega) valid010
  · rw [h] at fit
    exact check_sound bad fit (by omega) (by omega) valid012
  · rw [h] at fit
    exact check_sound bad fit (by omega) (by omega) valid013

end TernarySuffix

open TernarySuffix

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R3_H2_R1.H1 := by
  intro w a b z sf ha wide hb mark absent C active two
  change ∀ i, a < i → i+3 ≤ b → 0 < (charges w b i).card at active
  change (charges w b a).card = 2 at two
  by_contra ne
  have diff (i : ℕ) (hi : i+2 ≤ w.length) : symb w i ≠ symb w (i+1) := by
    intro eq
    apply adjacent_diff sf i hi
    rw [present (by omega : i < w.length),present (by omega : i+1 < w.length),eq]
  have nz (i : ℕ) (ai : a ≤ i) (ib : i ≤ b) : symb w i ≠ z := by
    intro eq
    exact absent i ai ib ((present (by omega : i < w.length)).trans (congrArg some eq))
  let x := symb w (b-1)
  let y := symb w b
  have xy : x ≠ y := by
    have h := diff (b-1) (by omega)
    rwa [show b-1+1 = b by omega] at h
  have xz : x ≠ z := nz _ (by omega) (by omega)
  have yz : y ≠ z := nz _ (by omega) le_rfl
  have small (c : Fin 4) (hc : c ≠ z) : label x y z c < 3 := by
    unfold label
    split_ifs <;> omega
  have bad := counterexample sf ha wide hb mark absent active two ne
    (label_injective xy xz yz) small
  apply finish bad
  · change label x y z x = 0
    simp [label]
  · change label x y z y = 1
    simp [label,Ne.symm xy]
  · have hy : symb w (b+1) ≠ y := (diff b hb).symm
    simp only [label,if_neg hy]
    split_ifs <;> simp
