import OMAReductions.R_srs_aaa_babb_R1_H2_R1

-- Reduction srs-aaa-babb.R1.H2.R1.H1.R1 of step srs-aaa-babb.R1.H2.R1.H1
-- Credit: @sturdy4days

namespace OMA.R_srs_aaa_babb_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368981
-- The parent cut grammar is due to @Valdemar1703, after @Qwert-ly.
open List

/- A finite presentation for the cut step of @Valdemar1703.
Use 1,2,3 as names for b,c,z respectively. Put X = zbb.
Start at the empty word, with rotation and the nine replacements below.
The predicate reach n w is the least closure, counting replacements
only. A, B and C list six possible predecessors of XXX, the longest
of length twenty. Each hypothesis rules out one class as the end
of a shortest path to their union. In each case the shorter path
can end in any class and need not follow the given path. -/

/-- A word in A can produce a rotation of XXX by consuming its c letters. -/
def H1 : Prop :=
  let R : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([2],[1,2,2,1,3]),
     ([3,1],[1,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([2,3,2,2,1],[1,3]),
     ([1,3,2,2,1],[2]),
     ([3,1,3,1,1,3,1,1,1,2,2,1],[1])]
  let A : List (List ℕ) := [[2,3,2,2,1,1,1,3,1,1,3,1],[3,1,3,1,1,3,1,1,1,2,2,1,1,3,1,1,3,1,1,3],[3,1,3,1,1,3,1,1,1,2,2,1,3,1,1,3,1,1,3,1]]
  let B : List (List ℕ) := [[3,3,1,1,3,1,1,1,1,1,3,1,1,3,1]]
  let C : List (List ℕ) := [[3,1,1,3,1,1,3,1,1,1,1,3,1,1,3,1,1,3],[3,1,1,3,1,1,3,1,1,1,3,1,1,3,1,1,3,1]]
  let reach := fun (n : ℕ) (w : List ℕ) =>
    ∀ Q : ℕ → List ℕ → Prop, Q 0 [] →
      (∀ k x y, Q k (x++y) → Q k (y++x)) →
      (∀ k p, p ∈ R → ∀ x y, Q k (x++p.1++y) → Q (k+1) (x++p.2++y)) →
      Q n w
  ∀ n w, w ∈ A → reach n w → ∃ m < n, ∃ t ∈ A++B++C, reach m t

/-- The word in B can produce a rotation of XXX by replacing zXXb by bz. -/
def H2 : Prop :=
  let R : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([2],[1,2,2,1,3]),
     ([3,1],[1,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([2,3,2,2,1],[1,3]),
     ([1,3,2,2,1],[2]),
     ([3,1,3,1,1,3,1,1,1,2,2,1],[1])]
  let A : List (List ℕ) := [[2,3,2,2,1,1,1,3,1,1,3,1],[3,1,3,1,1,3,1,1,1,2,2,1,1,3,1,1,3,1,1,3],[3,1,3,1,1,3,1,1,1,2,2,1,3,1,1,3,1,1,3,1]]
  let B : List (List ℕ) := [[3,3,1,1,3,1,1,1,1,1,3,1,1,3,1]]
  let C : List (List ℕ) := [[3,1,1,3,1,1,3,1,1,1,1,3,1,1,3,1,1,3],[3,1,1,3,1,1,3,1,1,1,3,1,1,3,1,1,3,1]]
  let reach := fun (n : ℕ) (w : List ℕ) =>
    ∀ Q : ℕ → List ℕ → Prop, Q 0 [] →
      (∀ k x y, Q k (x++y) → Q k (y++x)) →
      (∀ k p, p ∈ R → ∀ x y, Q k (x++p.1++y) → Q (k+1) (x++p.2++y)) →
      Q n w
  ∀ n w, w ∈ B → reach n w → ∃ m < n, ∃ t ∈ A++B++C, reach m t

/-- A word in C can produce a rotation of XXX by a misaligned cube erasure. -/
def H3 : Prop :=
  let R : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([2],[1,2,2,1,3]),
     ([3,1],[1,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([2,3,2,2,1],[1,3]),
     ([1,3,2,2,1],[2]),
     ([3,1,3,1,1,3,1,1,1,2,2,1],[1])]
  let A : List (List ℕ) := [[2,3,2,2,1,1,1,3,1,1,3,1],[3,1,3,1,1,3,1,1,1,2,2,1,1,3,1,1,3,1,1,3],[3,1,3,1,1,3,1,1,1,2,2,1,3,1,1,3,1,1,3,1]]
  let B : List (List ℕ) := [[3,3,1,1,3,1,1,1,1,1,3,1,1,3,1]]
  let C : List (List ℕ) := [[3,1,1,3,1,1,3,1,1,1,1,3,1,1,3,1,1,3],[3,1,1,3,1,1,3,1,1,1,3,1,1,3,1,1,3,1]]
  let reach := fun (n : ℕ) (w : List ℕ) =>
    ∀ Q : ℕ → List ℕ → Prop, Q 0 [] →
      (∀ k x y, Q k (x++y) → Q k (y++x)) →
      (∀ k p, p ∈ R → ∀ x y, Q k (x++p.1++y) → Q (k+1) (x++p.2++y)) →
      Q n w
  ∀ n w, w ∈ C → reach n w → ∃ m < n, ∃ t ∈ A++B++C, reach m t

/-- Moving the origin does not break a periodic run. -/
lemma splice (p u v : List ℕ) (e : p ++ u = v ++ p) (n : ℕ) :
    p ++ (replicate n u).flatten = (replicate n v).flatten ++ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ,replicate_succ,flatten_cons,flatten_cons,← append_assoc,e,
        append_assoc,ih,append_assoc]

lemma shift (V : List (List ℕ)) (positive : [] ∉ V)
    (rot : ∀ i x, i::x ∈ V → x++[i] ∈ V) (x y : List ℕ)
    (h : ∃ s ∈ V, ∃ n, x++y = s ++ (replicate n s).flatten) :
    ∃ s ∈ V, ∃ n, y++x = s ++ (replicate n s).flatten := by
  induction x generalizing y with
  | nil => simpa using h
  | cons i x ih =>
    obtain ⟨s,k,n,e⟩ := h
    cases s with
    | nil => exact (positive k).elim
    | cons j s =>
      rw [cons_append,cons_append,cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have step : ∃ t ∈ V, ∃ n, x++(y++[i]) = t ++ (replicate n t).flatten := by
        refine ⟨_,rot _ _ k,n,?_⟩
        rw [← append_assoc,e,append_assoc,append_assoc]
        have move := splice [i] (s++[i]) (i::s) (by simp) n
        rw [move]
      simpa only [append_assoc,singleton_append] using ih _ step

lemma clean {Q : List ℕ → Prop} {g : List ℕ}
    (erase : ∀ x y : List ℕ, Q (x++g++y) → Q (x++[]++y)) (x y : List ℕ)
    (n : ℕ) (h : Q (x ++ (replicate n g).flatten ++ y)) : Q (x++y) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [replicate_succ,flatten_cons,← append_assoc x g,append_assoc (x++g)] at h
    apply ih
    simpa only [append_nil,append_assoc] using erase x _ h

/-- For every rotation of the nine-letter terminal word, enumerate the
possible final replacements. The offset aligns the surplus periods. -/
lemma protect (R : List (List ℕ × List ℕ)) (V F : List (List ℕ)) (g : List ℕ)
    (pos : [] ∉ V) (rot : ∀ i x, i::x ∈ V → x++[i] ∈ V)
    (erase : (g,[]) ∈ R) (cases_ok :
      ∀ p ∈ R, ∀ s ∈ V, p.2.length ≤ s.length ∧
        (p.2 = s.take p.2.length →
        (p.1 = g ∧ p.2 = [] ∧ s = g) ∨
        ∃ k ∈ [0,1,2], let t := s.drop p.2.length
                        let u := t.take k
                        let v := t.drop k
                        s = p.2 ++ u ++ v ∧ v ++ s = g ++ v ∧ p.1 ++ u ++ v ∈ F))
    (Q : List ℕ → Prop)
    (turn : ∀ x y, Q (x++y) → Q (y++x))
    (sub : ∀ p ∈ R, ∀ x y, Q (x++p.1++y) → Q (x++p.2++y))
    (avoid : ∀ w ∈ F, ¬Q w) :
    let P := fun w => Q w ∧ ¬∃ s ∈ V, ∃ n, w = s ++ (replicate n s).flatten
    (∀ x y, P (x++y) → P (y++x)) ∧
    (∀ p ∈ R, ∀ x y, P (x++p.1++y) → P (x++p.2++y)) := by
  intro P
  have rotate : ∀ x y, P (x++y) → P (y++x) :=
    fun x y h => ⟨turn x y h.1,fun b => h.2 (shift V pos rot y x b)⟩
  refine ⟨rotate,?_⟩
  rintro ⟨a,b⟩ hit x y h
  refine ⟨sub _ hit x y h.1,?_⟩
  change P (x++a++y) at h
  simp only [append_assoc] at h ⊢
  intro bad
  obtain ⟨s,hs,n,j⟩ := shift V pos rot _ _ bad
  obtain ⟨k,z⟩ := cases_ok _ hit s hs
  change b.length ≤ s.length at k
  change (b++y)++x = s ++ (replicate n s).flatten at j
  rw [append_assoc] at j
  have pref : b = s.take b.length := by
    have l := congrArg (List.take b.length) j
    simpa only [take_left,take_append_of_le_length k] using l
  have pre := rotate x (a++y) h
  rw [append_assoc] at pre
  rcases z pref with mainhit|hit'
  · change a = g ∧ b = [] ∧ s = g at mainhit
    obtain ⟨rfl,rfl,rfl⟩ := mainhit
    rw [nil_append] at j
    exact pre.2 ⟨_,hs,n+1,by rw [j,replicate_succ,flatten_cons]⟩
  · obtain ⟨k',_,hit'⟩ := hit'
    let u := (s.drop b.length).take k'
    let v := (s.drop b.length).drop k'
    obtain ⟨first,middle,last⟩ : s = b ++ u ++ v ∧ v ++ s = g ++ v ∧ a ++ u ++ v ∈ F := hit'
    conv_rhs at j => lhs; rw [first]
    rw [append_assoc,append_assoc b] at j
    have rest := append_cancel_left j
    have q := pre.1
    rw [rest,splice v s g middle n] at q
    exact avoid _ last (clean (sub _ erase) (a++u) v n (by simpa only [append_assoc] using q))

lemma seam (u : List ℕ) (n m : ℕ) :
    (replicate (n+m) u).flatten = (replicate n u).flatten ++ (replicate m u).flatten := by
  rw [replicate_add,flatten_append]

lemma cube (u : List ℕ) (n : ℕ) :
    let w := (replicate n u).flatten
    w++w++w = (replicate n (u++u++u)).flatten := by
  intro w
  have t (k : ℕ) : (replicate (k*3) u).flatten = (replicate k (u++u++u)).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm,seam,ih,replicate_succ]
      simp [replicate_succ]
  rw [← t, show n*3 = n+n+n by omega,seam,seam]

lemma uncube (R : List (List ℕ × List ℕ)) (X : List ℕ) (Q : List ℕ → Prop)
    (start : Q []) (add : ([],[2,2,2]) ∈ R)
    (turn : ∀ x y, Q (x++y) → Q (y++x))
    (sub : ∀ p ∈ R, ∀ x y, Q (x++p.1++y) → Q (x++p.2++y))
    (avoid : ∀ n, ¬Q ((X++X++X) ++ (replicate n (X++X++X)).flatten)) :
    ∃ P : List ℕ → Prop,
      (∀ n, P (replicate n 2)) ∧
      (∀ n, 0 < n → ¬P (replicate n X).flatten) ∧
      (∀ x y, P (x++y) → P (y++x)) ∧
      (∀ p ∈ R, ∀ x y, P (x++p.1++y) → P (x++p.2++y)) := by
  refine ⟨fun t => Q (t++t++t),?_,?_,?_,?_⟩
  · intro n
    have fill : Q (replicate (3*n) 2) := by
      induction n with
      | zero => exact start
      | succ n ih =>
        rw [show 3*(n+1) = 3+3*n by omega,replicate_add]
        exact sub _ add [] _ ih
    rw [show 3*n=n+n+n by omega,replicate_add,replicate_add] at fill
    exact fill
  · intro n hn h
    change Q ((replicate n X).flatten ++ (replicate n X).flatten ++ (replicate n X).flatten) at h
    rw [cube X n] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [replicate_succ,flatten_cons] at h
      exact avoid _ h
  · intro x y h
    have k := turn x (y++x++y++x++y) (by simpa only [append_assoc] using h)
    simpa only [append_assoc] using k
  · rintro ⟨a,b⟩ ok x y h
    have step : ∀ u v, Q (u++a++v) → Q (u++b++v) := sub _ ok
    have p := step x (y++x++a++y++x++a++y) (by simpa only [append_assoc] using h)
    have q := step (x++b++y++x) (y++x++a++y) (by simpa only [append_assoc] using p)
    have t := step (x++b++y++x++b++y++x) y (by simpa only [append_assoc] using q)
    simpa only [append_assoc] using t

/-- A block consumes z twos and a digit e. The transducer starts at
height d on the input and height d−1 on the output. Reduce large z
and r by the two rules for triples. -/
lemma handle (P : List ℕ → Prop) (enc : ℕ → List ℕ → List ℕ) (code : ℕ → ℕ → List ℕ)
    (out : ∀ d i w, enc d (i::w) = code d i ++ enc (2-i) w)
    (erase : ∀ x y, P (x++code 0 2++code 0 2++code 0 2++y) → P (x++y))
    (pad : ∀ x y, P (x++y) → P (x++code 2 0++code 2 0++code 2 0++y))
    (small : ∀ d e z r : ℕ, 1 ≤ d → d ≤ 2 → e < 2 → z ≤ 3 → r ≤ 3 →
      (z+r)%3=e → ∀ x y, P (x++enc d (replicate z 2 ++ [e])++y) →
        P (x++enc (d-1) (replicate r 0 ++ [e+1])++y))
    (d e z r : ℕ) (hd : 1 ≤ d) (h2 : d ≤ 2) (he : e < 2) (hr : (z+r)%3=e) :
    ∀ x y, P (x++enc d (replicate z 2 ++ [e])++y) →
        P (x++enc (d-1) (replicate r 0 ++ [e+1])++y) := by
  induction z using Nat.strong_induction_on with
  | h z iz =>
    by_cases big : 4 ≤ z
    · obtain ⟨k,hk⟩ : ∃ k, z=k+4 := ⟨z-4,by omega⟩
      subst z
      intro x y p
      apply iz (k+1) (by omega) (by omega) x y
      have q := erase (x++code d 2) (enc 0 (replicate k 2 ++ [e]) ++ y) (by
        simpa only [replicate_succ,cons_append,out,show 2-2=0 by rfl,append_assoc] using p)
      simpa only [replicate_succ,cons_append,out,show 2-2=0 by rfl,append_assoc] using q
    clear iz
    induction r using Nat.strong_induction_on with
    | h r ir =>
      by_cases bigr : 4 ≤ r
      · obtain ⟨k,hk⟩ : ∃ k, r=k+4 := ⟨r-4,by omega⟩
        subst r
        intro x y p
        have a := ir (k+1) (by omega) (by omega) x y p
        have b := pad (x++code (d-1) 0) (enc 2 (replicate k 0 ++ [e+1]) ++ y) (by
          simpa only [replicate_succ,cons_append,out,Nat.sub_zero,append_assoc] using a)
        simpa only [replicate_succ,cons_append,out,Nat.sub_zero,append_assoc] using b
      exact small d e z r hd h2 he (by omega) (by omega) hr

/-- Link the finite alphabet to the original cyclic ternary grammar.
At a cut the state is two minus the last digit. Across a marker
the input state resets to 2−e and the output state to 1−e. -/
lemma decode (P : List ℕ → Prop) (enc : ℕ → List ℕ → List ℕ) (code : ℕ → ℕ → List ℕ)
    (nil : ∀ d, enc d [] = [])
    (out : ∀ d i w, enc d (i::w) = code d i ++ enc (2-i) w)
    (seed : ∀ n, P (replicate n (code 1 1)).flatten)
    (endp : ∀ n, 0 < n → ¬P (replicate n (code 0 2)).flatten)
    (turn : ∀ x y, P (x++y) → P (y++x))
    (block : ∀ d e z r : ℕ, 1 ≤ d → d ≤ 2 → e < 2 → (z+r)%3=e →
      ∀ x y, P (x++enc d (replicate z 2 ++ [e])++y) →
        P (x++enc (d-1) (replicate r 0 ++ [e+1])++y)) :
    ∃ B : List ℕ → Prop,
    (∀ n : ℕ, 0 < n → B (replicate n 1)) ∧
    (∀ u v, B (u ++ v) → B (v ++ u)) ∧
    (∀ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) →
      B (q.flatMap (fun b => replicate b.1 2 ++ [b.2.2])) →
      B (q.flatMap (fun b => replicate b.2.1 0 ++ [b.2.2+1]))) ∧
    ∀ n : ℕ, 0 < n → ¬B (replicate n 2) := by
  let close (d : ℕ) (w : List ℕ) := w.foldl (fun _ i => 2-i) d
  have cat (d : ℕ) (u v : List ℕ) : close d (u++v) = close (close d u) v := by
    simp [close]
  have merge (d : ℕ) (u v : List ℕ) :
      enc d (u++v) = enc d u ++ enc (close d u) v := by
    induction u generalizing d with
    | nil => simp [nil,close]
    | cons i u ih => simp only [cons_append,out,ih,close,foldl_cons,append_assoc]
  have lim (d : ℕ) (hd : d ≤ 2) (w : List ℕ) : close d w ≤ 2 := by
    induction w generalizing d with
    | nil => exact hd
    | cons i u ih => exact ih (2-i) (by omega)
  have last (x a n b : ℕ) : close x (replicate n a ++ [b]) = 2-b := by
    rw [cat]
    rfl
  have constant (a n : ℕ) : close (2-a) (replicate n a) = 2-a ∧
      enc (2-a) (replicate n a) = (replicate n (code (2-a) a)).flatten := by
    induction n with
    | zero => exact ⟨rfl,nil _⟩
    | succ n ih =>
      rw [replicate_succ,replicate_succ,out,flatten_cons,ih.2]
      exact ⟨ih.1,rfl⟩
  let read (q : List (ℕ × ℕ × ℕ)) := q.flatMap fun b => replicate b.1 2 ++ [b.2.2]
  let write (q : List (ℕ × ℕ × ℕ)) := q.flatMap fun b => replicate b.2.1 0 ++ [b.2.2+1]
  let valid (q : List (ℕ × ℕ × ℕ)) := ∀ b ∈ q, b.2.2 < 2 ∧ (b.1+b.2.1)%3=b.2.2
  have row (q : List (ℕ × ℕ × ℕ)) (ok : valid q) (d : ℕ) (d1 : 1 ≤ d) (d2 : d ≤ 2) :
      (∀ x y, P (x++enc d (read q)++y) → P (x++enc (d-1) (write q)++y)) ∧
      close (d-1) (write q) = close d (read q) - 1 := by
    induction q generalizing d with
    | nil => exact ⟨by simp [read,write,nil],rfl⟩
    | cons b q ih =>
      obtain ⟨z,r,e⟩ := b
      obtain ⟨he,hc⟩ : e < 2 ∧ (z+r)%3=e := ok (z,r,e) (by simp)
      have tail : valid q := fun a ha => ok a (mem_cons_of_mem _ ha)
      have smaller := ih tail (2-e) (by omega) (by omega)
      change (∀ x y, P (x++enc d ((replicate z 2 ++ [e]) ++ read q)++y) →
        P (x++enc (d-1) ((replicate r 0 ++ [e+1]) ++ write q)++y)) ∧
        close (d-1) ((replicate r 0 ++ [e+1]) ++ write q) =
        close d ((replicate z 2 ++ [e]) ++ read q) - 1
      rw [merge _ _ (read q),merge _ _ (write q),cat _ _ (write q),cat _ _ (read q),
          last,last,show 2-(e+1)=2-e-1 by omega]
      refine ⟨?_,smaller.2⟩
      intro x y h
      have t := block d e z r d1 d2 he hc x (enc (2-e) (read q)++y)
        (by simpa only [append_assoc] using h)
      have t' := smaller.1 (x++enc (d-1) (replicate r 0 ++ [e+1])) y
        (by simpa only [append_assoc] using t)
      simpa only [append_assoc] using t'

  have first (q : List (ℕ × ℕ × ℕ)) (hne : q ≠ []) (ok : valid q) (d : ℕ) :
      1 ≤ close d (read q) := by
    induction q generalizing d with
    | nil => contradiction
    | cons b q ih =>
      obtain ⟨hb,_⟩ := ok b (by simp)
      change 1 ≤ close d ((replicate b.1 2 ++ [b.2.2]) ++ read q)
      rw [cat,last]
      by_cases t : q = []
      · rw [t]
        change 1 ≤ 2-b.2.2
        omega
      exact ih t (fun a ha => ok a (mem_cons_of_mem _ ha)) _
  refine ⟨fun w => ∃ d, d ≤ 2 ∧ close d w = d ∧ P (enc d w),?_,?_,?_,?_⟩
  · intro n _
    refine ⟨1,by decide,(constant 1 n).1,?_⟩
    exact (constant 1 n).2.symm ▸ seed n
  · rintro u v ⟨d,k,e,p⟩
    rw [cat] at e
    rw [merge] at p
    refine ⟨close d u,lim d k u,?_,?_⟩
    · rw [cat,e]
    · rw [merge,e]
      exact turn _ _ p
  · intro q ok a
    by_cases hne : q = []
    · subst q
      exact a
    obtain ⟨d,k,e,p⟩ := a
    change close d (read q) = d at e
    have d1 := first q hne ok d
    rw [e] at d1
    obtain ⟨update,ds⟩ := row q ok d d1 k
    exact ⟨d-1,by omega,ds.trans (congrArg (· - 1) e),
      by simpa using update [] [] (by simpa using p)⟩
  · rintro n hn ⟨d,_,e,p⟩
    have z : 2-2=d := by
      cases n with
      | zero => omega
      | succ n =>
        rw [replicate_succ] at e
        exact (constant 2 n).1.symm.trans e
    rw [← z,(constant 2 n).2] at p
    exact endp n hn p

/- The four letters a,b,c,z have codes 0,1,2,3. The two available
kinds of block boundaries have state 1 or 2. At a digit 0 or 1 encode
the sum of state and digit by a,b,c,bz. A 2 has code z followed by
two minus the state copies of b. -/
set_option maxHeartbeats 1600000 in
lemma build (P : List ℕ → Prop) (seed : ∀ n, P (replicate n 2))
    (endp : ∀ n, 0 < n → ¬P (replicate n [3,1,1]).flatten)
    (turn : ∀ x y, P (x++y) → P (y++x))
    (sub : ∀ p ∈ ([([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([1],[0,2,2,1,3]),
     ([2],[1,2,2,1,3]),
     ([2],[0,3]),
     ([3,0],[1,2,1,3]),
     ([3,1,0],[0,2,1,3]),
     ([3,3,1,1,0],[1,1,3]),
     ([3,1,3,1,1,0],[0,1,3]),
     ([3,3,1,1,3,1,1,0],[2]),
     ([3,1,3,1,1,3,1,1,0],[1]),
     ([3,1],[1,2,2,3]),
     ([3,1,1],[0,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,1,3,1,1,1],[0,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([3,1,3,1,1,3,1,1,1],[0,3])] : List (List ℕ × List ℕ)),
      ∀ x y, P (x++p.1++y) → P (x++p.2++y)) :
    ∃ B : List ℕ → Prop,
    (∀ n : ℕ, 0 < n → B (replicate n 1)) ∧
    (∀ u v, B (u ++ v) → B (v ++ u)) ∧
    (∀ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) →
      B (q.flatMap (fun b => replicate b.1 2 ++ [b.2.2])) →
      B (q.flatMap (fun b => replicate b.2.1 0 ++ [b.2.2+1]))) ∧
    ∀ n : ℕ, 0 < n → ¬B (replicate n 2) := by
  let R : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([1],[0,2,2,1,3]),
     ([2],[1,2,2,1,3]),
     ([2],[0,3]),
     ([3,0],[1,2,1,3]),
     ([3,1,0],[0,2,1,3]),
     ([3,3,1,1,0],[1,1,3]),
     ([3,1,3,1,1,0],[0,1,3]),
     ([3,3,1,1,3,1,1,0],[2]),
     ([3,1,3,1,1,3,1,1,0],[1]),
     ([3,1],[1,2,2,3]),
     ([3,1,1],[0,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,1,3,1,1,1],[0,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([3,1,3,1,1,3,1,1,1],[0,3])]
  let code (d i : ℕ) : List ℕ :=
    if i=2 then 3 :: replicate (2-d) 1 else if d+i=3 then [1,3] else [d+i]
  let enc (d : ℕ) (w : List ℕ) :=
    ((d :: w.map (fun i => 2-i)).zip w).flatMap (fun p => code p.1 p.2)
  have out : ∀ d i w, enc d (i::w) = code d i ++ enc (2-i) w := by
    intro d i w
    rfl
  apply decode P enc code (fun _ => rfl) out _ endp turn
  · apply handle P enc code out
    · intro x y p
      have t : (x ++ code 0 2 ++ code 0 2 ++ code 0 2 ++ y) =
          x ++ [3,1,1,3,1,1,3,1,1] ++ y := by
        rw [append_assoc x,append_assoc x]
        rfl
      rw [t] at p
      simpa only [append_nil] using
        sub ([3,1,1,3,1,1,3,1,1],[]) (by decide) x y p
    · intro x y p
      have t := sub ([],[2,2,2]) (by decide) x y (by simpa using p)
      rw [append_assoc x,append_assoc x]
      exact t
    · have table : ∀ d : Fin 3, ∀ e : Fin 2, ∀ z r : Fin 4, 1 ≤ d.val →
          (z.val+r.val)%3=e.val →
          let f := enc d.val (replicate z.val 2 ++ [e.val])
          let g := enc (d.val-1) (replicate r.val 0 ++ [e.val+1])
          f=g ∨ (f,g) ∈ R ∨ ((f,enc d.val [0]) ∈ R ∧ (enc d.val [0],g) ∈ R) := by
        dsimp only [R,enc,code]
        decide +kernel
      intro d e z r hd h2 he hz hr hm x y h
      rcases table ⟨d,by omega⟩ ⟨e,he⟩ ⟨z,by omega⟩ ⟨r,by omega⟩ hd hm with a|a|⟨a,b⟩
      · exact (congrArg (fun w => P (x++w++y)) a).mp h
      · exact sub _ a x y h
      · exact sub _ b x y (sub _ a x y h)
  · intro n
    have t : (replicate n (code 1 1)).flatten = replicate n 2 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [replicate_succ,flatten_cons,ih,replicate_succ]; rfl
    rw [t]
    exact seed n

/- Replace 0 by 1221 and fix all other letters. Each of the seventeen
replacements expands into one, two or three of the nine short rules. -/
set_option maxHeartbeats 1200000 in
lemma expand (Q : List ℕ → Prop)
    (start : Q []) (rot : ∀ x y, Q (x++y) → Q (y++x))
    (sub : ∀ p : List ℕ × List ℕ, p ∈
      [([],[2,2,2]),
       ([3,1,1,3,1,1,3,1,1],[]),
       ([2],[1,2,2,1,3]),
       ([3,1],[1,2,2,3]),
       ([3,3,1,1,1],[1,2,3]),
       ([3,3,1,1,3,1,1,1],[1,3]),
       ([2,3,2,2,1],[1,3]),
       ([1,3,2,2,1],[2]),
       ([3,1,3,1,1,3,1,1,1,2,2,1],[1])] →
      ∀ x y, Q (x++p.1++y) → Q (x++p.2++y))
    (avoid : ¬Q [3,1,1,3,1,1,3,1,1]) :
    ∃ S : List ℕ → Prop, S [] ∧
      (∀ x y, S (x++y) → S (y++x)) ∧
      (∀ p : List ℕ × List ℕ, p ∈
      [([],[2,2,2]),
       ([3,1,1,3,1,1,3,1,1],[]),
       ([1],[0,2,2,1,3]),
       ([2],[1,2,2,1,3]),
       ([2],[0,3]),
       ([3,0],[1,2,1,3]),
       ([3,1,0],[0,2,1,3]),
       ([3,3,1,1,0],[1,1,3]),
       ([3,1,3,1,1,0],[0,1,3]),
       ([3,3,1,1,3,1,1,0],[2]),
       ([3,1,3,1,1,3,1,1,0],[1]),
       ([3,1],[1,2,2,3]),
       ([3,1,1],[0,2,2,3]),
       ([3,3,1,1,1],[1,2,3]),
       ([3,1,3,1,1,1],[0,2,3]),
       ([3,3,1,1,3,1,1,1],[1,3]),
       ([3,1,3,1,1,3,1,1,1],[0,3])] →
      ∀ x y, S (x++p.1++y) → S (x++p.2++y)) ∧
      ¬S [3,1,1,3,1,1,3,1,1] := by
  let enc : ℕ → List ℕ := fun n => if n=0 then [1,2,2,1] else [n]
  let step := fun u v : List ℕ => ∀ x y : List ℕ, Q (x++u++y) → Q (x++v++y)
  have nest {u v : List ℕ} (h : step u v) (l r : List ℕ) :
      step (l ++ u ++ r) (l ++ v ++ r) := by
    intro x y hq
    simpa only [append_assoc] using h (x++l) (r++y) (by simpa only [append_assoc] using hq)
  have chain {u v w : List ℕ} (h : step u v) (g : step v w) : step u w :=
    fun x y p => g x y (h x y p)
  have r0 : step [] [2,2,2] := sub ([],[2,2,2]) (by decide +kernel)
  have r1 : step [3,1,1,3,1,1,3,1,1] [] := sub ([3,1,1,3,1,1,3,1,1],[]) (by decide +kernel)
  have r2 : step [2] [1,2,2,1,3] := sub ([2],[1,2,2,1,3]) (by decide +kernel)
  have r3 : step [3,1] [1,2,2,3] := sub ([3,1],[1,2,2,3]) (by decide +kernel)
  have r4 : step [3,3,1,1,1] [1,2,3] := sub ([3,3,1,1,1],[1,2,3]) (by decide +kernel)
  have r5 : step [3,3,1,1,3,1,1,1] [1,3] := sub ([3,3,1,1,3,1,1,1],[1,3]) (by decide +kernel)
  have r6 : step [2,3,2,2,1] [1,3] := sub ([2,3,2,2,1],[1,3]) (by decide +kernel)
  have r7 : step [1,3,2,2,1] [2] := sub ([1,3,2,2,1],[2]) (by decide +kernel)
  have r8 : step [3,1,3,1,1,3,1,1,1,2,2,1] [1] := sub ([3,1,3,1,1,3,1,1,1,2,2,1],[1]) (by decide +kernel)
  refine ⟨fun w => Q (w.flatMap enc),start,?_,?_,avoid⟩
  · intro x y p
    simp only [flatMap_append] at p ⊢
    exact rot _ _ p
  · intro p hp x y h
    simp only [flatMap_append] at h ⊢
    have t : step (p.1.flatMap enc) (p.2.flatMap enc) := by
      simp only [mem_cons,not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact r0
      · exact r1
      · exact (chain (nest r0 [1] []) (nest r2 [1,2,2] []))
      · exact r2
      · exact r2
      · exact (chain (nest r3 [] [2,2,1]) (nest r6 [1,2] []))
      · exact (chain (chain (nest r3 [] [1,2,2,1]) (nest r3 [1,2,2] [2,2,1])) (nest r6 [1,2,2,1,2] []))
      · exact (chain (nest r4 [] [2,2,1]) (nest r6 [1] []))
      · exact (chain (chain (nest r3 [] [3,1,1,1,2,2,1]) (nest r4 [1,2,2] [2,2,1])) (nest r6 [1,2,2,1] []))
      · exact (chain (nest r5 [] [2,2,1]) r7)
      · exact r8
      · exact r3
      · exact (chain (nest r3 [] [1]) (nest r3 [1,2,2] []))
      · exact r4
      · exact (chain (nest r3 [] [3,1,1,1]) (nest r4 [1,2,2] []))
      · exact r5
      · exact (chain (nest r3 [] [3,1,1,3,1,1,1]) (nest r5 [1,2,2] []))

    exact t _ _ h

/- Combine all forbidden predecessors, remove positive powers of the
terminal cube, and test words by taking three copies. -/
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_srs_aaa_babb_R1_H2_R1.H1 := by
  intro one two three
  let R : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([2],[1,2,2,1,3]),
     ([3,1],[1,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([2,3,2,2,1],[1,3]),
     ([1,3,2,2,1],[2]),
     ([3,1,3,1,1,3,1,1,1,2,2,1],[1])]
  let V : List (List ℕ) := [[3,1,1,3,1,1,3,1,1],[1,1,3,1,1,3,1,1,3],[1,3,1,1,3,1,1,3,1]]
  let F₁ : List (List ℕ) := [[2,3,2,2,1,1,1,3,1,1,3,1],[3,1,3,1,1,3,1,1,1,2,2,1,1,3,1,1,3,1,1,3],[3,1,3,1,1,3,1,1,1,2,2,1,3,1,1,3,1,1,3,1]]
  let F₂ : List (List ℕ) := [[3,3,1,1,3,1,1,1,1,1,3,1,1,3,1]]
  let F₃ : List (List ℕ) := [[3,1,1,3,1,1,3,1,1,1,1,3,1,1,3,1,1,3],[3,1,1,3,1,1,3,1,1,1,3,1,1,3,1,1,3,1]]
  let g : List ℕ := [3,1,1,3,1,1,3,1,1]
  let reach := fun (n : ℕ) (w : List ℕ) =>
    ∀ Q : ℕ → List ℕ → Prop, Q 0 [] →
      (∀ k x y, Q k (x++y) → Q k (y++x)) →
      (∀ k p, p ∈ R → ∀ x y, Q k (x++p.1++y) → Q (k+1) (x++p.2++y)) →
      Q n w
  let Q := fun w => ∃ n, reach n w
  have turn : ∀ x y, Q (x++y) → Q (y++x) := by
    rintro x y ⟨n,h⟩
    exact ⟨n,fun T s a b => a _ _ _ (h T s a b)⟩
  have sub : ∀ p ∈ R, ∀ x y, Q (x++p.1++y) → Q (x++p.2++y) := by
    rintro p m x y ⟨n,h⟩
    exact ⟨n+1,fun T s a b => b n p m _ _ (h T s a b)⟩
  have avoid : ∀ w ∈ F₁++F₂++F₃, ¬Q w := by
    rintro w m ⟨n,h⟩
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      obtain ⟨k,hk,t,ht,r⟩ : ∃ k < n, ∃ t ∈ F₁++F₂++F₃, reach k t := by
        simp only [mem_append] at m
        rcases m with (m|m)|m
        · exact one n w m h
        · exact two n w m h
        · exact three n w m h
      exact ih k hk t ht r
  have pos : [] ∉ V := by dsimp only [V]; decide
  have rot : ∀ i x, i::x ∈ V → x++[i] ∈ V := by
    intro i x h
    simp only [V,mem_cons,not_mem_nil,or_false,cons.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp only [V] <;> decide
  let S := fun w => Q w ∧ ¬∃ s ∈ V, ∃ n, w = s ++ (replicate n s).flatten
  obtain ⟨a,b⟩ := protect R V (F₁++F₂++F₃) g pos rot
    (by dsimp only [R,g]; decide)
    (by dsimp only [R,V,F₁,F₂,F₃,g]; decide +kernel) Q turn sub avoid
  have start : S [] := by
    refine ⟨⟨0,fun T s _ _ => s⟩,?_⟩
    rintro ⟨s,m,n,h⟩
    cases s with
    | nil => exact pos m
    | cons i s => simp at h
  have no : ¬S g := fun h => h.2 ⟨g,by dsimp only [g,V]; decide,0,by simp⟩
  obtain ⟨U,empty,rotate,step,excluded⟩ := expand S start a b no
  let L : List (List ℕ × List ℕ) :=
    [([],[2,2,2]),
     ([3,1,1,3,1,1,3,1,1],[]),
     ([1],[0,2,2,1,3]),
     ([2],[1,2,2,1,3]),
     ([2],[0,3]),
     ([3,0],[1,2,1,3]),
     ([3,1,0],[0,2,1,3]),
     ([3,3,1,1,0],[1,1,3]),
     ([3,1,3,1,1,0],[0,1,3]),
     ([3,3,1,1,3,1,1,0],[2]),
     ([3,1,3,1,1,3,1,1,0],[1]),
     ([3,1],[1,2,2,3]),
     ([3,1,1],[0,2,2,3]),
     ([3,3,1,1,1],[1,2,3]),
     ([3,1,3,1,1,1],[0,2,3]),
     ([3,3,1,1,3,1,1,1],[1,3]),
     ([3,1,3,1,1,3,1,1,1],[0,3])]
  have erase : (g,[]) ∈ L := by dsimp only [L,g]; decide
  have powers : ∀ n, ¬U (g ++ (replicate n g).flatten) := by
    intro n h
    have t := clean (Q := U) (g := g) (step _ erase) g [] n (by simpa using h)
    exact excluded (by simpa using t)
  obtain ⟨P,u,v,w,z⟩ := uncube L [3,1,1] U empty (by dsimp only [L]; decide)
    rotate step powers
  exact build P u v w z

end OMA.R_srs_aaa_babb_R1_H2_R1_H1_R1
