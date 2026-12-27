import FormalConjectures.ErdosProblems.«1032»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/14f366a717e3724ac2eb828c41014e0ed382561e/proofs/Erdos1032.erdos_1032.variants.five.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353444

/-
Five-critical graphs via a partition of the grid into stars.
The outer graph with two odd cycles and four roots comes from the
four-block construction in Left to Solve #66159. We use two blocks on
each cycle and one middle vertex per row and column. See also the
three-block approach in #353444. The grid uses the strip pattern in Figure 3
of Bucić, Lidický, Long and Wagner (arXiv:1805.11278) with odd side lengths.
The last step transports the graph to Fin (8 * (t+1)).
-/

namespace TwoBlock

abbrev I (t : Nat) := Fin (2*t+1)
abbrev W (t : Nat) := I t ⊕ I t
abbrev C := Fin 4
variable {t : Nat}

-- Each cycle is traversed in steps of t modulo 2t+1.
def step (i j : I t) : Prop := i.val + t = j.val ∨ j.val + t + 1 = i.val
def big (i : I t) : Bool := decide (t ≤ i.val)

def L (i : I t) : W t → Prop
  | .inl x => i = x
  | .inr y => big i ≠ big y

def R (j : I t) : W t → Prop
  | .inl x => big j = big x
  | .inr y => j = y

theorem covers (i j : I t) : ∃ w, L i w ∧ R j w := by
  by_cases h : big j = big i
  · exact ⟨.inl i, rfl, h⟩
  · exact ⟨.inr j, Ne.symm h, rfl⟩

theorem unique {x y : I t} {v w : W t} (a : L x v) (b : R y v) (c : L x w) (d : R y w) :
    v = w := by
  cases v <;> cases w <;> simp only [L, R, Sum.inl.injEq, Sum.inr.injEq] at * <;> grind

def pick (t : Nat) (b : Bool) (i : Fin t) : I t :=
  ⟨if b then t+i.val else i.val, by split <;> omega⟩

theorem big_pick (b : Bool) (i : Fin t) : big (pick t b i) = b := by
  cases b <;> simp [big, pick]

theorem inj_pick (b : Bool) {i j : Fin t} (h : pick t b i = pick t b j) : i = j := by
  cases b <;> simp [pick] at h <;> omega

theorem inhabitedSides (ht : 0 < t) (w : W t) : (∃ x, L x w) ∧ (∃ y, R y w) := by
  let z : Fin t := ⟨0,ht⟩
  cases w with
  | inl x => exact ⟨⟨x,rfl⟩, ⟨pick t (big x) z, big_pick _ _⟩⟩
  | inr y => exact ⟨⟨pick t (!big y) z, by simp [L, big_pick]⟩, ⟨y,rfl⟩⟩

theorem need (f : I t → C) (ok : ∀ x y, step x y → f x ≠ f y)
    (a b : C) (ab : a ≠ b) (avoid : ∀ x, f x ≠ a) : ∃ x, f x = b := by
  apply Classical.byContradiction
  intro hn
  have miss (x) : f x ≠ b := fun e => hn ⟨x,e⟩
  have small : ∀ i j k l m : Fin 4, i ≠ j →
      k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i → m ≠ j → k ≠ m → m ≠ l → k = l := by
    decide
  have same (x y : I t) (eq : y.val = x.val + 1) : f x = f y := by
    let z : I t := ⟨if x.val < t then x.val+t+1 else x.val-t, by split <;> omega⟩
    have e : step z x := by unfold step; simp only [z]; split <;> omega
    have d : step y z := by unfold step; simp only [z]; split <;> omega
    exact small a b (f x) (f y) (f z) ab (avoid x) (miss x) (avoid y) (miss y)
      (avoid z) (miss z) (Ne.symm (ok z x e)) (Ne.symm (ok y z d))
  let o : I t := ⟨0,by omega⟩
  have all (n : Nat) : ∀ y : I t, y.val = n → f o = f y := by
    induction n with
    | zero => intro y hy; exact congrArg f (Fin.ext hy.symm)
    | succ n ih =>
      intro y hy
      let x : I t := ⟨n,by omega⟩
      exact (ih x rfl).trans (same x y hy)
  let z : I t := ⟨t,by omega⟩
  exact ok o z (.inl (Nat.zero_add _)) (all _ z rfl)

def cut (z x : I t) : C :=
  if (z.val ≤ x.val ∧ x.val ≤ z.val+t) ∨ x.val+t+1 ≤ z.val then 0 else 1

theorem cut_mem (z x : I t) : cut z x = 0 ∨ cut z x = 1 := by
  unfold cut; split <;> simp

theorem cut_edge {z x y : I t} (e : step x y) (h : cut z x = cut z y) : x = z := by
  unfold step at e
  unfold cut at h
  apply Fin.ext
  split at h <;> split at h <;> first | contradiction | omega

theorem step_unique {x y z : I t} (e : step x y) (f : step x z) : y = z := by
  unfold step at *; apply Fin.ext; omega

def spike (a : C) (z x : I t) : C := if x = z then a else cut z x

theorem spike_mem (a : C) (z x : I t) :
    spike a z x = 0 ∨ spike a z x = 1 ∨ (x = z ∧ spike a z x = a) := by
  by_cases e : x = z
  · simp [e, spike]
  · simpa [spike, e] using cut_mem z x

theorem spike_edge (ht : 0 < t) {a : C} (ha : a ≠ 0) (hb : a ≠ 1)
    (z x y : I t) (e : step x y) : spike a z x ≠ spike a z y := by
  have h : x ≠ y := by intro he; subst y; unfold step at e; omega
  have hx := cut_mem z x
  have hy := cut_mem z y
  unfold spike
  have hh := @cut_edge t z x y e
  split <;> split <;> grind

-- A whole parity block may use the accent colour except at the
-- extra position 2t. The two remaining colours are 0 and 1.
def stripe (a : C) (b : Bool) (x : I t) : C :=
  if x.val = 2*t then 1 else if big x = b then a else 0

theorem stripe_mem (a : C) (b : Bool) (x : I t) :
    stripe a b x = 0 ∨ stripe a b x = 1 ∨ (big x = b ∧ stripe a b x = a) := by
  unfold stripe; split; · simp
  split <;> simp_all

theorem stripe_avoid {a : C} (ha : a ≠ 0) {b : Bool} {x : I t}
    (he : big x = b) : stripe a b x ≠ 0 := by
  unfold stripe; split; · decide
  simp [ha]

theorem stripe_edge (ht : 0 < t) {a : C} (ha : a ≠ 0) (hb : a ≠ 1)
    (b : Bool) (x y : I t) (e : step x y) : stripe a b x ≠ stripe a b y := by
  unfold step at e
  have aux : x.val = 2*t ∨ y.val = 2*t ∨ big x ≠ big y := by
    simp [big]; omega
  have h : x.val = 2*t → y.val ≠ 2*t := by omega
  have k : big x ≠ big y → big x = b ∨ big y = b := by
    cases big x <;> cases big y <;> cases b <;> decide
  unfold stripe
  grind

inductive Vertex (t : Nat)
  | root (i : C)
  | left (i : I t)
  | right (j : I t)
  | mid (w : W t)
open Vertex

-- An edge is listed in a single orientation. Adj below is symmetric.
inductive Edge : Vertex t → Vertex t → Prop
  | pair01 : Edge (root 0) (root 1)
  | pair23 : Edge (root 2) (root 3)
  | cl (i j : I t) : step i j → Edge (left i) (left j)
  | cr (i j : I t) : step i j → Edge (right i) (right j)
  | rl (i : I t) : Edge (root 3) (left i)
  | rr (i : I t) : Edge (root 2) (right i)
  | r0 (w : W t) : Edge (root 0) (mid w)
  | r1 (w : W t) : Edge (root 1) (mid w)
  | lm (i : I t) (w : W t) : L i w → Edge (left i) (mid w)
  | rm (j : I t) (w : W t) : R j w → Edge (right j) (mid w)

def Adj (x y : Vertex t) := Edge x y ∨ Edge y x

theorem noLoop (ht : 0 < t) (x : Vertex t) : ¬ Adj x x := by
  have aux : ¬ Edge x x := by
    intro e; cases e <;> unfold step at * <;> omega
  exact fun e => e.elim aux aux

theorem noFour : ¬ ∃ f : Vertex t → C, ∀ x y, Adj x y → f x ≠ f y := by
  rintro ⟨f,hf⟩
  have g (x y) (e : Edge x y) := hf x y (.inl e)
  have palette : ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
      ∃ i j : Fin 4, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ i ≠ d ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
    decide
  obtain ⟨a,b,ab,a0,a1,a3,b0,b1,b2⟩ :=
    palette _ _ _ _ (g _ _ .pair01) (g _ _ .pair23)
  obtain ⟨x,hx⟩ := need (fun i => f (left i)) (fun i j e => g _ _ (.cl i j e))
    _ _ (Ne.symm a3) (fun i => Ne.symm (g _ _ (.rl i)))
  obtain ⟨y,hy⟩ := need (fun j => f (right j)) (fun i j e => g _ _ (.cr i j e))
    _ _ (Ne.symm b2) (fun j => Ne.symm (g _ _ (.rr j)))
  obtain ⟨w,l,r⟩ := covers x y
  have five : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → False := by
    intro a b c d e; omega
  exact five a b _ _ _ ab a0 a1 (hx ▸ g _ _ (.lm x w l)) b0 b1
    (hy ▸ g _ _ (.rm y w r)) (g _ _ .pair01) (g _ _ (.r0 w)) (g _ _ (.r1 w))

def Paint (r : C → C) (l q : I t → C) (m : W t → C) : Vertex t → C
  | root i => r i
  | left i => l i
  | right i => q i
  | mid i => m i

def Except (f : Vertex t → C) (a b : Vertex t) : Prop :=
  ∀ x y, Edge x y → f x = f y → x = a ∧ y = b

theorem cert {r : C → C} {l q : I t → C} {m : W t → C} {a b : Vertex t}
    (p : r 0 ≠ r 1) (d : r 2 = r 3 → root 2 = a ∧ root 3 = b)
    (ll : ∀ i j, step i j → l i = l j → left i = a ∧ left j = b)
    (rr : ∀ i j, step i j → q i = q j → right i = a ∧ right j = b)
    (rl : ∀ i, r 3 = l i → root 3 = a ∧ left i = b)
    (rq : ∀ j, r 2 = q j → root 2 = a ∧ right j = b)
    (r0 : ∀ w, r 0 = m w → root 0 = a ∧ mid w = b)
    (r1 : ∀ w, r 1 ≠ m w)
    (lm : ∀ i w, L i w → l i = m w → left i = a ∧ mid w = b)
    (rm : ∀ j w, R j w → q j = m w → right j = a ∧ mid w = b) :
    Except (Paint r l q m) a b := by
  intro x y e
  cases e with
  | pair01 => exact fun h => (p h).elim
  | pair23 => exact d
  | cl i j h => exact ll i j h
  | cr i j h => exact rr i j h
  | rl i => exact rl i
  | rr i => exact rq i
  | r0 w => exact r0 w
  | r1 w => exact fun h => (r1 w h).elim
  | lm i w h => exact lm i w h
  | rm i w h => exact rm i w h

def Repair (x y : Vertex t) := ∃ f, Except f x y

theorem rimL (ht : 0 < t) {x y : I t} (e : step x y) : Repair (left x) (left y) := by
  refine ⟨Paint id (cut x) (spike 3 x) (fun _ => 2), cert (by decide) (by simp) ?_ ?_ ?_ ?_
    (by simp) (by simp) ?_ ?_⟩
  · intro i j h eq
    have hi := cut_edge h eq
    subst i
    rw [step_unique h e]
    exact ⟨rfl,rfl⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · intro i he; have := cut_mem x i; simp only [id] at he; grind
  · intro j he; have := spike_mem 3 x j; simp only [id] at he; grind
  · intro i w _ he; have := cut_mem x i; grind
  · intro j w _ he; have := spike_mem 3 x j; grind

theorem rimR (ht : 0 < t) {x y : I t} (e : step x y) : Repair (right x) (right y) := by
  refine ⟨Paint id (spike 2 x) (cut x) (fun _ => 3), cert (by decide) (by simp) ?_ ?_ ?_ ?_
    (by simp) (by simp) ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · intro i j h eq
    have hi := cut_edge h eq
    subst i
    rw [step_unique h e]
    exact ⟨rfl,rfl⟩
  · intro i he; have := spike_mem 2 x i; simp only [id] at he; grind
  · intro j he; have := cut_mem x j; simp only [id] at he; grind
  · intro i w _ he; have := spike_mem 2 x i; grind
  · intro j w _ he; have := cut_mem x j; grind

theorem capL (ht : 0 < t) (x : I t) : Repair (root 3) (left x) := by
  refine ⟨Paint id (spike 3 x) (spike 3 x) (fun _ => 2), cert (by decide) (by simp) ?_ ?_ ?_ ?_
    (by simp) (by simp) ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · intro i he; have := spike_mem 3 x i; simp only [id] at he
    exact ⟨rfl,congrArg left (show i = x by grind)⟩
  · intro j he; have := spike_mem 3 x j; simp only [id] at he; grind
  · intro i w _ he; have := spike_mem 3 x i; grind
  · intro j w _ he; have := spike_mem 3 x j; grind

theorem capR (ht : 0 < t) (x : I t) : Repair (root 2) (right x) := by
  refine ⟨Paint id (spike 2 x) (spike 2 x) (fun _ => 3), cert (by decide) (by simp) ?_ ?_ ?_ ?_
    (by simp) (by simp) ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · intro i he; have := spike_mem 2 x i; simp only [id] at he; grind
  · intro j he; have := spike_mem 2 x j; simp only [id] at he
    exact ⟨rfl,congrArg right (show j = x by grind)⟩
  · intro i w _ he; have := spike_mem 2 x i; grind
  · intro j w _ he; have := spike_mem 2 x j; grind

theorem roots23 (ht : 0 < t) : Repair (root (t:=t) 2) (root 3) := by
  let z : I t := ⟨0,by omega⟩
  let r : C → C := fun i => if i = 2 then 3 else i
  refine ⟨Paint r (spike 2 z) (spike 2 z) (fun _ => 3), cert (by decide +revert) (fun _ => ⟨rfl,rfl⟩) ?_ ?_ ?_ ?_
    (by simp [r]) (by simp [r]) ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) z i j h he).elim
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) z i j h he).elim
  · intro i he; have := spike_mem 2 z i; simp [r] at he; grind
  · intro j he; have := spike_mem 2 z j; simp [r] at he; grind
  · intro i w _ he; have := spike_mem 2 z i; grind
  · intro j w _ he; have := spike_mem 2 z j; grind

theorem incidenceL (ht : 0 < t) (x : I t) (w : W t) (hx : L x w) :
    Repair (left x) (mid w) := by
  classical
  obtain ⟨y, hy⟩ := (inhabitedSides ht w).2
  let m : W t → C := fun v => if R y v then 2 else 3
  refine ⟨Paint id (spike 2 x) (spike 3 y) m, cert (by decide) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) y i j h he).elim
  · intro i he; have := spike_mem 2 x i; simp only [id] at he; grind
  · intro j he; have := spike_mem 3 y j; simp only [id] at he; grind
  · intro v; unfold m; split <;> simp
  · intro v; unfold m; split <;> simp
  · intro i v hi he
    have := spike_mem 2 x i
    unfold m at he
    have hi' : i = x := by grind
    subst i
    exact ⟨rfl, congrArg mid (unique hi (show R y v by grind) hx hy)⟩
  · intro j v hj he; have := spike_mem 3 y j; unfold m at he; grind

theorem incidenceR (ht : 0 < t) (y : I t) (w : W t) (hy : R y w) :
    Repair (right y) (mid w) := by
  classical
  obtain ⟨x, hx⟩ := (inhabitedSides ht w).1
  let m : W t → C := fun v => if L x v then 3 else 2
  refine ⟨Paint id (spike 2 x) (spike 3 y) m, cert (by decide) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) x i j h he).elim
  · exact fun i j h he => (spike_edge ht (by decide) (by decide) y i j h he).elim
  · intro i he; have := spike_mem 2 x i; simp only [id] at he; grind
  · intro j he; have := spike_mem 3 y j; simp only [id] at he; grind
  · intro v; unfold m; split <;> simp
  · intro v; unfold m; split <;> simp
  · intro i v hi he; have := spike_mem 2 x i; unfold m at he; grind
  · intro j v hj he
    have := spike_mem 3 y j
    unfold m at he
    have hj' : j = y := by grind
    subst j
    exact ⟨rfl, congrArg mid (unique (show L x v by grind) hj hx hy)⟩

theorem marked (ht : 0 < t) (p : I t → Prop)
    (shape : (∃ z, ∀ i, p i ↔ i = z) ∨ (∃ b, ∀ i, p i ↔ big i = b))
    (a : C) (a0 : a ≠ 0) (a1 : a ≠ 1) :
    ∃ f : I t → C, (∀ i j, step i j → f i ≠ f j) ∧ (∀ i, p i → f i ≠ 0) ∧
      (∀ i, f i = 0 ∨ f i = 1 ∨ (p i ∧ f i = a)) := by
  rcases shape with ⟨z,hz⟩ | ⟨b,hb⟩
  · refine ⟨spike a z, spike_edge ht a0 a1 z, ?_, ?_⟩
    · intro i h; rw [(hz i).mp h]; simp [spike, a0]
    · intro i; rw [hz]; exact spike_mem a z i
  · refine ⟨stripe a b, stripe_edge ht a0 a1 b, ?_, ?_⟩
    · intro i h; exact stripe_avoid a0 ((hb i).mp h)
    · intro i; rw [hb]; exact stripe_mem a b i

theorem capZero (ht : 0 < t) (w : W t) : Repair (root 0) (mid w) := by
  classical
  have shapeL : (∃ z, ∀ i, L i w ↔ i = z) ∨ (∃ b, ∀ i, L i w ↔ big i = b) := by
    cases w with
    | inl x => exact .inl ⟨x,fun _ => Iff.rfl⟩
    | inr y => exact .inr ⟨!big y,fun i => by simp only [L]; cases big y <;> cases big i <;> decide⟩
  have shapeR : (∃ z, ∀ i, R i w ↔ i = z) ∨ (∃ b, ∀ i, R i w ↔ big i = b) := by
    cases w with
    | inl x => exact .inr ⟨big x,fun _ => Iff.rfl⟩
    | inr y => exact .inl ⟨y,fun _ => Iff.rfl⟩
  obtain ⟨l,lg,lh,lc⟩ := marked ht _ shapeL 2 (by decide) (by decide)
  obtain ⟨q,qg,qh,qc⟩ := marked ht _ shapeR 3 (by decide) (by decide)
  let m : W t → C := fun v => if v = w then 0 else if ∃ x, L x v ∧ l x = 2 then 3 else 2
  refine ⟨Paint id l q m, cert (by decide) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i j h he => (lg i j h he).elim
  · exact fun i j h he => (qg i j h he).elim
  · intro i he; have := lc i; simp only [id] at he; grind
  · intro j he; have := qc j; simp only [id] at he; grind
  · intro v he
    by_cases hv : v = w
    · exact ⟨rfl,congrArg mid hv⟩
    simp only [id, m, if_neg hv] at he
    split at he <;> contradiction
  · intro v; simp only [id, m]; split; · decide
    split <;> decide
  · intro i v hi he
    by_cases h : v = w
    · subst v; exact (lh i hi (by simpa [m] using he)).elim
    have h1 := lc i
    have h2 : l i = 2 → ∃ x, L x v ∧ l x = 2 := fun h' => ⟨i,hi,h'⟩
    simp only [m, if_neg h] at he
    split at he
    · rcases h1 with h0 | h0 | ⟨_,h0⟩ <;> rw [h0] at he <;> contradiction
    · rename_i hm; exact (hm (h2 he)).elim
  · intro j v hj he
    by_cases h : v = w
    · subst v; exact (qh j hj (by simpa [m] using he)).elim
    have h1 := qc j
    simp only [m, if_neg h] at he
    split at he
    · rename_i hit
      obtain ⟨i,hi,hi2⟩ := hit
      have h2 := lc i
      exact (h (unique hi hj (by grind) (by grind))).elim
    · grind

-- The first two roots have identical middle neighbours.
def exchange (f : Vertex t → C) (a b : C) : Vertex t → C
  | root i => if i = 0 then a else if i = 1 then b else f (root i)
  | x => f x

theorem pairRepair (ht : 0 < t) (w : W t) :
    Repair (root 1) (mid w) ∧ Repair (root (t:=t) 0) (root 1) := by
  obtain ⟨f,h⟩ := capZero ht w
  have d : f (root 0) ≠ f (root 1) := by
    intro e
    have := (h _ _ .pair01 e).2
    contradiction
  have a (v : W t) : f (root 1) ≠ f (mid v) := by
    intro e
    have := (h _ _ (.r1 v) e).1
    exact (by decide : (1:C) ≠ 0) (root.inj this)
  have aux (b : C) (hb : b = f (root 0) ∨ b = f (root 1)) :
      Except (exchange f (f (root 1)) b)
        (if b = f (root 1) then root 0 else root 1)
        (if b = f (root 1) then root 1 else mid w) := by
    intro x y e he
    cases e with
    | pair01 =>
      change f (root 1) = b at he
      simp [← he]
    | r0 v => exact (a v he).elim
    | r1 v =>
      change b = f (mid v) at he
      have hh : b ≠ f (root 1) := fun hh => a v (hh.symm.trans he)
      rw [if_neg hh, if_neg hh]
      exact ⟨rfl,(h _ _ (.r0 v) ((hb.resolve_right hh).symm.trans he)).2⟩
    | pair23 => cases (h _ _ .pair23 he).1
    | cl i j e => cases (h _ _ (.cl i j e) he).1
    | cr i j e => cases (h _ _ (.cr i j e) he).1
    | rl i => cases (h _ _ (.rl i) he).1
    | rr i => cases (h _ _ (.rr i) he).1
    | lm i v e => cases (h _ _ (.lm i v e) he).1
    | rm j v e => cases (h _ _ (.rm j v e) he).1
  exact ⟨⟨_, by simpa only [if_neg d] using aux _ (.inl rfl)⟩,
         ⟨_, by simpa using aux _ (.inr rfl)⟩⟩

theorem everyEdge (ht : 0 < t) {x y : Vertex t} (e : Edge x y) : Repair x y := by
  cases e with
  | pair01 => exact (pairRepair ht (.inl ⟨0, by omega⟩)).2
  | pair23 => exact roots23 ht
  | cl _ _ h => exact rimL ht h
  | cr _ _ h => exact rimR ht h
  | rl i => exact capL ht i
  | rr i => exact capR ht i
  | r0 w => exact capZero ht w
  | r1 w => exact (pairRepair ht w).1
  | lm i w h => exact incidenceL ht i w h
  | rm j w h => exact incidenceR ht j w h

-- Every vertex has at least t+3 distinct neighbours.
def HasDegree (x : Vertex t) (n : Nat) : Prop :=
  ∃ f : Fin n → Vertex t, (∀ i, Adj x (f i)) ∧ (∀ i j, f i = f j → i = j)

theorem extend {n : Nat} {x y : Vertex t} (f : Fin n → Vertex t) (hy : Adj x y)
    (hf : ∀ i, Adj x (f i)) (sep : ∀ i, f i ≠ y) (inj : ∀ i j, f i = f j → i = j) :
    ∃ g : Fin (n+1) → Vertex t, (∀ i, Adj x (g i)) ∧ (∀ i j, g i = g j → i = j) ∧
      ∀ i, g i = y ∨ ∃ j, g i = f j := by
  let g (i : Fin (n+1)) := if h : i.val < n then f ⟨i.val,h⟩ else y
  refine ⟨g, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
  · unfold g; split; exact hf _; exact hy
  · unfold g at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (Fin.val (n:=n)) (inj _ _ h))
    · exact (sep _ h).elim
    · exact (sep _ h.symm).elim
    · apply Fin.ext; omega
  · unfold g; split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl

theorem addThree {x a b c : Vertex t} (f : Fin t → Vertex t)
    (ha : Adj x a) (hb : Adj x b) (hc : Adj x c)
    (hf : ∀ i, Adj x (f i)) (sep : ∀ i, f i ≠ a ∧ f i ≠ b ∧ f i ≠ c)
    (disj : a ≠ b ∧ a ≠ c ∧ b ≠ c) (inj : ∀ i j, f i = f j → i = j) :
    HasDegree x (t+3) := by
  obtain ⟨g,hg,ig,rg⟩ := extend f ha hf (fun i => (sep i).1) inj
  have sg (i) : g i ≠ b ∧ g i ≠ c := by
    rcases rg i with h|⟨j,h⟩
    · exact h.symm ▸ And.intro disj.1 disj.2.1
    · rw [h]; exact (sep j).2
  obtain ⟨u,hu,iu,ru⟩ := extend g hb hg (fun i => (sg i).1) ig
  have su (i) : u i ≠ c := by
    rcases ru i with h|⟨j,h⟩
    · rw [h]; exact disj.2.2
    · rw [h]; exact (sg j).2
  obtain ⟨v,hv,iv,_⟩ := extend u hc hu su iu
  exact ⟨v,hv,iv⟩

theorem degree (ht : 0 < t) (x : Vertex t) : HasDegree x (t+3) := by
  have prev (i : I t) : ∃ j : I t, step j i := by
    refine ⟨⟨if i.val < t then i.val+t+1 else i.val-t, by split <;> omega⟩, ?_⟩
    unfold step; simp only; split <;> omega
  cases x with
  | root a =>
    let e (i : Fin (t+2)) : I t := ⟨i.val,by omega⟩
    have einj (i j) (eq : e i = e j) : i = j := Fin.ext (congrArg (Fin.val (n:=2*t+1)) eq)
    have make {y : Vertex t} (f : Fin (t+2) → Vertex t) (hy : Adj (root a) y)
        (hf : ∀ i, Adj (root a) (f i)) (sep : ∀ i, f i ≠ y) (inj : ∀ i j, f i = f j → i = j) :
        HasDegree (t:=t) (root a) (t+3) := by
      obtain ⟨g,hg,ig,_⟩ := extend f hy hf sep inj
      exact ⟨g,hg,ig⟩
    have cases4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a
    rcases cases4 with rfl|rfl|rfl|rfl
    · exact make (fun i => mid (.inl (e i))) (.inl .pair01) (fun i => .inl (.r0 _))
        (by simp) (fun i j h => einj i j (Sum.inl.inj (mid.inj h)))
    · exact make (fun i => mid (.inl (e i))) (.inr .pair01) (fun i => .inl (.r1 _))
        (by simp) (fun i j h => einj i j (Sum.inl.inj (mid.inj h)))
    · exact make (fun i => right (e i)) (.inl .pair23) (fun i => .inl (.rr _))
        (by simp) (fun i j h => einj i j (right.inj h))
    · exact make (fun i => left (e i)) (.inr .pair23) (fun i => .inl (.rl _))
        (by simp) (fun i j h => einj i j (left.inj h))
  | left x =>
    obtain ⟨z,hz⟩ := prev x
    refine addThree (fun i => mid (.inr (pick t (!big x) i))) (.inr (.rl x))
      (.inl (.lm x (.inl x) rfl)) (.inr (.cl z x hz))
      (fun i => .inl (.lm x _ ?_)) (by simp) (by simp) ?_
    · simp [L, big_pick]
    · exact fun i j h => inj_pick _ (Sum.inr.inj (mid.inj h))
  | right y =>
    obtain ⟨z,hz⟩ := prev y
    refine addThree (fun i => mid (.inl (pick t (big y) i))) (.inr (.rr y))
      (.inl (.rm y (.inr y) rfl)) (.inr (.cr z y hz))
      (fun i => .inl (.rm y _ ?_)) (by simp) (by simp) ?_
    · exact (big_pick _ _).symm
    · exact fun i j h => inj_pick _ (Sum.inl.inj (mid.inj h))
  | mid w =>
    cases w with
    | inl x =>
      refine addThree (fun i => right (pick t (big x) i)) (.inr (.r0 _))
        (.inr (.r1 _)) (.inr (.lm x _ rfl))
        (fun i => .inr (.rm _ _ (big_pick _ _))) (by simp) (by simp) ?_
      exact fun i j h => inj_pick _ (right.inj h)
    | inr y =>
      refine addThree (fun i => left (pick t (!big y) i)) (.inr (.r0 _))
        (.inr (.r1 _)) (.inr (.rm y _ rfl))
        (fun i => .inr (.lm _ _ ?_)) (by simp) (by simp) ?_
      · simp [L, big_pick]
      · exact fun i j h => inj_pick _ (left.inj h)

def rank : Vertex t → Nat
  | root a => a.val
  | left i => 4 + i.val
  | right i => 2*t + 5 + i.val
  | mid (.inl i) => 4*t + 6 + i.val
  | mid (.inr i) => 6*t + 7 + i.val

theorem rank_lt (x : Vertex t) : rank x < 8*(t+1) := by
  cases x with
  | mid w => cases w <;> simp only [rank] <;> omega
  | _ => simp only [rank]; omega

def number (x : Vertex t) : Fin (8*(t+1)) := ⟨rank x,rank_lt x⟩

theorem oneToOne (x y : Vertex t) (e : number x = number y) : x = y := by
  have h : rank x = rank y := congrArg Fin.val e
  clear e
  cases x <;> cases y <;> rename_i a b <;> cases a <;> cases b <;>
    simp [rank] at h ⊢ <;> first | omega | (apply Fin.ext; omega)

theorem onto (k : Fin (8*(t+1))) : ∃ v : Vertex t, number v = k := by
  by_cases h : k.val < 4
  · exact ⟨root ⟨k,h⟩, Fin.ext rfl⟩
  by_cases h1 : k.val < 2*t+5
  · refine ⟨left ⟨k.val-4,by omega⟩,Fin.ext ?_⟩
    change 4+(k.val-4) = k.val; omega
  by_cases h2 : k.val < 4*t+6
  · refine ⟨right ⟨k.val-(2*t+5),by omega⟩,Fin.ext ?_⟩
    change 2*t+5+(k.val-(2*t+5)) = k.val; omega
  by_cases h3 : k.val < 6*t+7
  · refine ⟨mid (.inl ⟨k.val-(4*t+6),by omega⟩),Fin.ext ?_⟩
    change 4*t+6+(k.val-(4*t+6)) = k.val; omega
  refine ⟨mid (.inr ⟨k.val-(6*t+7),by omega⟩),Fin.ext ?_⟩
  change 6*t+7+(k.val-(6*t+7)) = k.val; omega

theorem eraseEdge (ht : 0 < t) (a b : Vertex t) (e : Adj a b) :
    ∃ f : Vertex t → C, ∀ x y, Adj x y → f x = f y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases e with e|e
  · obtain ⟨f,h⟩ := everyEdge ht e
    refine ⟨f,fun x y hxy eq => ?_⟩
    exact hxy.elim (fun a => .inl (h x y a eq)) (fun a => .inr (h y x a eq.symm).symm)
  · obtain ⟨f,h⟩ := everyEdge ht e
    refine ⟨f,fun x y hxy eq => ?_⟩
    exact hxy.elim (fun a => .inr (h x y a eq)) (fun a => .inl (h y x a eq.symm).symm)

open SimpleGraph
open scoped SimpleGraph

-- The graph-theoretic conversion is retained from the four-block proof.
open scoped Classical in
lemma isKCritical5_of_edge_critical {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (m : ℕ) (hm : 0 < m)
    (hdeg : ∀ v, m ≤ H.degree v)
    (hn : ¬ H.Colorable 4)
    (hdel : ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable 4) :
    Erdos1032.IsKCritical H 5 ∧ m ≤ H.minDegree := by
  have neighbor (v : W) : ∃ w, H.Adj v w :=
    (H.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le hm (hdeg v))
  have chrom : H.chromaticNumber = 5 := by
    apply (chromaticNumber_eq_iff_colorable_not_colorable (n := 4)).mpr
    refine ⟨?_, hn⟩
    let v : W := Classical.arbitrary W
    obtain ⟨w, hvw⟩ := neighbor v
    obtain ⟨c⟩ := hdel s(v, w) hvw
    refine ⟨Coloring.mk (fun x => if x = v then Fin.last 4 else (c x).castSucc) ?_⟩
    intro x y hxy
    by_cases hx : x = v
    · have hy : y ≠ v := fun hy => hxy.ne (hx.trans hy.symm)
      simpa only [if_pos hx, if_neg hy] using (Fin.castSucc_ne_last (c y)).symm
    by_cases hy : y = v
    · simpa only [if_neg hx, if_pos hy] using Fin.castSucc_ne_last (c x)
    have hh : (H.deleteEdges {s(v, w)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy, by simp [hx, hy]⟩
    simpa [hx, hy] using c.valid hh
  refine ⟨⟨⟨chrom, ?_⟩, ?_⟩, H.le_minDegree_of_forall_le_degree m hdeg⟩
  · intro v
    obtain ⟨w, hvw⟩ := neighbor v
    obtain ⟨c⟩ := hdel s(v, w) hvw
    let K := (⊤ : H.Subgraph).deleteVerts {v}
    have hc : K.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => c x.val) ?_⟩
      intro x y hxy
      have hx : (x : W) ≠ v := x.property.2
      have hy : (y : W) ≠ v := y.property.2
      apply c.valid
      exact deleteEdges_adj.mpr ⟨K.adj_sub hxy, by simp [hx, hy]⟩
    change K.coe.chromaticNumber < (⊤ : H.Subgraph).coe.chromaticNumber
    have horig : H.chromaticNumber ≤ (⊤ : H.Subgraph).coe.chromaticNumber :=
      chromaticNumber_mono_of_hom (Subgraph.topIso (G := H)).symm.toHom
    exact lt_of_le_of_lt hc.chromaticNumber_le (lt_of_lt_of_le (by rw [chrom]; decide) horig)
  · intro e he
    change (H.deleteEdges {e}).chromaticNumber < H.chromaticNumber
    exact lt_of_le_of_lt (hdel e he).chromaticNumber_le (by rw [chrom]; decide)

open scoped Classical in
theorem build (t : ℕ) (ht : 0 < t) :
    ∃ G : SimpleGraph (Fin (8*(t+1))),
      Erdos1032.IsKCritical G 5 ∧ t+3 ≤ G.minDegree := by
  let n := 8*(t+1)
  let e : Vertex t ≃ Fin n :=
    Equiv.ofBijective number ⟨fun _ _ h => oneToOne _ _ h, onto⟩
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => TwoBlock.Adj (e.symm i) (e.symm j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ => noLoop ht _⟩
  }
  have : Nonempty (Fin n) := ⟨e (root 0)⟩
  refine ⟨G, isKCritical5_of_edge_critical G (t+3) (by omega) ?_ ?_ ?_⟩
  · intro v
    obtain ⟨f,hf,hinj⟩ := degree ht (e.symm v)
    have h (i) : G.Adj v (e (f i)) := by
      change TwoBlock.Adj _ (e.symm (e (f i)))
      rw [e.symm_apply_apply]
      exact hf i
    let g : Fin (t+3) ↪ G.neighborSet v :=
      ⟨fun i => ⟨e (f i), h i⟩, fun i j he => hinj i j (e.injective (congrArg Subtype.val he))⟩
    have hcard := Fintype.card_le_of_embedding g
    rwa [Fintype.card_fin, card_neighborSet_eq_degree] at hcard
  · rintro ⟨f⟩
    apply noFour (t:=t)
    refine ⟨fun x => f (e x), fun x y h => f.valid ?_⟩
    change TwoBlock.Adj (e.symm (e x)) (e.symm (e y))
    simpa using h
  · refine Sym2.ind fun x y hxy => ?_
    obtain ⟨f,hf⟩ := eraseEdge ht (e.symm x) (e.symm y) hxy
    refine ⟨Coloring.mk (fun i => f (e.symm i)) (fun {i j} h eq => ?_)⟩
    obtain ⟨hij,hne⟩ := deleteEdges_adj.mp h
    apply hne
    change s(i,j) = s(x,y)
    rcases hf _ _ hij eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨e.symm.injective h₁,e.symm.injective h₂⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨e.symm.injective h₁,e.symm.injective h₂⟩)

end TwoBlock

theorem OMA.solution : type_of% @Erdos1032.erdos_1032.variants.five := by
  classical
  refine ⟨1 / 8, by norm_num, Filter.frequently_atTop.mpr ?_⟩
  intro N
  let t := N + 1
  obtain ⟨G,hG,hdeg⟩ := TwoBlock.build t (by omega)
  refine ⟨8*(t+1), by dsimp [t]; omega, G, hG, ?_⟩
  have hR : ((t+3 : ℕ) : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hdeg
  push_cast at hR ⊢
  linarith
