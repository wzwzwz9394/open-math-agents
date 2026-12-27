import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
A loader with 6946 states. The tape is `1^r 0 1^j 0 1^m R : cells`, where `1^m` counts the tokens
that are complete and `(r, j)` is the part of the current token that is not yet written.
State `d k` moves left over the counter, and at its left end it writes token `k` in unary.
Common states then append one cell at a time at the right end of the text.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1

open Turing BusyBeaver

inductive Cell | A | Z | S | K | R | U
deriving DecidableEq

instance : Fintype Cell := ⟨{.A, .Z, .S, .K, .R, .U}, by intro x; cases x <;> decide⟩

/-- The common states. -/
inductive Cm
  | i0 | i1 | i2 | i3 | g4 | g3 | g2 | g1 | g0 | y4 | y3 | y2 | y1 | y0 | k1 | k2 | k3 | s0
  | c0 | c1 | c2 | c3 | c4 | b3 | b2 | b1 | f | d' | z | z2 | a1 | h0 | h1 | h2 | h3
  | a2 (c : Cell) | a3 (c : Cell)
  | x0 (c : Cell) | x1 (c : Cell) | x2 (c : Cell) | x3 (c : Cell) | x4 (c : Cell)
  | n1 (c : Cell) | n2 (c : Cell) | n3 (c : Cell) | n4 (c : Cell)
  | w3 (c : Cell) | w2 (c : Cell) | w1 (c : Cell) | w0 (c : Cell)
deriving Fintype

inductive St
  | m (q : Cm)
  | d (k : Fin 6001)
  | e (r : Fin 4) (j : Fin 205)

instance : Nonempty St := ⟨.m .i0⟩

def cell : Cell → List (Fin 2)
  | .A => [0, 1, 0, 0, 1]
  | .Z => [0, 1, 1, 1, 0]
  | .S => [0, 0, 0, 1, 0]
  | .K => [0, 0, 0, 1, 1]
  | .R => [0, 1, 0, 0, 0]
  | .U => [0, 0, 0, 0, 1]

def bit (c : Cell) (k : ℕ) : Fin 2 := (cell c).getD k 0

abbrev Act := Option St × Fin 2 × Dir

def sw (b : Fin 2) (x y : Act) : Act := match b with
  | 0 => x
  | 1 => y

def rt (q : Cm) (b : Fin 2) : Act := (some (.m q), b, .right)
def lt (q : Cm) (b : Fin 2) : Act := (some (.m q), b, .left)

def cmt : Cm → Fin 2 → Act
  | .i0, _ => lt .i1 1
  | .i1, _ => lt .i2 1
  | .i2, _ => lt .i3 1
  | .i3, _ => lt .g4 1
  | .g4, _ => lt .g3 0
  | .g3, _ => lt .g2 0
  | .g2, _ => lt .g1 0
  | .g1, _ => lt .g0 1
  | .g0, _ => lt .k1 0
  | .y4, b => lt .y3 b
  | .y3, b => lt .y2 b
  | .y2, b => lt .y1 b
  | .y1, b => lt .y0 b
  | .y0, b => sw b (lt .y4 0) (lt .g4 1)
  | .k1, b => sw b (lt .k2 0) (lt .k1 1)
  | .k2, b => sw b (lt .k3 0) (lt .k2 1)
  | .k3, b => sw b (rt .s0 0) (lt .k3 1)
  | .s0, b => sw b (rt .c0 0) (rt .a1 0)
  | .c0, b => sw b (rt .f 1) (rt .c1 0)
  | .c1, b => sw b (rt (.a3 .Z) 0) (rt .c2 0)
  | .c2, b => sw b (rt (.a3 .S) 0) (rt .c3 0)
  | .c3, b => sw b (rt (.a3 .K) 0) (rt .c4 0)
  | .c4, b => sw b (rt (.a3 .R) 0) (lt .b3 1)
  | .b3, _ => lt .b2 1
  | .b2, _ => lt .b1 1
  | .b1, _ => rt (.a2 .U) 1
  | .f, b => sw b (lt .d' 0) (rt .f 1)
  | .d', b => (some (.d 0), b, .left)
  | .z, b => sw b (rt .z2 0) (rt .z 0)
  | .z2, b => (none, b, .left)
  | .a1, b => sw b (rt (.a2 .A) 0) (rt .a1 1)
  | .h3, _ => lt .h2 1
  | .h2, _ => lt .h1 1
  | .h1, _ => lt .h0 1
  | .h0, _ => rt .s0 0
  | .a2 c, b => sw b (rt (.a3 c) 0) (rt (.a2 c) 1)
  | .a3 c, b => sw b (rt (.x1 c) 0) (rt (.a3 c) 1)
  | .x0 c, b => sw b (rt (.x1 c) 0) (rt (.n1 c) 1)
  | .x1 c, b => sw b (rt (.x2 c) 0) (rt (.n2 c) 1)
  | .x2 c, b => sw b (rt (.x3 c) 0) (rt (.n3 c) 1)
  | .x3 c, b => sw b (rt (.x4 c) 0) (rt (.n4 c) 1)
  | .x4 c, b => sw b (lt (.w3 c) (bit c 4)) (rt (.x0 c) 1)
  | .n1 c, b => rt (.n2 c) b
  | .n2 c, b => rt (.n3 c) b
  | .n3 c, b => rt (.n4 c) b
  | .n4 c, b => rt (.x0 c) b
  | .w3 c, _ => lt (.w2 c) (bit c 3)
  | .w2 c, _ => lt (.w1 c) (bit c 2)
  | .w1 c, _ => lt (.w0 c) (bit c 1)
  | .w0 c, _ => lt .y4 (bit c 0)


def hh : ℕ → Cm
  | 0 => .h0
  | 1 => .h1
  | 2 => .h2
  | _ => .h3

abbrev Tok := Fin 4 × Fin 205

def tr (l : List Tok) : St → Fin 2 → Act
  | .m q, b => cmt q b
  | .d k, b => sw b
      (match l[k.1]? with
        | some p => (some (.e p.1 p.2), 0, .left)
        | none => rt .z 0)
      (if h : k.1 + 1 < 6001 then (some (.d ⟨k.1 + 1, h⟩), 1, .left) else rt .z 0)
  | .e r ⟨0, _⟩, _ => lt (hh r.1) 0
  | .e r ⟨j + 1, h⟩, _ => (some (.e r ⟨j, by omega⟩), 1, .left)

abbrev Con := Option St × List (Fin 2) × List (Fin 2)

def nx (l : List Tok) : Con → Con
  | (some q, L, R) =>
    let t := tr l q R.headI
    match t.2.2 with
    | .right => (t.1, t.2.1 :: L, R.tail)
    | .left => (t.1, L.tail, L.headI :: t.2.1 :: R.tail)
  | c => c

noncomputable def Mg (l : List Tok) (g : St → Fin 6950) : Machine (Fin 2) (Fin 6950) :=
  fun q b => let t := tr l (Function.invFun g q) b; some (t.1.map g, ⟨t.2.1, t.2.2⟩)

def C (g : St → Fin 6950) (c : Con) : Cfg (Fin 2) (Fin 6950) := ⟨c.1.map g, Tape.mk₂ c.2.1 c.2.2⟩

def RR (l g a b) := (Mg l g).Reaches a b

theorem RR.trans {l g a b c} (h : RR l g a b) (h' : RR l g b c) : RR l g a c :=
  Relation.ReflTransGen.trans h h'

theorem RR.refl {l g a} : RR l g a a := Relation.ReflTransGen.refl

theorem RR.of_eq {l g a b} (h : a = b) : RR l g a b := h ▸ RR.refl

abbrev V (g q L R) := C g (some (.m q), L, R)
abbrev Vl (g q) (L R : List (Fin 2)) := C g (some (.m q), L.tail, L.headI :: R)

def ones : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 1 :: ones n

theorem ones_c (m : ℕ) (R : List (Fin 2)) : ones m ++ 1 :: R = 1 :: (ones m ++ R) := by
  induction m <;> simp [ones, *]

def flat (cs : List Cell) : List (Fin 2) := cs.flatMap cell

abbrev hdr : List (Fin 2) := [0, 1, 0, 0, 0, 1, 1, 1, 1, 0]

theorem bl (L : List (Fin 2)) (n : ℕ) : ListBlank.mk (L ++ List.replicate n 0) = ListBlank.mk L :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

theorem blankL (g : St → Fin 6950) (q : Option St) (L R : List (Fin 2)) (n : ℕ) :
    C g (q, L ++ List.replicate n 0, R) = C g (q, L, R) := by
  simp only [C, Tape.mk₂, bl]

theorem blankR (g : St → Fin 6950) (q : Option St) (L R : List (Fin 2)) (n : ℕ) :
    C g (q, L, R ++ List.replicate n 0) = C g (q, L, R) := by
  simp only [C, Tape.mk₂, bl]

def P (g r j m cs) := V g .s0 [] (ones r ++ 0 :: (ones j ++ 0 :: (ones m ++ (hdr ++ flat cs))))

section
variable {l : List Tok} {g : St → Fin 6950} (hg : Function.Injective g)
include hg

theorem nx_reach (c : Con) : RR l g (C g c) (C g (nx l c)) := by
  rcases c with ⟨_ | q, L, R⟩
  · exact RR.refl
  refine Relation.ReflTransGen.single ?_
  show (Mg l g).step ⟨some (g q), Tape.mk₂ L R⟩ = some _
  have hM : Mg l g (g q) (Tape.mk₂ L R).head =
      some ((tr l q R.headI).1.map g, ⟨(tr l q R.headI).2.1, (tr l q R.headI).2.2⟩) := by
    unfold Mg
    rw [Function.leftInverse_invFun hg q]
    rfl
  simp only [Machine.step, hM, Option.map_some, nx, C]
  rcases tr l q R.headI with ⟨q', b, _ | _⟩ <;> rfl

theorem st (n : ℕ) {c c' : Con} (h : (nx l)^[n] c = c') : RR l g (C g c) (C g c') := by
  subst h
  induction n with
  | zero => exact RR.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nx_reach hg _)

theorem skipL (s : Cm) (hs : cmt s 1 = lt s 1) (m : ℕ) (L R : List (Fin 2)) :
    RR l g (Vl g s (ones m ++ 0 :: L) R) (V g s L (0 :: (ones m ++ R))) := by
  induction m generalizing R with
  | zero => exact RR.refl
  | succ m ih =>
    have h := ih (1 :: R)
    rw [ones_c] at h
    exact (st hg 1 (by simp [nx, tr, hs, lt, ones])).trans h

theorem skipR (s : Cm) (hs : cmt s 1 = rt s 1) (m : ℕ) (L R : List (Fin 2)) :
    RR l g (V g s L (ones m ++ R)) (V g s (ones m ++ L) R) := by
  induction m generalizing L with
  | zero => exact RR.refl
  | succ m ih =>
    have h := ih (1 :: L)
    rw [ones_c] at h
    exact (st hg 1 (by simp [nx, tr, hs, rt, ones])).trans h

theorem skipZ (m : ℕ) (L R : List (Fin 2)) :
    RR l g (V g .z L (ones m ++ R)) (V g .z (List.replicate m 0 ++ L) R) := by
  induction m generalizing L with
  | zero => exact RR.refl
  | succ m ih =>
    rw [List.replicate_succ', List.append_assoc]
    exact (st hg 1 rfl).trans (ih _)

theorem crossR (c : Cell) (cs : List Cell) (L R : List (Fin 2)) :
    RR l g (V g (.x0 c) L (flat cs ++ R)) (V g (.x0 c) ((flat cs).reverse ++ L) R) := by
  induction cs generalizing L with
  | nil => exact RR.refl
  | cons q cs ih =>
    rw [flat, List.flatMap_cons, List.append_assoc, List.reverse_append, List.append_assoc]
    refine RR.trans ?_ (ih _)
    cases q <;> exact st hg 5 rfl

theorem crossL (cs : List Cell) (L R : List (Fin 2)) :
    RR l g (Vl g .y4 ((flat cs).reverse ++ L) R) (Vl g .y4 L (flat cs ++ R)) := by
  induction cs generalizing L with
  | nil => exact RR.refl
  | cons q cs ih =>
    rw [flat, List.flatMap_cons, List.append_assoc, List.reverse_append, List.append_assoc]
    refine RR.trans (ih _) ?_
    cases q <;> exact st hg 5 rfl

theorem app (c : Cell) (m : ℕ) (L : List (Fin 2)) (cs : List Cell) :
    RR l g (V g (.a3 c) L (ones m ++ (hdr ++ flat cs)))
      (Vl g .k1 (ones m ++ L) (hdr ++ flat (cs ++ [c]))) := by
  have e : flat (cs ++ [c]) = flat cs ++ cell c := by simp [flat]
  have h := crossR (l := l) hg c cs ([0, 1, 1, 1, 1, 0, 0, 0, 1, 0] ++ (ones m ++ L)) []
  have h4 : ∀ L2, RR l g (V g (.x0 c) L2 []) (Vl g .y4 L2 (cell c)) := by
    intro L2
    cases c <;> exact st hg 9 rfl
  rw [e]
  rw [List.append_nil] at h
  exact (skipR hg _ rfl m _ _).trans ((st hg 10 rfl).trans
    (h.trans ((h4 _).trans ((crossL hg cs _ _).trans (st hg 10 rfl)))))

theorem back (m j r : ℕ) (X : List (Fin 2)) :
    RR l g (Vl g .k1 (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ [0]))) X)
      (V g .s0 [] (ones r ++ 0 :: (ones j ++ 0 :: (ones m ++ X)))) :=
  (skipL hg .k1 rfl m _ _).trans ((st hg 1 rfl).trans ((skipL hg .k2 rfl j _ _).trans
    ((st hg 1 rfl).trans ((skipL hg .k3 rfl r _ _).trans
      ((st hg 1 rfl).trans (RR.of_eq (blankL g _ [] _ 1)))))))

theorem stepA (r j m : ℕ) (cs : List Cell) :
    RR l g (P g (r + 1) j m cs) (P g r j m (cs ++ [.A])) :=
  (st hg 1 rfl).trans ((skipR hg .a1 rfl r _ _).trans ((st hg 1 rfl).trans
    ((skipR hg (.a2 .A) rfl j _ _).trans ((st hg 1 rfl).trans
      ((app hg .A m _ cs).trans (back hg m j r _))))))

theorem stepU (j m : ℕ) (cs : List Cell) :
    RR l g (P g 0 (j + 5) m cs) (P g 0 (j + 4) m (cs ++ [.U])) := by
  refine (st hg 9 rfl).trans ((skipR hg (.a2 .U) rfl (j + 3) [1, 0, 0] _).trans ?_)
  rw [ones_c]
  exact (st hg 1 rfl).trans ((app hg .U m _ cs).trans (back hg m (j + 4) 0 _))

theorem stepE (c : Cell) (n m : ℕ) (cs : List Cell) :
    RR l g (V g (.a3 c) (0 :: 0 :: 0 :: List.replicate n 0) (ones m ++ (hdr ++ flat cs)))
      (P g 0 0 m (cs ++ [c])) :=
  (RR.of_eq (blankL g _ [0, 0, 0] _ n)).trans ((app hg c m _ cs).trans (back hg m 0 0 _))

def jc : ℕ → List Cell
  | 0 => []
  | 1 => [.Z]
  | 2 => [.S]
  | 3 => [.K]
  | n + 4 => List.replicate n .U ++ [.R]

theorem loopU (n m : ℕ) (cs : List Cell) :
    RR l g (P g 0 (n + 4) m cs) (P g 0 0 m (cs ++ (List.replicate n .U ++ [.R]))) := by
  induction n generalizing cs with
  | zero => exact (st hg 6 rfl).trans (stepE hg .R 3 m cs)
  | succ n ih => simpa [List.replicate_succ] using (stepU hg n m cs).trans (ih _)

theorem loopJ (j m : ℕ) (cs : List Cell) :
    RR l g (P g 0 j m cs) (P g 0 0 m (cs ++ jc j)) := by
  rcases j with _ | _ | _ | _ | n
  · simp [jc, RR.refl]
  · exact (st hg 3 rfl).trans (stepE hg .Z 0 m cs)
  · exact (st hg 4 rfl).trans (stepE hg .S 1 m cs)
  · exact (st hg 5 rfl).trans (stepE hg .K 2 m cs)
  · exact loopU hg n m cs

def tok (p : Tok) : List Cell := List.replicate p.1.1 .A ++ jc p.2.1

theorem loopT (r j m : ℕ) (cs : List Cell) :
    RR l g (P g r j m cs) (P g 0 0 m (cs ++ (List.replicate r .A ++ jc j))) := by
  induction r generalizing cs with
  | zero => exact loopJ hg j m cs
  | succ r ih =>
    have h := (stepA hg r j m cs).trans (ih _)
    rwa [List.append_assoc] at h

theorem walk (m k n : ℕ) (hk : k + m = n) (hn : n < 6001) (L R : List (Fin 2)) :
    RR l g (C g (some (.d ⟨k, by omega⟩), (ones m ++ 0 :: L).tail, (ones m ++ 0 :: L).headI :: R))
      (C g (some (.d ⟨n, hn⟩), L, 0 :: (ones m ++ R))) := by
  induction m generalizing k R with
  | zero => subst hk; exact RR.refl
  | succ m ih =>
    have h := ih (k + 1) (by omega) (1 :: R)
    rw [ones_c] at h
    exact (st hg 1 (by simp [nx, tr, sw, ones, show k + 1 < 6001 by omega])).trans h

theorem finish (m : ℕ) (hm : m < 6001) (cs : List Cell) :
    RR l g (P g 0 0 m cs) (C g (some (.d ⟨m, hm⟩), [], 0 :: (ones (m + 1) ++ (hdr ++ flat cs)))) := by
  refine (st hg 2 rfl).trans ((skipR hg .f rfl m [1, 0] _).trans ?_)
  rw [ones_c]
  have h := walk (l := l) hg m 0 m (by omega) hm [] (1 :: (hdr ++ flat cs))
  rw [ones_c] at h
  exact (st hg 2 rfl).trans h

theorem emitJ (r : Fin 4) (j : ℕ) (hj : j < 205) (R : List (Fin 2)) :
    RR l g (C g (some (.e r ⟨j, hj⟩), [], 0 :: R)) (V g (hh r.1) [] (0 :: 0 :: (ones j ++ R))) := by
  induction j generalizing R with
  | zero => exact st hg 1 rfl
  | succ j ih =>
    have h := ih (by omega) (1 :: R)
    rw [ones_c] at h
    exact (st hg 1 rfl).trans h

theorem emitR (r : Fin 4) (R : List (Fin 2)) :
    RR l g (V g (hh r.1) [] (0 :: R)) (V g .s0 [] (ones r.1 ++ R)) := by
  refine .trans ?_ (RR.of_eq (blankL g _ [] _ 1))
  fin_cases r
  exacts [st hg 1 rfl, st hg 2 rfl, st hg 3 rfl, st hg 4 rfl]

theorem fetch (m : ℕ) (hm : m < 6001) (p : Tok) (hp : l[m]? = some p) (cs : List Cell) :
    RR l g (P g 0 0 m cs) (P g 0 0 (m + 1) (cs ++ tok p)) := by
  refine (finish hg m hm cs).trans (.trans ((st hg 1 ?_).trans ((emitJ hg p.1 p.2.1 p.2.2 _).trans
    (emitR hg p.1 _))) (loopT hg p.1.1 p.2.1 (m + 1) cs))
  simp only [Function.iterate_one, nx, tr, List.headI, sw, hp, List.tail]
  rfl

theorem all (hl : l.length ≤ 6000) (m : ℕ) (hm : m ≤ l.length) :
    RR l g (P g 0 0 0 []) (P g 0 0 m ((l.take m).flatMap tok)) := by
  induction m with
  | zero => exact RR.refl
  | succ m ih =>
    have hp : l[m]? = some l[m] := List.getElem?_eq_getElem (by omega)
    rw [List.take_add_one, hp, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
    exact (ih (by omega)).trans (fetch hg m (by omega) _ hp _)

theorem start : RR l g (C g (some (.m .i0), [], [])) (P g 0 0 0 []) :=
  (st hg 12 rfl).trans (RR.of_eq ((blankL g _ [] _ 1).trans
    (blankR g _ [] [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1] 1).symm))

theorem total (hl : l.length ≤ 6000) (h0 : g (.m .i0) = default) (F : Tok → List (Fin 2))
    (hF : ∀ p, flat (tok p) = F p) :
    (Mg l g).Reaches (Machine.init []) ⟨none, Tape.mk₁ (hdr ++ l.flatMap F)⟩ := by
  simp only [Machine.init, ← h0, ← funext hF, flat, ← List.flatMap_assoc]
  refine (start hg).trans ((all hg hl _ le_rfl).trans ?_)
  rw [List.take_length]
  generalize l.flatMap tok = cs
  refine (finish hg _ (by omega) _).trans (RR.trans (b := V g .z [0] (ones (l.length + 1) ++
    (hdr ++ flat cs))) (st hg 1 ?_) ((skipZ hg _ _ _).trans ?_))
  · simp [nx, tr, sw, rt]
  rw [← List.replicate_succ']
  exact (st hg 2 rfl).trans (RR.of_eq (blankL g none [] _ (l.length + 1 + 1)))

end

theorem exists_g : ∃ g : St → Fin 6950, Function.Injective g ∧ g (.m .i0) = default := by
  let s : St → Cm ⊕ Fin 6001 ⊕ (Fin 4 × Fin 205) := fun
    | .m q => .inl q
    | .d k => .inr (.inl k)
    | .e r j => .inr (.inr (r, j))
  have hs : Function.Injective s := by
    rintro (q | k | ⟨r, j⟩) (q' | k' | ⟨r', j'⟩) h <;> simp_all [s]
  have hC : Fintype.card Cm = 125 := by decide +kernel
  have hc : Fintype.card (Cm ⊕ Fin 6001 ⊕ (Fin 4 × Fin 205)) ≤ Fintype.card (Fin 6950) := by
    simp [hC]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨Equiv.swap (f (s (.m .i0))) default ∘ f ∘ s,
    (Equiv.injective _).comp (f.injective.comp hs), by simp⟩

end OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1

open OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro l hl
  obtain ⟨g, hg, h0⟩ := exists_g
  refine ⟨Mg l g, total hg hl h0 _ fun p => ?_⟩
  rcases p with ⟨r, _ | _ | _ | _ | n, _⟩ <;> simp [flat, tok, jc, cell, List.flatMap_replicate]
