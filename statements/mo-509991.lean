import Mathlib.Data.Nat.Notation
import Mathlib.Data.Set.Defs

/-!
# MathOverflow 509991

Does `IZF_Rep` (intuitionistic Zermelo-Fraenkel set theory with the replacement scheme) prove
that `L_{omega_1^CK}` (in the Matthews-Rathjen fundamental-operation constructible hierarchy) is
a model of `IKP` (intuitionistic Kripke-Platek set theory with `Sigma_0`-collection)?

Source: https://mathoverflow.net/questions/509991
Author: James E Hanson
-/

namespace OMA.S_mo_509991

/-- First-order formulas in the language `{in, =}` of set theory with natural-number variables. -/
inductive Formula : Type
  | mem : ℕ → ℕ → Formula
  | eq : ℕ → ℕ → Formula
  | bot : Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : ℕ → Formula → Formula
  | ex : ℕ → Formula → Formula

/-- Intuitionistic negation. -/
def Formula.neg (p : Formula) : Formula := Formula.imp p Formula.bot

/-- Intuitionistic bi-implication. -/
def Formula.iff (p q : Formula) : Formula := Formula.and (Formula.imp p q) (Formula.imp q p)

/-- Bounded universal quantifier `forall x in b, p`. -/
def Formula.bAll (x b : ℕ) (p : Formula) : Formula :=
  Formula.all x (Formula.imp (Formula.mem x b) p)

/-- Bounded existential quantifier `exists x in b, p`. -/
def Formula.bEx (x b : ℕ) (p : Formula) : Formula :=
  Formula.ex x (Formula.and (Formula.mem x b) p)

/-- Maximum variable index occurring (free or bound) in a formula. -/
def Formula.maxVar : Formula → ℕ
  | mem x y => max x y
  | eq x y => max x y
  | bot => 0
  | and p q => max p.maxVar q.maxVar
  | or p q => max p.maxVar q.maxVar
  | imp p q => max p.maxVar q.maxVar
  | all x p => max x p.maxVar
  | ex x p => max x p.maxVar

/-- Free-variable occurrence predicate. -/
def Formula.HasFree (v : ℕ) : Formula → Prop
  | mem x y => v = x ∨ v = y
  | eq x y => v = x ∨ v = y
  | bot => False
  | and p q => p.HasFree v ∨ q.HasFree v
  | or p q => p.HasFree v ∨ q.HasFree v
  | imp p q => p.HasFree v ∨ q.HasFree v
  | all x p => v ≠ x ∧ p.HasFree v
  | ex x p => v ≠ x ∧ p.HasFree v

/-- Closed-sentence predicate (no free variables). -/
def Formula.IsSentence (p : Formula) : Prop := ∀ v : ℕ, ¬ p.HasFree v

/-- Variable `t` is free for `x` in `p` (substituting `t` for `x` causes no capture). -/
def Formula.FreeFor (t x : ℕ) : Formula → Prop
  | mem _ _ => True
  | eq _ _ => True
  | bot => True
  | and p q => p.FreeFor t x ∧ q.FreeFor t x
  | or p q => p.FreeFor t x ∧ q.FreeFor t x
  | imp p q => p.FreeFor t x ∧ q.FreeFor t x
  | all y p => y = x ∨ (y ≠ t ∧ p.FreeFor t x)
  | ex y p => y = x ∨ (y ≠ t ∧ p.FreeFor t x)

/-- Substitution of variable `t` for all free occurrences of variable `x`. -/
def Formula.substVar (x t : ℕ) : Formula → Formula
  | mem a b => mem (if a = x then t else a) (if b = x then t else b)
  | eq a b => eq (if a = x then t else a) (if b = x then t else b)
  | bot => bot
  | and p q => and (p.substVar x t) (q.substVar x t)
  | or p q => or (p.substVar x t) (q.substVar x t)
  | imp p q => imp (p.substVar x t) (q.substVar x t)
  | all y p => if y = x then all y p else all y (p.substVar x t)
  | ex y p => if y = x then ex y p else ex y (p.substVar x t)

/-- Universal closure over variables `0, ..., maxVar p`. -/
def Formula.univClose (p : Formula) : Formula :=
  (List.range (p.maxVar + 1)).foldr Formula.all p

/-- Finite disjunction of a list of formulas. -/
def Formula.disjList : List Formula → Formula
  | [] => Formula.bot
  | [p] => p
  | p :: ps => Formula.or p (Formula.disjList ps)

/-- Relativization of all quantifiers in `p` to membership in set variable `m`. -/
def Formula.relativize (m : ℕ) : Formula → Formula
  | mem x y => mem x y
  | eq x y => eq x y
  | bot => bot
  | and p q => and (p.relativize m) (q.relativize m)
  | or p q => or (p.relativize m) (q.relativize m)
  | imp p q => imp (p.relativize m) (q.relativize m)
  | all x p => bAll x m (p.relativize m)
  | ex x p => bEx x m (p.relativize m)

/-- Intuitionistic first-order natural deduction with equality from a theory `T`. -/
inductive Derivable (T : Set Formula) : List Formula → Formula → Prop
  | ax {ctx p} : p ∈ T → p.IsSentence → Derivable T ctx p
  | hyp {ctx p} : p ∈ ctx → Derivable T ctx p
  | botE {ctx p} : Derivable T ctx Formula.bot → Derivable T ctx p
  | andI {ctx p q} : Derivable T ctx p → Derivable T ctx q → Derivable T ctx (Formula.and p q)
  | andEL {ctx p q} : Derivable T ctx (Formula.and p q) → Derivable T ctx p
  | andER {ctx p q} : Derivable T ctx (Formula.and p q) → Derivable T ctx q
  | orIL {ctx p q} : Derivable T ctx p → Derivable T ctx (Formula.or p q)
  | orIR {ctx p q} : Derivable T ctx q → Derivable T ctx (Formula.or p q)
  | orE {ctx p q r} : Derivable T ctx (Formula.or p q) →
      Derivable T (p :: ctx) r → Derivable T (q :: ctx) r → Derivable T ctx r
  | impI {ctx p q} : Derivable T (p :: ctx) q → Derivable T ctx (Formula.imp p q)
  | impE {ctx p q} : Derivable T ctx (Formula.imp p q) → Derivable T ctx p → Derivable T ctx q
  | allI {ctx x p} : (∀ q ∈ ctx, ¬ q.HasFree x) →
      Derivable T ctx p → Derivable T ctx (Formula.all x p)
  | allE {ctx x t} {p : Formula} : p.FreeFor t x →
      Derivable T ctx (Formula.all x p) → Derivable T ctx (p.substVar x t)
  | exI {ctx x t} {p : Formula} : p.FreeFor t x →
      Derivable T ctx (p.substVar x t) → Derivable T ctx (Formula.ex x p)
  | exE {ctx x p q} : (∀ r ∈ ctx, ¬ r.HasFree x) → ¬ q.HasFree x →
      Derivable T ctx (Formula.ex x p) → Derivable T (p :: ctx) q → Derivable T ctx q
  | eqRefl {ctx} (x : ℕ) : Derivable T ctx (Formula.eq x x)
  | eqSubst {ctx x a b} {p : Formula} : p.FreeFor a x → p.FreeFor b x →
      Derivable T ctx (Formula.eq a b) → Derivable T ctx (p.substVar x a) →
      Derivable T ctx (p.substVar x b)

/-- Intuitionistic first-order provability from `T`. -/
def Provable (T : Set Formula) (p : Formula) : Prop := Derivable T [] p

/-- Bounded (`Sigma_0`) formulas in `{in, =}`. -/
inductive IsSigma0 : Formula → Prop
  | mem (x y : ℕ) : IsSigma0 (Formula.mem x y)
  | eq (x y : ℕ) : IsSigma0 (Formula.eq x y)
  | bot : IsSigma0 Formula.bot
  | and {p q} : IsSigma0 p → IsSigma0 q → IsSigma0 (Formula.and p q)
  | or {p q} : IsSigma0 p → IsSigma0 q → IsSigma0 (Formula.or p q)
  | imp {p q} : IsSigma0 p → IsSigma0 q → IsSigma0 (Formula.imp p q)
  | bAll {x b p} : x ≠ b → IsSigma0 p → IsSigma0 (Formula.bAll x b p)
  | bEx {x b p} : x ≠ b → IsSigma0 p → IsSigma0 (Formula.bEx x b p)

/-- Empty set, von Neumann `1`, successor `x union {x}`, inductive sets, and smallest `omega`. -/
def isEmptyF (x : ℕ) : Formula := Formula.bAll (x + 1) x Formula.bot

/-- Formula asserting that `x` is the von Neumann ordinal `1 = {empty}`. -/
def isOneF (x : ℕ) : Formula :=
  Formula.and (Formula.bEx (x + 1) x (isEmptyF (x + 1)))
    (Formula.bAll (x + 1) x (isEmptyF (x + 1)))

/-- Formula asserting that `s` is the ordinal successor `x union {x}`. -/
def isSuccF (s x : ℕ) : Formula :=
  let z := max s x + 1
  Formula.all z (Formula.iff (Formula.mem z s) (Formula.or (Formula.mem z x) (Formula.eq z x)))

/-- Formula asserting that `a` contains `empty` and is closed under successor. -/
def isInductiveF (a : ℕ) : Formula :=
  Formula.and (Formula.bEx (a + 1) a (isEmptyF (a + 1)))
    (Formula.bAll (a + 1) a (Formula.bEx (a + 2) a (isSuccF (a + 2) (a + 1))))

/-- Formula asserting that `w` is the smallest inductive set `omega`. -/
def isOmegaF (w : ℕ) : Formula :=
  Formula.and (isInductiveF w)
    (Formula.all (w + 1)
      (Formula.imp (isInductiveF (w + 1)) (Formula.bAll (w + 2) w (Formula.mem (w + 2) (w + 1)))))

/-- Axioms and schemes of `IZF_Rep` and of `IKP` (Matthews-Rathjen Definition 2.4). -/
def axExt : Formula :=
  Formula.all 0 (Formula.all 1
    (Formula.imp (Formula.all 2 (Formula.iff (Formula.mem 2 0) (Formula.mem 2 1)))
      (Formula.eq 0 1)))

/-- Axiom of Empty Set. -/
def axEmpty : Formula := Formula.ex 0 (isEmptyF 0)

/-- Axiom of Pairing. -/
def axPair : Formula :=
  Formula.all 0 (Formula.all 1 (Formula.ex 2 (Formula.all 3
    (Formula.iff (Formula.mem 3 2) (Formula.or (Formula.eq 3 0) (Formula.eq 3 1))))))

/-- Axiom of Unions. -/
def axUnion : Formula :=
  Formula.all 0 (Formula.ex 1 (Formula.all 2
    (Formula.iff (Formula.mem 2 1) (Formula.bEx 3 0 (Formula.mem 2 3)))))

/-- Axiom of Power Set. -/
def axPow : Formula :=
  Formula.all 0 (Formula.ex 1 (Formula.all 2
    (Formula.iff (Formula.mem 2 1) (Formula.bAll 3 2 (Formula.mem 3 0)))))

/-- Axiom of Infinity. -/
def axInf : Formula := Formula.ex 0 (isInductiveF 0)

/-- Axiom of Strong Infinity (existence of the smallest inductive set). -/
def axStrongInf : Formula := Formula.ex 0 (isOmegaF 0)

/-- Set Induction (`in`-induction) axiom instance for `p` on variable `x`. -/
def axSetInd (x : ℕ) (p : Formula) : Formula :=
  let y := max x p.maxVar + 1
  Formula.univClose
    (Formula.imp (Formula.all x (Formula.imp (Formula.bAll y x (p.substVar x y)) p))
      (Formula.all x p))

/-- Separation axiom instance for `p` on element variable `z`. -/
def axSep (z : ℕ) (p : Formula) : Formula :=
  let a := max z p.maxVar + 1
  let s := max z p.maxVar + 2
  Formula.univClose
    (Formula.all a (Formula.ex s (Formula.all z
      (Formula.iff (Formula.mem z s) (Formula.and (Formula.mem z a) p)))))

/-- Replacement axiom instance for functional formula `p(x, y)`. -/
def axRep (x y : ℕ) (p : Formula) : Formula :=
  let base := max (max x y) p.maxVar
  let a := base + 1
  let b := base + 2
  let y' := base + 3
  Formula.univClose
    (Formula.all a (Formula.imp
      (Formula.bAll x a (Formula.ex y
        (Formula.and p (Formula.all y' (Formula.imp (p.substVar y y') (Formula.eq y' y))))))
      (Formula.ex b (Formula.bAll x a (Formula.bEx y b p)))))

/-- Collection axiom instance for relation formula `p(x, y)`. -/
def axCol (x y : ℕ) (p : Formula) : Formula :=
  let base := max (max x y) p.maxVar
  let a := base + 1
  let b := base + 2
  Formula.univClose
    (Formula.all a (Formula.imp
      (Formula.bAll x a (Formula.ex y p))
      (Formula.ex b (Formula.bAll x a (Formula.bEx y b p)))))

/-- `IZF_Rep`: intuitionistic Zermelo-Fraenkel set theory with the replacement scheme. -/
def IZFRep : Set Formula :=
  { p | p = axExt ∨ p = axEmpty ∨ p = axPair ∨ p = axUnion ∨ p = axPow ∨ p = axInf ∨
        (∃ x q, p = axSetInd x q) ∨ (∃ z q, p = axSep z q) ∨
        (∃ x y q, x ≠ y ∧ p = axRep x y q) }

/-- `IKP`: intuitionistic Kripke-Platek set theory with `Sigma_0`-collection (Def. 2.4). -/
def IKP : Set Formula :=
  { p | p = axExt ∨ p = axEmpty ∨ p = axPair ∨ p = axUnion ∨ p = axStrongInf ∨
        (∃ x q, p = axSetInd x q) ∨ (∃ z q, IsSigma0 q ∧ p = axSep z q) ∨
        (∃ x y q, x ≠ y ∧ IsSigma0 q ∧ p = axCol x y q) }

/-- Kuratowski ordered pairs, right-nested triples, and total single-valued functions. -/
def isSingletonF (s a : ℕ) : Formula :=
  let z := max s a + 1
  Formula.all z (Formula.iff (Formula.mem z s) (Formula.eq z a))

/-- Formula asserting that `s = {a, b}`. -/
def isUPairF (s a b : ℕ) : Formula :=
  let z := max (max s a) b + 1
  Formula.all z (Formula.iff (Formula.mem z s) (Formula.or (Formula.eq z a) (Formula.eq z b)))

/-- Formula asserting that `p` is the Kuratowski ordered pair `{{a}, {a, b}}`. -/
def isKPairF (p a b : ℕ) : Formula :=
  let s := max (max p a) b + 1
  Formula.all s (Formula.iff (Formula.mem s p) (Formula.or (isSingletonF s a) (isUPairF s a b)))

/-- Formula asserting that `t` is the right-nested triple `(u, (v, w))`. -/
def isKTripleF (t u v w : ℕ) : Formula :=
  let q := max (max t u) (max v w) + 1
  Formula.ex q (Formula.and (isKPairF q v w) (isKPairF t u q))

/-- Formula asserting that `(a, b) in f`. -/
def hasPairF (f a b : ℕ) : Formula :=
  Formula.bEx (max (max f a) b + 1) f (isKPairF (max (max f a) b + 1) a b)

/-- Formula asserting that `(a, (b, c)) in e`. -/
def hasTripleF (e a b c : ℕ) : Formula :=
  let t := max (max e a) (max b c) + 1
  Formula.bEx t e (isKTripleF t a b c)

/-- Formula asserting that `f` is a total single-valued function with domain `d`. -/
def isFuncOnF (f d : ℕ) : Formula :=
  let p := max f d + 1
  let a := max f d + 2
  let b := max f d + 3
  let b' := max f d + 4
  Formula.and
    (Formula.bAll p f (Formula.bEx a d (Formula.ex b (isKPairF p a b))))
    (Formula.and
      (Formula.bAll a d (Formula.ex b (hasPairF f a b)))
      (Formula.bAll a d (Formula.all b (Formula.all b'
        (Formula.imp (Formula.and (hasPairF f a b) (hasPairF f a b')) (Formula.eq b b'))))))

/-- The thirteen fundamental operations of Matthews-Rathjen Definition 4.2 (`z = F_i(x, y)`). -/
def fundOpList (z x y : ℕ) : List Formula :=
  let w := max (max z x) y + 1
  let u := max (max z x) y + 2
  let v := max (max z x) y + 3
  let t := max (max z x) y + 4
  [ Formula.all w (Formula.iff (Formula.mem w z) (Formula.or (Formula.eq w x) (Formula.eq w y))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.and (Formula.mem w x) (Formula.bAll v y (Formula.mem w v)))),
    Formula.all w (Formula.iff (Formula.mem w z) (Formula.bEx v x (Formula.mem w v))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.and (Formula.mem w x) (Formula.neg (Formula.mem w y)))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.bEx u x (Formula.bEx v y (isKPairF w u v)))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.and (Formula.mem w x)
        (Formula.ex u (Formula.ex v
          (Formula.and (isKPairF y u v) (Formula.imp (Formula.mem w u) (Formula.mem w v))))))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.bEx t y (Formula.all u (Formula.iff (Formula.mem u w) (hasPairF x t u))))),
    Formula.all w (Formula.iff (Formula.mem w z) (Formula.ex v (hasPairF x w v))),
    Formula.all w (Formula.iff (Formula.mem w z) (Formula.ex u (hasPairF x u w))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.ex u (Formula.ex v (Formula.and (hasPairF x u v)
        (Formula.bEx t y (isKTripleF w u v t)))))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.ex u (Formula.ex v (Formula.and (hasPairF x u v)
        (Formula.bEx t y (isKTripleF w u t v)))))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.bEx v y (Formula.bEx u x (Formula.and (isKPairF w v u) (Formula.eq u v))))),
    Formula.all w (Formula.iff (Formula.mem w z)
      (Formula.bEx v y (Formula.bEx u x (Formula.and (isKPairF w v u) (Formula.mem u v))))) ]

/-- One-step closure `D(b) = E(b union {b})`, full closure `Def(b)`, and `L_a` (Def. 5.11). -/
def isStepDF (d b : ℕ) : Formula :=
  let b' := max d b + 1
  let z := max d b + 2
  let x := max d b + 3
  let y := max d b + 4
  Formula.ex b' (Formula.and (isSuccF b' b)
    (Formula.all z (Formula.iff (Formula.mem z d)
      (Formula.or (Formula.mem z b')
        (Formula.bEx x b' (Formula.bEx y b' (Formula.disjList (fundOpList z x y))))))))

/-- Formula asserting that `d = Def(b) = union_{n in omega} D^n(b)`. -/
def isDefF (d b : ℕ) : Formula :=
  let base := max d b
  let w := base + 1
  let g := base + 2
  let n := base + 3
  let s := base + 4
  let u := base + 5
  let v := base + 6
  let z := base + 7
  Formula.ex w (Formula.and (isOmegaF w)
    (Formula.ex g (Formula.and (isFuncOnF g w)
      (Formula.and (Formula.bAll n w (Formula.imp (isEmptyF n) (hasPairF g n b)))
        (Formula.and
          (Formula.bAll n w (Formula.bAll s w (Formula.all u (Formula.all v
            (Formula.imp (Formula.and (isSuccF s n)
              (Formula.and (hasPairF g n u) (hasPairF g s v))) (isStepDF v u))))))
          (Formula.all z (Formula.iff (Formula.mem z d)
            (Formula.bEx n w (Formula.ex u (Formula.and (hasPairF g n u)
              (Formula.mem z u)))))))))))

/-- Formula asserting that `x` is a transitive set. -/
def isTransF (x : ℕ) : Formula :=
  Formula.bAll (x + 1) x (Formula.bAll (x + 2) (x + 1) (Formula.mem (x + 2) x))

/-- Formula asserting that `a` is an ordinal (transitive set of transitive sets). -/
def isOrdinalF (a : ℕ) : Formula :=
  Formula.and (isTransF a) (Formula.bAll (a + 1) a (isTransF (a + 1)))

/-- Formula asserting that `m = L_a` in the Matthews-Rathjen hierarchy (Def. 5.11). -/
def isLStageF (a m : ℕ) : Formula :=
  let base := max a m
  let h := base + 1
  let b := base + 2
  let c := base + 3
  let lb := base + 4
  let lc := base + 5
  let dc := base + 6
  let z := base + 7
  Formula.and (isOrdinalF a)
    (Formula.ex h (Formula.and (isFuncOnF h a)
      (Formula.and
        (Formula.bAll b a (Formula.all lb (Formula.imp (hasPairF h b lb)
          (Formula.all z (Formula.iff (Formula.mem z lb)
            (Formula.bEx c b (Formula.ex lc (Formula.ex dc
              (Formula.and (hasPairF h c lc)
                (Formula.and (isDefF dc lc) (Formula.mem z dc)))))))))))
        (Formula.all z (Formula.iff (Formula.mem z m)
          (Formula.bEx b a (Formula.ex lb (Formula.ex dc
            (Formula.and (hasPairF h b lb)
              (Formula.and (isDefF dc lb) (Formula.mem z dc)))))))))))

/-- Internal arithmetic and partial recursive function evaluation on `omega`. -/
def isNatAddF (w a b c : ℕ) : Formula :=
  let base := max (max w a) (max b c)
  let f := base + 1
  let n := base + 2
  let s := base + 3
  let u := base + 4
  let v := base + 5
  Formula.ex f (Formula.and (isFuncOnF f w)
    (Formula.and (Formula.bAll n w (Formula.imp (isEmptyF n) (hasPairF f n a)))
      (Formula.and
        (Formula.bAll n w (Formula.bAll s w (Formula.bAll u w (Formula.bAll v w
          (Formula.imp (Formula.and (isSuccF s n)
            (Formula.and (hasPairF f n u) (isSuccF v u))) (hasPairF f s v))))))
        (hasPairF f b c))))

/-- Formula asserting `a * b = c` on `w = omega` by primitive recursion. -/
def isNatMulF (w a b c : ℕ) : Formula :=
  let base := max (max w a) (max b c)
  let f := base + 1
  let n := base + 2
  let s := base + 3
  let u := base + 4
  let v := base + 5
  Formula.ex f (Formula.and (isFuncOnF f w)
    (Formula.and (Formula.bAll n w (Formula.imp (isEmptyF n) (hasPairF f n n)))
      (Formula.and
        (Formula.bAll n w (Formula.bAll s w (Formula.bAll u w (Formula.bAll v w
          (Formula.imp (Formula.and (isSuccF s n)
            (Formula.and (hasPairF f n u) (isNatAddF w u a v))) (hasPairF f s v))))))
        (hasPairF f b c))))

/-- Formula asserting `q = pair(a, b)` (Rosenberg-Strong pairing) on `w = omega`. -/
def isNatPairF (w a b q : ℕ) : Formula :=
  let sq := max (max w a) (max b q) + 1
  let t := max (max w a) (max b q) + 2
  Formula.or
    (Formula.and (Formula.mem a b)
      (Formula.bEx sq w (Formula.and (isNatMulF w b b sq) (isNatAddF w sq a q))))
    (Formula.and (Formula.or (Formula.mem b a) (Formula.eq a b))
      (Formula.bEx sq w (Formula.bEx t w (Formula.and (isNatMulF w a a sq)
        (Formula.and (isNatAddF w sq a t) (isNatAddF w t b q))))))

/-- Formula asserting that `x` is the `k`-th finite von Neumann ordinal. -/
def isConstNatF : ℕ → ℕ → Formula
  | 0, x => isEmptyF x
  | k + 1, x => Formula.ex (x + 1) (Formula.and (isConstNatF k (x + 1)) (isSuccF x (x + 1)))

/-- Formula asserting `c = 4 * k + r` on `w = omega`. -/
def isFourPlusF (w k r c : ℕ) : Formula :=
  let f4 := max (max w k) c + 1
  let fk := max (max w k) c + 2
  let vr := max (max w k) c + 3
  Formula.bEx f4 w (Formula.bEx fk w (Formula.bEx vr w
    (Formula.and (isConstNatF 4 f4) (Formula.and (isConstNatF r vr)
      (Formula.and (isNatMulF w f4 k fk) (isNatAddF w fk vr c))))))

/-- Inductive closure of `e` under the partial recursive code evaluation rules on `omega`. -/
def isEvalClosedF (w e : ℕ) : Formula :=
  let base := max w e
  let c := base + 1
  let cf := base + 2
  let cg := base + 3
  let p := base + 4
  let x := base + 5
  let a := base + 6
  let b := base + 7
  let q := base + 8
  let n := base + 9
  let s := base + 10
  let y := base + 11
  let z := base + 12
  let x' := base + 13
  let cZero := Formula.bAll c w (Formula.bAll x w
    (Formula.imp (isConstNatF 0 c) (hasTripleF e c x c)))
  let cSucc := Formula.bAll c w (Formula.bAll x w (Formula.bAll y w
    (Formula.imp (Formula.and (isConstNatF 1 c) (isSuccF y x)) (hasTripleF e c x y))))
  let cLeft := Formula.bAll c w (Formula.bAll a w (Formula.bAll b w (Formula.bAll x w
    (Formula.imp (Formula.and (isConstNatF 2 c) (isNatPairF w a b x)) (hasTripleF e c x a)))))
  let cRight := Formula.bAll c w (Formula.bAll a w (Formula.bAll b w (Formula.bAll x w
    (Formula.imp (Formula.and (isConstNatF 3 c) (isNatPairF w a b x)) (hasTripleF e c x b)))))
  let cPair := Formula.bAll cf w (Formula.bAll cg w (Formula.bAll p w (Formula.bAll c w
    (Formula.bAll x w (Formula.bAll a w (Formula.bAll b w (Formula.bAll q w
      (Formula.imp (Formula.and (isNatPairF w cf cg p) (Formula.and (isFourPlusF w p 4 c)
        (Formula.and (hasTripleF e cf x a) (Formula.and (hasTripleF e cg x b)
          (isNatPairF w a b q))))) (hasTripleF e c x q)))))))))
  let cComp := Formula.bAll cf w (Formula.bAll cg w (Formula.bAll p w (Formula.bAll c w
    (Formula.bAll x w (Formula.bAll a w (Formula.bAll b w
      (Formula.imp (Formula.and (isNatPairF w cf cg p) (Formula.and (isFourPlusF w p 5 c)
        (Formula.and (hasTripleF e cg x a) (hasTripleF e cf a b)))) (hasTripleF e c x b))))))))
  let cPrec0 := Formula.bAll cf w (Formula.bAll cg w (Formula.bAll p w (Formula.bAll c w
    (Formula.bAll a w (Formula.bAll n w (Formula.bAll x w (Formula.bAll y w
      (Formula.imp (Formula.and (isNatPairF w cf cg p) (Formula.and (isFourPlusF w p 6 c)
        (Formula.and (isEmptyF n) (Formula.and (isNatPairF w a n x) (hasTripleF e cf a y)))))
        (hasTripleF e c x y)))))))))
  let cPrecS := Formula.bAll cf w (Formula.bAll cg w (Formula.bAll p w (Formula.bAll c w
    (Formula.bAll a w (Formula.bAll n w (Formula.bAll s w (Formula.bAll x w
      (Formula.bAll x' w (Formula.bAll y w (Formula.bAll z w (Formula.bAll q w (Formula.bAll b w
        (Formula.imp (Formula.and (isNatPairF w cf cg p) (Formula.and (isFourPlusF w p 6 c)
          (Formula.and (isSuccF s n) (Formula.and (isNatPairF w a n x)
            (Formula.and (isNatPairF w a s x') (Formula.and (hasTripleF e c x y)
              (Formula.and (isNatPairF w n y q) (Formula.and (isNatPairF w a q b)
                (hasTripleF e cg b z))))))))) (hasTripleF e c x' z))))))))))))))
  let cRfind0 := Formula.bAll cf w (Formula.bAll c w (Formula.bAll a w (Formula.bAll n w
    (Formula.bAll x w (Formula.bAll y w
      (Formula.imp (Formula.and (isFourPlusF w cf 7 c) (Formula.and (isNatPairF w a n x)
        (Formula.and (isEmptyF y) (hasTripleF e cf x y)))) (hasTripleF e c x n)))))))
  let cRfindS := Formula.bAll cf w (Formula.bAll c w (Formula.bAll a w (Formula.bAll n w
    (Formula.bAll s w (Formula.bAll x w (Formula.bAll x' w (Formula.bAll b w
      (Formula.bAll y w (Formula.bAll z w
        (Formula.imp (Formula.and (isFourPlusF w cf 7 c) (Formula.and (isSuccF s n)
          (Formula.and (isNatPairF w a n x) (Formula.and (isNatPairF w a s x')
            (Formula.and (isSuccF y b) (Formula.and (hasTripleF e cf x y)
              (hasTripleF e c x' z))))))) (hasTripleF e c x z)))))))))))
  Formula.and cZero (Formula.and cSucc (Formula.and cLeft (Formula.and cRight
    (Formula.and cPair (Formula.and cComp (Formula.and cPrec0
      (Formula.and cPrecS (Formula.and cRfind0 cRfindS))))))))

/-- Formula asserting that `e` is the least evaluation-closed set on `w = omega`. -/
def isLeastEvalF (w e : ℕ) : Formula :=
  let e' := max w e + 1
  let t := max w e + 2
  let c := max w e + 3
  let x := max w e + 4
  let y := max w e + 5
  Formula.and
    (Formula.bAll t e (Formula.bEx c w (Formula.bEx x w (Formula.bEx y w (isKTripleF t c x y)))))
    (Formula.and (isEvalClosedF w e)
      (Formula.all e' (Formula.imp (isEvalClosedF w e') (Formula.bAll t e (Formula.mem t e')))))

/-- Computably decidable subsets of `omega`, binary relations on `omega`, computable ordinals,
and the Church-Kleene ordinal `omega_1^CK` (union of all computable ordinals). -/
def isDecidableSetF (w x : ℕ) : Formula :=
  let base := max w x
  let e := base + 1
  let c := base + 2
  let n := base + 3
  let y := base + 4
  Formula.and (Formula.bAll n x (Formula.mem n w))
    (Formula.ex e (Formula.and (isLeastEvalF w e)
      (Formula.bEx c w (Formula.and
        (Formula.bAll n w (Formula.or
          (Formula.bEx y w (Formula.and (isOneF y) (hasTripleF e c n y)))
          (Formula.bEx y w (Formula.and (isEmptyF y) (hasTripleF e c n y)))))
        (Formula.bAll n w (Formula.iff (Formula.mem n x)
          (Formula.bEx y w (Formula.and (isOneF y) (hasTripleF e c n y)))))))))

/-- Formula asserting that `r <= w x w` is a computably decidable relation. -/
def isDecidableRelF (w r : ℕ) : Formula :=
  let base := max w r
  let e := base + 1
  let c := base + 2
  let p := base + 3
  let m := base + 4
  let n := base + 5
  let q := base + 6
  let y := base + 7
  Formula.and (Formula.bAll p r (Formula.bEx m w (Formula.bEx n w (isKPairF p m n))))
    (Formula.ex e (Formula.and (isLeastEvalF w e)
      (Formula.bEx c w (Formula.bAll m w (Formula.bAll n w (Formula.bAll q w
        (Formula.imp (isNatPairF w m n q)
          (Formula.and
            (Formula.or
              (Formula.bEx y w (Formula.and (isOneF y) (hasTripleF e c q y)))
              (Formula.bEx y w (Formula.and (isEmptyF y) (hasTripleF e c q y))))
            (Formula.iff (hasPairF r m n)
              (Formula.bEx y w (Formula.and (isOneF y) (hasTripleF e c q y))))))))))))

/-- Formula asserting that `f` is an order isomorphism `(x, r) -> (a, in)`. -/
def isOrderIsoF (x r a f : ℕ) : Formula :=
  let base := max (max x r) (max a f)
  let m := base + 1
  let n := base + 2
  let u := base + 3
  let v := base + 4
  Formula.and (isFuncOnF f x)
    (Formula.and (Formula.bAll n x (Formula.all u (Formula.imp (hasPairF f n u) (Formula.mem u a))))
      (Formula.and
        (Formula.bAll m x (Formula.bAll n x (Formula.all u
          (Formula.imp (Formula.and (hasPairF f m u) (hasPairF f n u)) (Formula.eq m n)))))
        (Formula.and
          (Formula.bAll u a (Formula.bEx n x (hasPairF f n u)))
          (Formula.bAll m x (Formula.bAll n x (Formula.all u (Formula.all v
            (Formula.imp (Formula.and (hasPairF f m u) (hasPairF f n v))
              (Formula.iff (hasPairF r m n) (Formula.mem u v))))))))))

/-- Formula asserting that `a` is a computable ordinal. -/
def isComputableOrdF (a : ℕ) : Formula :=
  let w := a + 1
  let x := a + 2
  let r := a + 3
  let f := a + 4
  Formula.and (isOrdinalF a)
    (Formula.ex w (Formula.and (isOmegaF w)
      (Formula.ex x (Formula.ex r (Formula.ex f
        (Formula.and (isDecidableSetF w x)
          (Formula.and (isDecidableRelF w r) (isOrderIsoF x r a f))))))))

/-- Formula asserting that `t = omega_1^CK`, the union of all computable ordinals. -/
def isOmega1CKF (t : ℕ) : Formula :=
  let b := t + 1
  let a := t + 2
  Formula.all b (Formula.iff (Formula.mem b t)
    (Formula.ex a (Formula.and (isComputableOrdF a) (Formula.mem b a))))

/-- Sentence asserting that `L_{omega_1^CK}` satisfies the closed sentence `p`. -/
def lOmega1CKModels (p : Formula) : Formula :=
  let t := p.maxVar + 1
  let m := p.maxVar + 2
  Formula.all t (Formula.imp (isOmega1CKF t)
    (Formula.all m (Formula.imp (isLStageF t m) (p.relativize m))))

/-- Does `IZF_Rep` prove that `L_{omega_1^CK}` is a model of `IKP` (with `Sigma_0`-collection)? -/
theorem main : ∀ p ∈ IKP, Provable IZFRep (lOmega1CKModels p) := by
  sorry

end OMA.S_mo_509991
