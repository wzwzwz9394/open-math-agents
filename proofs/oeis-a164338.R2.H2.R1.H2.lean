import OMAReductions.R_oeis_a164338_R2_H2_R1

-- Step oeis-a164338.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a164338.R2.H2.R1

namespace OMA_H2_Aux

open OMA.S_oeis_a164338

inductive Cap : Type
  | c0 | c1 | c2
  deriving DecidableEq

structure State8 : Type where
  x0 : Cap
  x1 : Cap
  x2 : Cap
  x3 : Cap
  x4 : Cap
  x5 : Cap
  x6 : Cap
  x7 : Cap
  deriving DecidableEq

def emptyS : State8 := ⟨.c0, .c0, .c0, .c0, .c0, .c0, .c0, .c0⟩

def capOf : ℕ → Cap
  | 0 => .c0
  | 1 => .c1
  | _ => .c2

def capAdd : Cap → ℕ → Cap
  | c, 0 => c
  | .c0, 1 => .c1
  | _, _ => .c2

def capLe : Cap → Cap → Bool
  | .c0, _ => true
  | .c1, .c0 => false
  | .c1, _ => true
  | .c2, .c2 => true
  | .c2, _ => false

def stateLe (s t : State8) : Bool :=
  capLe s.x0 t.x0 && capLe s.x1 t.x1 && capLe s.x2 t.x2 && capLe s.x3 t.x3 &&
  capLe s.x4 t.x4 && capLe s.x5 t.x5 && capLe s.x6 t.x6 && capLe s.x7 t.x7

def addD3 (s : State8) (d k : ℕ) : State8 :=
  match d with
  | 1 => { s with x0 := capAdd s.x0 k }
  | 2 => { s with x1 := capAdd s.x1 k }
  | 4 => { s with x2 := capAdd s.x2 k }
  | 5 => { s with x3 := capAdd s.x3 k }
  | 6 => { s with x4 := capAdd s.x4 k }
  | 7 => { s with x5 := capAdd s.x5 k }
  | 8 => { s with x6 := capAdd s.x6 k }
  | 9 => { s with x7 := capAdd s.x7 k }
  | _ => s

def addD6 (s : State8) (d k : ℕ) : State8 :=
  match d with
  | 1 => { s with x0 := capAdd s.x0 k }
  | 2 => { s with x1 := capAdd s.x1 k }
  | 3 => { s with x2 := capAdd s.x2 k }
  | 4 => { s with x3 := capAdd s.x3 k }
  | 5 => { s with x4 := capAdd s.x4 k }
  | 7 => { s with x5 := capAdd s.x5 k }
  | 8 => { s with x6 := capAdd s.x6 k }
  | 9 => { s with x7 := capAdd s.x7 k }
  | _ => s

def addIn (isA3 : Bool) (s : State8) (d k : ℕ) : State8 :=
  if isA3 then addD3 s d k else addD6 s d k

def addOut (isA3 : Bool) (s : State8) (d k : ℕ) : State8 :=
  addIn (!isA3) s d k

def stateOfList (isA3 : Bool) (L : List ℕ) : State8 :=
  if isA3 then
    ⟨capOf (L.count 1), capOf (L.count 2), capOf (L.count 4), capOf (L.count 5),
     capOf (L.count 6), capOf (L.count 7), capOf (L.count 8), capOf (L.count 9)⟩
  else
    ⟨capOf (L.count 1), capOf (L.count 2), capOf (L.count 3), capOf (L.count 4),
     capOf (L.count 5), capOf (L.count 7), capOf (L.count 8), capOf (L.count 9)⟩

def isExc3 (s : State8) : Bool :=
  (s.x0 == .c1 && s.x1 == .c0 && s.x2 == .c2 && s.x3 == .c2 && s.x5 == .c0 && s.x6 == .c0 && s.x7 == .c0) ||
  (s.x0 == .c1 && s.x1 == .c1 && s.x3 == .c0 && s.x4 == .c0 && s.x5 == .c0 && s.x6 == .c0 && s.x7 == .c0)

def pot3 (s : State8) : ℕ :=
  match s.x5 with
  | .c0 => match s.x6 with
    | .c0 => match s.x7 with
      | .c0 => match s.x0 with
        | .c0 => 3
        | .c1 => match s.x4 with
          | .c0 => match s.x3 with
            | .c0 => match s.x2 with
              | .c0 => match s.x1 with
                | .c0 => 2
                | _ => 0
              | .c1 => 2
              | .c2 => match s.x1 with
                | .c1 => 0
                | _ => 1
            | .c1 => 2
            | .c2 => match s.x1 with
              | .c0 => match s.x2 with
                | .c0 => 2
                | .c1 => 1
                | .c2 => 0
              | _ => 2
          | .c1 => 2
          | .c2 => match s.x1 with
            | .c0 => match s.x2 with
              | .c2 => match s.x3 with
                | .c0 => 2
                | .c1 => 1
                | .c2 => 0
              | _ => 2
            | _ => 2
        | .c2 => match s.x1 with
          | .c2 => match s.x3 with
            | .c0 => match s.x4 with
              | .c0 => match s.x2 with
                | .c0 => 0
                | .c1 => 2
                | .c2 => 1
              | _ => 2
            | _ => 2
          | _ => 2
      | .c1 => match s.x2 with
        | .c0 => match s.x3 with
          | .c0 => match s.x4 with
            | .c0 => match s.x1 with
              | .c2 => match s.x0 with
                | .c0 => 4
                | .c1 => 3
                | .c2 => 2
              | _ => match s.x0 with
                | .c2 => 2
                | _ => 3
            | _ => 3
          | _ => 3
        | _ => 3
      | .c2 => match s.x0 with
        | .c2 => match s.x2 with
          | .c0 => match s.x3 with
            | .c0 => match s.x4 with
              | .c0 => 2
              | _ => 3
            | _ => 3
          | _ => 3
        | _ => 3
    | .c1 => match s.x3 with
      | .c0 => match s.x4 with
        | .c0 => match s.x7 with
          | .c0 => 3
          | .c1 => match s.x0 with
            | .c2 => match s.x2 with
              | .c0 => 2
              | _ => 3
            | _ => 3
          | .c2 => match s.x0 with
            | .c0 => match s.x1 with
              | .c0 => match s.x2 with
                | .c0 => 3
                | _ => 2
              | .c1 => match s.x2 with
                | .c1 => 3
                | _ => 2
              | .c2 => match s.x2 with
                | .c0 => 2
                | _ => 3
            | .c1 => match s.x1 with
              | .c2 => match s.x2 with
                | .c0 => 2
                | _ => 3
              | _ => 3
            | .c2 => match s.x2 with
              | .c0 => 2
              | _ => 3
        | _ => 3
      | _ => 3
    | .c2 => match s.x3 with
      | .c0 => match s.x4 with
        | .c0 => match s.x7 with
          | .c0 => 3
          | .c1 => match s.x2 with
            | .c0 => match s.x1 with
              | .c1 => match s.x0 with
                | .c1 => 3
                | _ => 2
              | _ => match s.x0 with
                | .c2 => 2
                | _ => 3
            | _ => match s.x0 with
              | .c0 => match s.x1 with
                | .c0 => 2
                | _ => 3
              | _ => 3
          | .c2 => match s.x0 with
            | .c0 => match s.x1 with
              | .c0 => match s.x2 with
                | .c0 => 3
                | _ => 2
              | .c1 => match s.x2 with
                | .c1 => 3
                | _ => 2
              | .c2 => match s.x2 with
                | .c0 => 2
                | _ => 3
            | .c1 => match s.x1 with
              | .c2 => match s.x2 with
                | .c0 => 2
                | _ => 3
              | _ => 3
            | .c2 => match s.x2 with
              | .c0 => 2
              | _ => 3
        | _ => 3
      | _ => 3
  | .c1 => match s.x2 with
    | .c0 => match s.x3 with
      | .c0 => match s.x4 with
        | .c0 => match s.x6 with
          | .c2 => match s.x7 with
            | .c1 => 3
            | _ => match s.x0 with
              | .c0 => match s.x1 with
                | .c1 => 2
                | _ => 3
              | .c1 => match s.x1 with
                | .c2 => 2
                | _ => 3
              | .c2 => 3
          | _ => 3
        | _ => 3
      | _ => 3
    | _ => 3
  | .c2 => match s.x2 with
    | .c0 => match s.x3 with
      | .c0 => match s.x4 with
        | .c0 => match s.x7 with
          | .c1 => match s.x0 with
            | .c0 => match s.x1 with
              | .c1 => match s.x6 with
                | .c2 => 1
                | _ => 3
              | _ => 3
            | .c1 => match s.x1 with
              | .c0 => 3
              | _ => match s.x6 with
                | .c0 => 3
                | _ => 2
            | .c2 => 3
          | _ => match s.x6 with
            | .c2 => match s.x0 with
              | .c0 => match s.x1 with
                | .c1 => 2
                | _ => 3
              | .c1 => match s.x1 with
                | .c2 => 2
                | _ => 3
              | .c2 => 3
            | _ => 3
        | _ => 3
      | _ => 3
    | _ => 3

def pot6 (s : State8) : ℕ :=
  match s.x3 with
  | .c0 => match s.x0 with
    | .c0 => match s.x1 with
      | .c0 => match s.x2 with
        | .c0 => match s.x4 with
          | .c0 => match s.x5 with
            | .c0 => match s.x7 with
              | .c0 => match s.x6 with
                | .c1 => 3
                | _ => 2
              | _ => 3
            | .c1 => 3
            | .c2 => match s.x7 with
              | .c1 => 3
              | _ => match s.x6 with
                | .c0 => 2
                | .c1 => 3
                | .c2 => 1
          | .c1 => 3
          | .c2 => match s.x7 with
            | .c0 => match s.x6 with
              | .c0 => match s.x5 with
                | .c1 => 3
                | _ => 1
              | .c1 => 3
              | .c2 => match s.x5 with
                | .c2 => 2
                | _ => 3
            | _ => 3
        | _ => 3
      | _ => 3
    | .c1 => match s.x1 with
      | .c2 => match s.x4 with
        | .c0 => match s.x2 with
          | .c1 => 3
          | _ => match s.x7 with
            | .c0 => match s.x5 with
              | .c0 => 3
              | .c1 => match s.x6 with
                | .c2 => 3
                | _ => 2
              | .c2 => match s.x6 with
                | .c1 => 2
                | _ => 3
            | .c1 => match s.x5 with
              | .c1 => 3
              | _ => match s.x6 with
                | .c0 => 3
                | _ => 2
            | .c2 => 3
        | _ => 3
      | _ => 3
    | .c2 => match s.x1 with
      | .c0 => match s.x2 with
        | .c0 => match s.x4 with
          | .c0 => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => match s.x5 with
                | .c0 => 3
                | _ => 2
              | _ => 3
            | _ => match s.x7 with
              | .c0 => match s.x5 with
                | .c0 => 3
                | _ => 2
              | _ => match s.x5 with
                | .c1 => 3
                | _ => 2
          | .c1 => 3
          | .c2 => match s.x7 with
            | .c0 => match s.x5 with
              | .c0 => 3
              | .c1 => match s.x6 with
                | .c2 => 3
                | _ => 2
              | .c2 => match s.x6 with
                | .c1 => 2
                | _ => 3
            | .c1 => match s.x5 with
              | .c1 => 3
              | _ => match s.x6 with
                | .c0 => 3
                | _ => 2
            | .c2 => 3
        | _ => 3
      | .c1 => match s.x6 with
        | .c0 => match s.x7 with
          | .c0 => match s.x2 with
            | .c0 => match s.x4 with
              | .c0 => match s.x5 with
                | .c1 => 2
                | _ => 3
              | _ => match s.x5 with
                | .c0 => 2
                | _ => 3
            | _ => match s.x4 with
              | .c0 => match s.x5 with
                | .c1 => 2
                | _ => 3
              | _ => 3
          | _ => 3
        | _ => 3
      | .c2 => match s.x4 with
        | .c0 => match s.x7 with
          | .c0 => match s.x5 with
            | .c0 => 3
            | .c1 => match s.x6 with
              | .c0 => match s.x2 with
                | .c1 => 2
                | _ => 1
              | .c1 => match s.x2 with
                | .c0 => 2
                | _ => 1
              | .c2 => match s.x2 with
                | .c0 => 2
                | _ => 3
            | .c2 => match s.x2 with
              | .c0 => 2
              | _ => match s.x6 with
                | .c1 => 1
                | _ => 3
          | .c1 => match s.x5 with
            | .c1 => 3
            | _ => match s.x6 with
              | .c0 => 3
              | _ => 2
          | .c2 => match s.x2 with
            | .c0 => match s.x5 with
              | .c1 => 3
              | _ => match s.x6 with
                | .c0 => 3
                | _ => 2
            | _ => 3
        | .c1 => match s.x2 with
          | .c0 => match s.x5 with
            | .c0 => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => 2
                | _ => 3
              | _ => 3
            | _ => 3
          | _ => 3
        | .c2 => match s.x2 with
          | .c0 => match s.x7 with
            | .c0 => match s.x6 with
              | .c0 => match s.x5 with
                | .c2 => 3
                | _ => 2
              | .c1 => match s.x5 with
                | .c0 => 3
                | _ => 2
              | .c2 => 3
            | .c1 => match s.x5 with
              | .c1 => 3
              | _ => match s.x6 with
                | .c0 => 3
                | _ => 2
            | .c2 => 3
          | _ => 3
  | .c1 => 3
  | .c2 => match s.x0 with
    | .c0 => match s.x1 with
      | .c0 => match s.x2 with
        | .c0 => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => match s.x4 with
              | .c0 => match s.x5 with
                | .c1 => 3
                | _ => 2
              | .c1 => 3
              | .c2 => match s.x5 with
                | .c0 => 0
                | .c1 => 3
                | .c2 => 2
            | _ => 3
          | _ => 3
        | _ => 3
      | _ => 3
    | _ => 3

def canReach3_0 (s : State8) : Bool :=
  match s.x2 with
  | .c0 => match s.x3 with
    | .c0 => match s.x4 with
      | .c0 => match s.x5 with
        | .c0 => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

def canReach3_1 (s : State8) : Bool :=
  match s.x4 with
  | .c0 => match s.x5 with
    | .c0 => match s.x6 with
      | .c0 => match s.x7 with
        | .c0 => match s.x0 with
          | .c2 => match s.x3 with
            | .c0 => true
            | _ => false
          | _ => match s.x1 with
            | .c0 => match s.x2 with
              | .c2 => match s.x3 with
                | .c2 => false
                | _ => true
              | _ => true
            | _ => match s.x3 with
              | .c0 => true
              | _ => false
        | .c1 => match s.x0 with
          | .c0 => match s.x2 with
            | .c0 => match s.x3 with
              | .c0 => match s.x1 with
                | .c2 => false
                | _ => true
              | _ => false
            | _ => false
          | _ => false
        | .c2 => false
      | _ => match s.x0 with
        | .c0 => match s.x2 with
          | .c0 => match s.x3 with
            | .c0 => match s.x1 with
              | .c2 => false
              | _ => match s.x7 with
                | .c2 => false
                | _ => true
            | _ => false
          | _ => false
        | _ => false
    | _ => match s.x0 with
      | .c0 => match s.x2 with
        | .c0 => match s.x3 with
          | .c0 => match s.x1 with
            | .c2 => false
            | _ => match s.x7 with
              | .c2 => false
              | _ => true
          | _ => false
        | _ => false
      | _ => false
  | _ => match s.x1 with
    | .c0 => match s.x5 with
      | .c0 => match s.x6 with
        | .c0 => match s.x7 with
          | .c0 => match s.x0 with
            | .c2 => false
            | _ => match s.x3 with
              | .c2 => false
              | _ => true
          | _ => false
        | _ => false
      | _ => false
    | _ => false

def canReach3_2 (s : State8) : Bool :=
  match s.x1 with
  | .c2 => match s.x0 with
    | .c2 => match s.x5 with
      | .c0 => match s.x2 with
        | .c0 => match s.x3 with
          | .c0 => match s.x4 with
            | .c0 => true
            | _ => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => true
                | _ => false
              | _ => false
          | _ => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
        | _ => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
      | _ => false
    | _ => match s.x2 with
      | .c0 => match s.x3 with
        | .c0 => match s.x4 with
          | .c0 => true
          | _ => match s.x5 with
            | .c0 => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => true
                | _ => false
              | _ => false
            | _ => false
        | _ => match s.x5 with
          | .c0 => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
          | _ => false
      | _ => match s.x5 with
        | .c0 => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
        | _ => false
  | _ => match s.x2 with
    | .c0 => match s.x0 with
      | .c2 => match s.x5 with
        | .c0 => match s.x3 with
          | .c0 => match s.x4 with
            | .c0 => true
            | _ => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => true
                | _ => false
              | _ => false
          | _ => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
        | _ => false
      | _ => match s.x3 with
        | .c0 => match s.x4 with
          | .c0 => true
          | _ => match s.x5 with
            | .c0 => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => true
                | _ => false
              | _ => false
            | _ => false
        | _ => match s.x5 with
          | .c0 => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
          | _ => false
    | _ => match s.x5 with
      | .c0 => match s.x0 with
        | .c0 => match s.x3 with
          | .c0 => match s.x4 with
            | .c0 => true
            | _ => match s.x6 with
              | .c0 => match s.x7 with
                | .c0 => true
                | _ => false
              | _ => false
          | _ => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
        | _ => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
      | _ => false

def canReach6_0 (s : State8) : Bool :=
  match s.x0 with
  | .c0 => match s.x1 with
    | .c0 => match s.x2 with
      | .c0 => match s.x5 with
        | .c0 => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

def canReach6_1 (s : State8) : Bool :=
  match s.x3 with
  | .c0 => match s.x0 with
    | .c0 => match s.x1 with
      | .c0 => match s.x2 with
        | .c0 => match s.x4 with
          | .c0 => true
          | _ => match s.x6 with
            | .c0 => match s.x7 with
              | .c0 => true
              | _ => false
            | _ => false
        | _ => match s.x4 with
          | .c0 => match s.x7 with
            | .c0 => match s.x6 with
              | .c2 => false
              | _ => true
            | _ => false
          | _ => false
      | _ => match s.x4 with
        | .c0 => match s.x7 with
          | .c0 => match s.x6 with
            | .c2 => false
            | _ => true
          | _ => false
        | _ => false
    | _ => match s.x4 with
      | .c0 => match s.x7 with
        | .c0 => match s.x6 with
          | .c2 => false
          | _ => true
        | _ => false
      | _ => false
  | _ => false

def canReach6_2 (s : State8) : Bool :=
  match s.x0 with
  | .c0 => match s.x1 with
    | .c0 => match s.x2 with
      | .c0 => match s.x3 with
        | .c0 => match s.x7 with
          | .c2 => match s.x4 with
            | .c0 => true
            | _ => false
          | _ => true
        | _ => match s.x6 with
          | .c0 => match s.x7 with
            | .c0 => true
            | _ => false
          | _ => false
      | _ => match s.x3 with
        | .c0 => match s.x4 with
          | .c0 => match s.x7 with
            | .c2 => false
            | _ => true
          | _ => false
        | _ => false
    | _ => match s.x3 with
      | .c0 => match s.x2 with
        | .c0 => match s.x7 with
          | .c2 => match s.x4 with
            | .c0 => true
            | _ => false
          | _ => true
        | _ => match s.x4 with
          | .c0 => match s.x7 with
            | .c2 => false
            | _ => true
          | _ => false
      | _ => false
  | _ => match s.x3 with
    | .c0 => match s.x2 with
      | .c0 => match s.x7 with
        | .c2 => match s.x4 with
          | .c0 => true
          | _ => false
        | _ => true
      | _ => match s.x4 with
        | .c0 => match s.x7 with
          | .c2 => false
          | _ => true
        | _ => false
    | _ => false
def b2n (b : Bool) : ℕ := if b then 1 else 0

def potIn (isA3 : Bool) (s : State8) : ℕ := if isA3 then pot3 s else pot6 s
def potOut (isA3 : Bool) (s : State8) : ℕ := if isA3 then pot6 s else pot3 s

def canReach (isA3 : Bool) (r : ℕ) (s : State8) : Bool :=
  if isA3 then
    match r with | 0 => canReach3_0 s | 1 => canReach3_1 s | _ => canReach3_2 s
  else
    match r with | 0 => canReach6_0 s | 1 => canReach6_1 s | _ => canReach6_2 s

-- ============================================================================
-- Section 1: Finite-domain properties of Cap, State8, pot3, pot6, canReach
-- ============================================================================

def allCap (f : Cap → Bool) : Bool := f .c0 && f .c1 && f .c2

def allS8 (f : State8 → Bool) : Bool :=
  allCap fun x0 => allCap fun x1 => allCap fun x2 => allCap fun x3 =>
  allCap fun x4 => allCap fun x5 => allCap fun x6 => allCap fun x7 =>
    f ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩

lemma of_allCap {f : Cap → Bool} (h : allCap f = true) (c : Cap) : f c = true := by
  cases c <;> simp_all [allCap]

lemma of_allS8 {f : State8 → Bool} (h : allS8 f = true) (s : State8) : f s = true := by
  rcases s with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  exact of_allCap (of_allCap (of_allCap (of_allCap (of_allCap (of_allCap (of_allCap
    (of_allCap h x0) x1) x2) x3) x4) x5) x6) x7

lemma pot3_le_four (s : State8) : pot3 s ≤ 4 := by
  have h : allS8 (fun s => decide (pot3 s ≤ 4)) = true := by decide +kernel
  exact of_decide_eq_true (of_allS8 h s)

lemma pot6_le_three (s : State8) : pot6 s ≤ 3 := by
  have h : allS8 (fun s => decide (pot6 s ≤ 3)) = true := by decide +kernel
  exact of_decide_eq_true (of_allS8 h s)

lemma pot3_le_three_of_ne (s : State8)
    (hs : s ≠ ⟨.c0, .c2, .c0, .c0, .c0, .c0, .c0, .c1⟩) : pot3 s ≤ 3 := by
  have h : allS8 (fun s =>
      decide (s = ⟨.c0, .c2, .c0, .c0, .c0, .c0, .c0, .c1⟩ ∨ pot3 s ≤ 3)) = true := by
    decide +kernel
  rcases of_decide_eq_true (of_allS8 h s) with heq | hle
  · exact absurd heq hs
  · exact hle

lemma pot3_le_three_of_c1 (s : State8) (hc : s.x0 ≠ .c0) : pot3 s ≤ 3 := by
  apply pot3_le_three_of_ne
  intro h
  rw [h] at hc
  exact hc rfl

lemma pot3_le_two_of_clean (s : State8)
    (hc : (s.x0 ≠ .c0 ∧ s.x5 = .c0 ∧ s.x6 = .c0 ∧ s.x7 = .c0) ∨
          (s.x0 = .c2 ∧ s.x2 = .c0 ∧ s.x3 = .c0 ∧ s.x4 = .c0 ∧ s.x5 = .c0 ∧ s.x7 ≠ .c0)) :
    pot3 s ≤ 2 := by
  have h : allS8 (fun s =>
      decide (((s.x0 ≠ .c0 ∧ s.x5 = .c0 ∧ s.x6 = .c0 ∧ s.x7 = .c0) ∨
        (s.x0 = .c2 ∧ s.x2 = .c0 ∧ s.x3 = .c0 ∧ s.x4 = .c0 ∧ s.x5 = .c0 ∧ s.x7 ≠ .c0)) →
        pot3 s ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (of_allS8 h s) hc

def capInc : Cap → Cap
  | .c0 => .c1
  | .c1 => .c2
  | .c2 => .c2

def monoCheck (f : State8 → Bool) : Bool :=
  allS8 fun s =>
    (!f { s with x0 := capInc s.x0 } || f s) &&
    (!f { s with x1 := capInc s.x1 } || f s) &&
    (!f { s with x2 := capInc s.x2 } || f s) &&
    (!f { s with x3 := capInc s.x3 } || f s) &&
    (!f { s with x4 := capInc s.x4 } || f s) &&
    (!f { s with x5 := capInc s.x5 } || f s) &&
    (!f { s with x6 := capInc s.x6 } || f s) &&
    (!f { s with x7 := capInc s.x7 } || f s)

lemma step_cap_mono {P : Cap → Prop} (hstep : ∀ c, P (capInc c) → P c)
    {a b : Cap} (hle : capLe a b = true) (hb : P b) : P a := by
  cases a <;> cases b
  · exact hb
  · exact hstep .c0 hb
  · exact hstep .c0 (hstep .c1 hb)
  · simp [capLe] at hle
  · exact hb
  · exact hstep .c1 hb
  · simp [capLe] at hle
  · simp [capLe] at hle
  · exact hb

lemma of_monoCheck {f : State8 → Bool} (hm : monoCheck f = true)
    {s t : State8} (hle : stateLe s t = true) (ht : f t = true) : f s = true := by
  have hall : ∀ u : State8,
      (f { u with x0 := capInc u.x0 } = true → f u = true) ∧
      (f { u with x1 := capInc u.x1 } = true → f u = true) ∧
      (f { u with x2 := capInc u.x2 } = true → f u = true) ∧
      (f { u with x3 := capInc u.x3 } = true → f u = true) ∧
      (f { u with x4 := capInc u.x4 } = true → f u = true) ∧
      (f { u with x5 := capInc u.x5 } = true → f u = true) ∧
      (f { u with x6 := capInc u.x6 } = true → f u = true) ∧
      (f { u with x7 := capInc u.x7 } = true → f u = true) := by
    intro u
    have hu := of_allS8 hm u
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all
  rcases s with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases t with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [stateLe, Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hle
  have q7 : f ⟨b0, b1, b2, b3, b4, b5, b6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, b2, b3, b4, b5, b6, c⟩ = true)
      (fun c => (hall ⟨b0, b1, b2, b3, b4, b5, b6, c⟩).2.2.2.2.2.2.2) h7 ht
  have q6 : f ⟨b0, b1, b2, b3, b4, b5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, b2, b3, b4, b5, c, a7⟩ = true)
      (fun c => (hall ⟨b0, b1, b2, b3, b4, b5, c, a7⟩).2.2.2.2.2.2.1) h6 q7
  have q5 : f ⟨b0, b1, b2, b3, b4, a5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, b2, b3, b4, c, a6, a7⟩ = true)
      (fun c => (hall ⟨b0, b1, b2, b3, b4, c, a6, a7⟩).2.2.2.2.2.1) h5 q6
  have q4 : f ⟨b0, b1, b2, b3, a4, a5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, b2, b3, c, a5, a6, a7⟩ = true)
      (fun c => (hall ⟨b0, b1, b2, b3, c, a5, a6, a7⟩).2.2.2.2.1) h4 q5
  have q3 : f ⟨b0, b1, b2, a3, a4, a5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, b2, c, a4, a5, a6, a7⟩ = true)
      (fun c => (hall ⟨b0, b1, b2, c, a4, a5, a6, a7⟩).2.2.2.1) h3 q4
  have q2 : f ⟨b0, b1, a2, a3, a4, a5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, b1, c, a3, a4, a5, a6, a7⟩ = true)
      (fun c => (hall ⟨b0, b1, c, a3, a4, a5, a6, a7⟩).2.2.1) h2 q3
  have q1 : f ⟨b0, a1, a2, a3, a4, a5, a6, a7⟩ = true :=
    step_cap_mono (P := fun c => f ⟨b0, c, a2, a3, a4, a5, a6, a7⟩ = true)
      (fun c => (hall ⟨b0, c, a2, a3, a4, a5, a6, a7⟩).2.1) h1 q2
  exact step_cap_mono (P := fun c => f ⟨c, a1, a2, a3, a4, a5, a6, a7⟩ = true)
    (fun c => (hall ⟨c, a1, a2, a3, a4, a5, a6, a7⟩).1) h0 q1

lemma canReach3_0_mono : monoCheck canReach3_0 = true := by decide +kernel
lemma canReach3_1_mono : monoCheck canReach3_1 = true := by decide +kernel
lemma canReach3_2_mono : monoCheck canReach3_2 = true := by decide +kernel
lemma canReach6_0_mono : monoCheck canReach6_0 = true := by decide +kernel
lemma canReach6_1_mono : monoCheck canReach6_1 = true := by decide +kernel
lemma canReach6_2_mono : monoCheck canReach6_2 = true := by decide +kernel

lemma canReach_of_le (isA3 : Bool) (r : ℕ) {s t : State8}
    (hle : stateLe s t = true) (ht : canReach isA3 r t = true) :
    canReach isA3 r s = true := by
  cases isA3
  · cases r with
    | zero => exact of_monoCheck canReach6_0_mono hle ht
    | succ r =>
      cases r with
      | zero => exact of_monoCheck canReach6_1_mono hle ht
      | succ _ => exact of_monoCheck canReach6_2_mono hle ht
  · cases r with
    | zero => exact of_monoCheck canReach3_0_mono hle ht
    | succ r =>
      cases r with
      | zero => exact of_monoCheck canReach3_1_mono hle ht
      | succ _ => exact of_monoCheck canReach3_2_mono hle ht

lemma canReach3_0_base : allS8 (fun s => decide (pot3 s = 0 → isExc3 s = false → canReach3_0 s = true)) = true := by decide +kernel
lemma canReach3_1_base : allS8 (fun s => decide (pot3 s = 1 → isExc3 s = false → canReach3_1 s = true)) = true := by decide +kernel
lemma canReach3_2_base : allS8 (fun s => decide (pot3 s = 2 → isExc3 s = false → canReach3_2 s = true)) = true := by decide +kernel
lemma canReach6_0_base : allS8 (fun s => decide (pot6 s = 0 → canReach6_0 s = true)) = true := by decide +kernel
lemma canReach6_1_base : allS8 (fun s => decide (pot6 s = 1 → canReach6_1 s = true)) = true := by decide +kernel
lemma canReach6_2_base : allS8 (fun s => decide (pot6 s = 2 → canReach6_2 s = true)) = true := by decide +kernel

lemma canReach_of_eq (isA3 : Bool) (r : ℕ) (hr : r ≤ 2) (s : State8)
    (hp : potIn isA3 s = r) (he : (isA3 && isExc3 s) = false) :
    canReach isA3 r s = true := by
  cases isA3
  · cases r with
    | zero => exact of_decide_eq_true (of_allS8 canReach6_0_base s) hp
    | succ r =>
      cases r with
      | zero => exact of_decide_eq_true (of_allS8 canReach6_1_base s) hp
      | succ r =>
        cases r with
        | zero => exact of_decide_eq_true (of_allS8 canReach6_2_base s) hp
        | succ _ => omega
  · simp only [Bool.true_and] at he
    cases r with
    | zero => exact of_decide_eq_true (of_allS8 canReach3_0_base s) hp he
    | succ r =>
      cases r with
      | zero => exact of_decide_eq_true (of_allS8 canReach3_1_base s) hp he
      | succ r =>
        cases r with
        | zero => exact of_decide_eq_true (of_allS8 canReach3_2_base s) hp he
        | succ _ => omega

-- ============================================================================
-- Section 2: List-count and State8 algebra
-- ============================================================================

lemma capAdd_capOf (n k : ℕ) : capAdd (capOf n) k = capOf (n + k) := by
  rcases n with _ | _ | n <;> rcases k with _ | _ | k <;>
    simp [capOf, capAdd, Nat.add_assoc]

lemma capAdd_min2 (c : Cap) (k : ℕ) : capAdd c (min k 2) = capAdd c k := by
  rcases k with _ | _ | k
  · cases c <;> rfl
  · cases c <;> rfl
  · rw [Nat.min_eq_right (by omega)]
    cases c <;> rfl

lemma capAdd_add (c : Cap) (j k : ℕ) : capAdd (capAdd c j) k = capAdd c (j + k) := by
  rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> cases c <;>
    simp [capAdd, Nat.add_assoc]

lemma capLe_capOf_of_le {m n : ℕ} (h : m ≤ n) : capLe (capOf m) (capOf n) = true := by
  rcases m with _ | _ | m
  · rfl
  · rcases n with _ | _ | n
    · omega
    · rfl
    · rfl
  · rcases n with _ | _ | n
    · omega
    · omega
    · rfl

lemma stateOfList_nil (isA3 : Bool) : stateOfList isA3 [] = emptyS := by
  cases isA3 <;> rfl

lemma stateOfList_perm {isA3 : Bool} {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    stateOfList isA3 L₁ = stateOfList isA3 L₂ := by
  cases isA3 <;> simp only [stateOfList, h.count_eq]

lemma stateLe_stateOfList_append (isA3 : Bool) (L₁ L₂ : List ℕ) :
    stateLe (stateOfList isA3 L₁) (stateOfList isA3 (L₁ ++ L₂)) = true := by
  cases isA3 <;>
    simp only [stateLe, stateOfList, List.count_append, Bool.and_eq_true] <;>
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact capLe_capOf_of_le (Nat.le_add_right _ _)

lemma count_replicate_append (L : List ℕ) (d k x : ℕ) :
    (List.replicate k d ++ L).count x = L.count x + if d = x then k else 0 := by
  rw [List.count_append, List.count_replicate]
  by_cases h : d = x
  · subst h; simp [Nat.add_comm]
  · simp [h, beq_eq_false_iff_ne.mpr h]

lemma addD3_stateOfList (L : List ℕ) (d k : ℕ) :
    addD3 (stateOfList true L) d k = stateOfList true (List.replicate k d ++ L) := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
    (simp only [addD3, stateOfList, count_replicate_append]; simp [capAdd_capOf])

lemma addD6_stateOfList (L : List ℕ) (d k : ℕ) :
    addD6 (stateOfList false L) d k = stateOfList false (List.replicate k d ++ L) := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
    (simp only [addD6, stateOfList, count_replicate_append]; simp [capAdd_capOf])

lemma addIn_stateOfList (isA3 : Bool) (L : List ℕ) (d k : ℕ) :
    addIn isA3 (stateOfList isA3 L) d k = stateOfList isA3 (List.replicate k d ++ L) := by
  cases isA3
  · exact addD6_stateOfList L d k
  · exact addD3_stateOfList L d k

lemma addOut_stateOfList (isA3 : Bool) (L : List ℕ) (d k : ℕ) :
    addOut isA3 (stateOfList (!isA3) L) d k = stateOfList (!isA3) (List.replicate k d ++ L) :=
  addIn_stateOfList (!isA3) L d k

lemma addIn_min2 (isA3 : Bool) (s : State8) (d k : ℕ) :
    addIn isA3 s d (min k 2) = addIn isA3 s d k := by
  cases isA3
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
      simp [addIn, addD6, capAdd_min2]
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
      simp [addIn, addD3, capAdd_min2]

lemma addIn_add (isA3 : Bool) (s : State8) (d j k : ℕ) :
    addIn isA3 (addIn isA3 s d j) d k = addIn isA3 s d (j + k) := by
  cases isA3
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
      simp [addIn, addD6, capAdd_add]
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
      simp [addIn, addD3, capAdd_add]

lemma addOut_min2 (isA3 : Bool) (s : State8) (d k : ℕ) :
    addOut isA3 s d (min k 2) = addOut isA3 s d k :=
  addIn_min2 (!isA3) s d k

lemma addOut_add (isA3 : Bool) (s : State8) (d j k : ℕ) :
    addOut isA3 (addOut isA3 s d j) d k = addOut isA3 s d (j + k) :=
  addIn_add (!isA3) s d j k

lemma addOut_zero (isA3 : Bool) (s : State8) (d : ℕ) :
    addOut isA3 s d 0 = s := by
  cases isA3
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> rfl
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> rfl

lemma stateOfList_replicate_med (isA3 : Bool) (k : ℕ) (L : List ℕ) :
    stateOfList isA3 (List.replicate k (if isA3 then 3 else 6) ++ L) = stateOfList isA3 L := by
  rw [← addIn_stateOfList]
  cases isA3 <;> rfl

lemma stateOfList_replicate_zero (isA3 : Bool) (k : ℕ) (L : List ℕ) :
    stateOfList isA3 (List.replicate k 0 ++ L) = stateOfList isA3 L := by
  rw [← addIn_stateOfList]
  cases isA3 <;> rfl

-- ============================================================================
-- Section 3: Connecting isExc3 to the exact two exception families of H2
-- ============================================================================

lemma sorted_eq_replicates (L : List ℕ) (hs : L.Pairwise (· ≥ ·))
    (hb : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 9) :
    L = List.replicate (L.count 9) 9 ++ List.replicate (L.count 8) 8 ++
        List.replicate (L.count 7) 7 ++ List.replicate (L.count 6) 6 ++
        List.replicate (L.count 5) 5 ++ List.replicate (L.count 4) 4 ++
        List.replicate (L.count 3) 3 ++ List.replicate (L.count 2) 2 ++
        List.replicate (L.count 1) 1 := by
  apply List.Perm.eq_of_pairwise' hs
  · simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append, List.mem_replicate,
               ge_iff_le, le_refl, or_true, true_and]
    repeat' constructor
    all_goals (intro a ha b hb; simp_all <;> omega)
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_replicate]
    by_cases h1 : 1 ≤ d ∧ d ≤ 9
    · have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have hm : d ∉ L := fun h => h1 (hb d h)
      rw [List.count_eq_zero.mpr hm]
      simp [show (1 : ℕ) ≠ d by omega, show (2 : ℕ) ≠ d by omega, show (3 : ℕ) ≠ d by omega,
            show (4 : ℕ) ≠ d by omega, show (5 : ℕ) ≠ d by omega, show (6 : ℕ) ≠ d by omega,
            show (7 : ℕ) ≠ d by omega, show (8 : ℕ) ≠ d by omega, show (9 : ℕ) ≠ d by omega]

lemma capOf_eq_c0 {n : ℕ} (h : capOf n = .c0) : n = 0 := by
  cases n with | zero => rfl | succ n => cases n <;> simp [capOf] at h

lemma capOf_eq_c1 {n : ℕ} (h : capOf n = .c1) : n = 1 := by
  cases n with | zero => simp [capOf] at h | succ n => cases n with | zero => rfl | succ _ => simp [capOf] at h

lemma capOf_eq_c2 {n : ℕ} (h : capOf n = .c2) : 2 ≤ n := by
  cases n with | zero => simp [capOf] at h | succ n => cases n with | zero => simp [capOf] at h | succ _ => omega

lemma exc_of_isExc3 (t : ℕ)
    (hs : (Nat.digits 10 t).Pairwise (· ≥ ·))
    (hpos : ∀ d ∈ Nat.digits 10 t, 0 < d)
    (hmed : ∀ p ∈ (Nat.digits 10 t).zip (Nat.digits 10 t).reverse,
      (p.1 ≤ 3 ∨ p.2 ≤ 3) ∧ (3 ≤ p.1 ∨ 3 ≤ p.2))
    (he : isExc3 (stateOfList true (Nat.digits 10 t)) = true) :
    (∃ m x z w : ℕ, Nat.digits 10 t = List.replicate w 6 ++ List.replicate (z + 2) 5 ++
      List.replicate (x + 2) 4 ++ List.replicate m 3 ++ [1]) ∨
    (∃ m x : ℕ, Nat.digits 10 t = List.replicate x 4 ++ List.replicate m 3 ++ [2, 1] ∧
      (x = 4 → 2 ≤ m)) := by
  generalize hLdef : Nat.digits 10 t = L at hs hpos hmed he ⊢
  have hb : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 9 := fun d hd => by
    rw [← hLdef] at hd
    exact ⟨hpos d (by rwa [← hLdef]), Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)⟩
  have hrep := sorted_eq_replicates L hs hb
  simp only [isExc3, stateOfList, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  · left
    have c1 := capOf_eq_c1 h1
    have c2 := capOf_eq_c0 h2
    have c4 := capOf_eq_c2 h4
    have c5 := capOf_eq_c2 h5
    have c7 := capOf_eq_c0 h7
    have c8 := capOf_eq_c0 h8
    have c9 := capOf_eq_c0 h9
    refine ⟨L.count 3, L.count 4 - 2, L.count 5 - 2, L.count 6, ?_⟩
    rw [show L.count 5 - 2 + 2 = L.count 5 by omega, show L.count 4 - 2 + 2 = L.count 4 by omega]
    conv_lhs => rw [hrep, c1, c2, c7, c8, c9]
    simp [List.append_assoc, List.replicate_one]
  · right
    have c1 := capOf_eq_c1 h1
    have c2 := capOf_eq_c1 h2
    have c5 := capOf_eq_c0 h5
    have c6 := capOf_eq_c0 h6
    have c7 := capOf_eq_c0 h7
    have c8 := capOf_eq_c0 h8
    have c9 := capOf_eq_c0 h9
    have hL : L = List.replicate (L.count 4) 4 ++ List.replicate (L.count 3) 3 ++ [2, 1] := by
      conv_lhs => rw [hrep, c1, c2, c5, c6, c7, c8, c9]
      simp [List.append_assoc, List.replicate_one]
    refine ⟨L.count 3, L.count 4, hL, ?_⟩
    intro hx4
    rw [hx4] at hL
    by_contra hlt
    push Not at hlt
    have hm : L.count 3 = 0 ∨ L.count 3 = 1 := by omega
    rcases hm with hm0 | hm1
    · rw [hm0] at hL
      have hmem : (4, 4) ∈ L.zip L.reverse := by rw [hL]; decide
      have hbad := (hmed (4, 4) hmem).1
      omega
    · rw [hm1] at hL
      have hmem : (4, 4) ∈ L.zip L.reverse := by rw [hL]; decide
      have hbad := (hmed (4, 4) hmem).1
      omega

-- ============================================================================
-- Section 4: Paired-run decomposition of good words
-- ============================================================================

def expand (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → List ℕ
  | [], c => List.replicate c a
  | (u, v, k) :: rs, c => List.replicate k u ++ expand a rs c ++ List.replicate k v

def ValidRuns (a : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, _, [] => True
  | pu, pv, (u, v, k) :: rs =>
      a ≤ u ∧ u ≤ pu ∧ pv ≤ v ∧ v ≤ a ∧ 1 ≤ v ∧
      ¬ (u = pu ∧ v = pv) ∧ ¬ (u = a ∧ v = a) ∧
      1 ≤ k ∧ ValidRuns a u v rs

def WeakValidRuns (a : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, _, [] => True
  | pu, pv, (u, v, k) :: rs =>
      a ≤ u ∧ u ≤ pu ∧ pv ≤ v ∧ v ≤ a ∧ 1 ≤ v ∧
      ¬ (u = a ∧ v = a) ∧
      1 ≤ k ∧ ValidRuns a u v rs

def consRun (u v : ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [(u, v, 1)]
  | (u', v', k) :: rs =>
      if u = u' ∧ v = v' then (u, v, k + 1) :: rs
      else (u, v, 1) :: (u', v', k) :: rs

lemma expand_consRun (a u v : ℕ) (rs : List (ℕ × ℕ × ℕ)) (c : ℕ) :
    expand a (consRun u v rs) c = u :: (expand a rs c ++ [v]) := by
  cases rs with
  | nil => simp [consRun, expand]
  | cons hd tl =>
    rcases hd with ⟨u', v', k⟩
    simp only [consRun]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp only [expand]
      rw [List.replicate_succ (a := u) (n := k), List.replicate_succ' (a := v) (n := k)]
      simp [List.append_assoc]
    · simp [expand, List.append_assoc]

lemma weakValid_consRun {a pu pv u v : ℕ} {rs : List (ℕ × ℕ × ℕ)}
    (hu : a ≤ u ∧ u ≤ pu) (hv : pv ≤ v ∧ v ≤ a ∧ 1 ≤ v) (hne : ¬ (u = a ∧ v = a))
    (hrs : WeakValidRuns a u v rs) :
    WeakValidRuns a pu pv (consRun u v rs) := by
  cases rs with
  | nil =>
    exact ⟨hu.1, hu.2, hv.1, hv.2.1, hv.2.2, hne, le_rfl, trivial⟩
  | cons hd tl =>
    rcases hd with ⟨u', v', k⟩
    simp only [consRun]
    rcases hrs with ⟨hu'1, hu'2, hv'1, hv'2, hv'3, hne', hk', htl⟩
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨hu.1, hu.2, hv.1, hv.2.1, hv.2.2, hne, by omega, htl⟩
    · exact ⟨hu.1, hu.2, hv.1, hv.2.1, hv.2.2, hne, le_rfl,
        ⟨hu'1, hu'2, hv'1, hv'2, hv'3, fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩, hne', hk', htl⟩⟩

lemma validRuns_length_le (a pu pv : ℕ) (runs : List (ℕ × ℕ × ℕ))
    (h : ValidRuns a pu pv runs) : runs.length ≤ pu - pv := by
  induction runs generalizing pu pv with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, v, k⟩
    rcases h with ⟨hu1, hu2, hv1, hv2, _, hne1, _, _, htl⟩
    have hlt := ih u v htl
    simp only [List.length_cons]
    omega

lemma eq_replicate_of_all_eq {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x = a) :
    L = List.replicate L.length a := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have htl := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg₂ (· :: ·) (h x (by simp)) htl

lemma decompose_aux (a : ℕ) (_ha : 1 ≤ a ∧ a ≤ 9) :
    ∀ n pu pv (L : List ℕ), L.length ≤ n → a ≤ pu → pu ≤ 9 → pv ≤ a →
      L.Pairwise (· ≥ ·) →
      (∀ d ∈ L, 1 ≤ d ∧ pv ≤ d ∧ d ≤ pu) →
      (∀ p ∈ L.zip L.reverse, (p.1 ≤ a ∨ p.2 ≤ a) ∧ (a ≤ p.1 ∨ a ≤ p.2)) →
      ∃ runs c, WeakValidRuns a pu pv runs ∧ L = expand a runs c := by
  intro n
  induction n with
  | zero =>
    intro pu pv L hlen _ _ _ _ _ _
    cases L with
    | nil => exact ⟨[], 0, trivial, rfl⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro pu pv L hlen hpu1 hpu2 hpv hs hb hmed
    cases L with
    | nil => exact ⟨[], 0, trivial, rfl⟩
    | cons u rest =>
      cases rest with
      | nil =>
        have hm := hmed (u, u) (by simp)
        have hua : u = a := by omega
        exact ⟨[], 1, trivial, by simp [expand, hua]⟩
      | cons y ys =>
        have hne : (y :: ys) ≠ [] := List.cons_ne_nil _ _
        set M := (y :: ys).dropLast
        set v := (y :: ys).getLast hne
        have hrest : y :: ys = M ++ [v] := (List.dropLast_append_getLast hne).symm
        have hL : u :: y :: ys = u :: (M ++ [v]) := congrArg (u :: ·) hrest
        have hMlen : M.length ≤ n := by
          have : (u :: y :: ys).length = M.length + 2 := by rw [hL]; simp
          omega
        have hu_mem : u ∈ u :: y :: ys := by simp
        have hv_mem : v ∈ u :: y :: ys := by rw [hL]; simp
        have hM_mem : ∀ d ∈ M, d ∈ u :: y :: ys := fun d hd => by rw [hL]; simp [hd]
        have hu_ge : ∀ d ∈ M ++ [v], u ≥ d := by
          rw [hL] at hs
          exact (List.pairwise_cons.mp hs).1
        have hMv_pw : (M ++ [v]).Pairwise (· ≥ ·) := by
          rw [hL] at hs
          exact (List.pairwise_cons.mp hs).2
        have hM_pw : M.Pairwise (· ≥ ·) := (List.pairwise_append.mp hMv_pw).1
        have hM_ge_v : ∀ d ∈ M, d ≥ v := by
          intro d hd
          exact (List.pairwise_append.mp hMv_pw).2.2 d hd v (by simp)
        have huv : u ≥ v := hu_ge v (by simp)
        have hrev : (u :: (M ++ [v])).reverse = v :: (M.reverse ++ [u]) := by
          simp [List.reverse_append]
        have hzip : (u :: y :: ys).zip (u :: y :: ys).reverse =
            (u, v) :: (M.zip M.reverse ++ [(v, u)]) := by
          rw [hL, hrev, List.zip_cons_cons, List.zip_append (by simp)]
          rfl
        have hmed_uv : (u ≤ a ∨ v ≤ a) ∧ (a ≤ u ∨ a ≤ v) := by
          apply hmed (u, v)
          rw [hzip]; simp
        have hua : a ≤ u := by omega
        have hva : v ≤ a := by omega
        have hub := hb u hu_mem
        have hvb := hb v hv_mem
        by_cases heq : u = a ∧ v = a
        · rcases heq with ⟨hu_eq, hv_eq⟩
          refine ⟨[], (u :: y :: ys).length, trivial, ?_⟩
          apply eq_replicate_of_all_eq
          intro d hd
          rw [hL] at hd
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | hd | rfl
          · exact hu_eq
          · have h1 := hu_ge d (by simp [hd])
            have h2 := hM_ge_v d hd
            omega
          · exact hv_eq
        · have hM_med : ∀ p ∈ M.zip M.reverse, (p.1 ≤ a ∨ p.2 ≤ a) ∧ (a ≤ p.1 ∨ a ≤ p.2) := by
            intro p hp
            apply hmed p
            rw [hzip]; simp [hp]
          have hM_b : ∀ d ∈ M, 1 ≤ d ∧ v ≤ d ∧ d ≤ u := by
            intro d hd
            exact ⟨(hb d (hM_mem d hd)).1, hM_ge_v d hd, hu_ge d (by simp [hd])⟩
          obtain ⟨runs, c, hruns, hM⟩ := ih u v M hMlen hua (by omega) hva hM_pw hM_b hM_med
          refine ⟨consRun u v runs, c, ?_, ?_⟩
          · exact weakValid_consRun ⟨hua, hub.2.2⟩ ⟨hvb.2.1, hva, hvb.1⟩ heq hruns
          · rw [expand_consRun, ← hM, ← hL]

lemma decompose_good (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 9) (L : List ℕ)
    (hne : L ≠ []) (hs : L.Pairwise (· ≥ ·))
    (hb : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 9)
    (hmed : ∀ p ∈ L.zip L.reverse, (p.1 ≤ a ∨ p.2 ≤ a) ∧ (a ≤ p.1 ∨ a ≤ p.2)) :
    ∃ runs c, ValidRuns a 9 0 runs ∧ (runs ≠ [] ∨ 1 ≤ c) ∧ L = expand a runs c := by
  obtain ⟨runs, c, hw, hL⟩ :=
    decompose_aux a ha L.length 9 0 L le_rfl ha.2 le_rfl (Nat.zero_le a) hs
      (fun d hd => ⟨(hb d hd).1, Nat.zero_le d, (hb d hd).2⟩) hmed
  have hv : ValidRuns a 9 0 runs := by
    cases runs with
    | nil => trivial
    | cons hd tl =>
      rcases hd with ⟨u, v, k⟩
      rcases hw with ⟨hu1, hu2, hv1, hv2, hv3, hne', hk, htl⟩
      exact ⟨hu1, hu2, hv1, hv2, hv3, fun ⟨_, e2⟩ => by omega, hne', hk, htl⟩
  have hne' : runs ≠ [] ∨ 1 ≤ c := by
    cases runs with
    | nil =>
      right
      cases c with
      | zero => simp [expand] at hL; exact absurd hL hne
      | succ c => omega
    | cons _ _ => exact Or.inl (List.cons_ne_nil _ _)
  exact ⟨runs, c, hv, hne', hL⟩

-- ============================================================================
-- Section 5: addCarry, rats digit identity, and evalExpand
-- ============================================================================

def addCarry : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], [], c => ([], c)
  | x :: xs, y :: ys, c =>
      let s := x + y + c
      let r := addCarry xs ys (s / 10)
      ((s % 10) :: r.1, r.2)
  | _, _, c => ([], c)

lemma addCarry_spec : ∀ (xs ys : List ℕ) (c : ℕ),
    xs.length = ys.length →
    (∀ d ∈ xs, d < 10) → (∀ d ∈ ys, d < 10) → c ≤ 1 →
    (addCarry xs ys c).1.length = xs.length ∧
    (∀ d ∈ (addCarry xs ys c).1, d < 10) ∧
    (addCarry xs ys c).2 ≤ 1 ∧
    Nat.ofDigits 10 xs + Nat.ofDigits 10 ys + c =
      Nat.ofDigits 10 (addCarry xs ys c).1 + 10 ^ xs.length * (addCarry xs ys c).2 := by
  intro xs
  induction xs with
  | nil =>
    intro ys c hlen _ _ hc
    cases ys with
    | nil => simp [addCarry, hc]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys c hlen hxs hys hc
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx : x < 10 := hxs x (by simp)
      have hy : y < 10 := hys y (by simp)
      have hc1 : (x + y + c) / 10 ≤ 1 := by omega
      obtain ⟨hl, hd, hco, hval⟩ :=
        ih ys ((x + y + c) / 10) hlen
          (fun d hd => hxs d (by simp [hd]))
          (fun d hd => hys d (by simp [hd])) hc1
      simp only [addCarry, List.length_cons, List.mem_cons, Nat.ofDigits_cons, pow_succ]
      refine ⟨by omega, ?_, hco, ?_⟩
      · rintro d (rfl | hmem)
        · omega
        · exact hd d hmem
      · have hdiv : (x + y + c) % 10 + 10 * ((x + y + c) / 10) = x + y + c := by omega
        linarith

lemma addCarry_append : ∀ (xs₁ xs₂ ys₁ ys₂ : List ℕ) (c : ℕ),
    xs₁.length = ys₁.length →
    addCarry (xs₁ ++ xs₂) (ys₁ ++ ys₂) c =
      let r₁ := addCarry xs₁ ys₁ c
      let r₂ := addCarry xs₂ ys₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  intro xs₁
  induction xs₁ with
  | nil =>
    intro xs₂ ys₁ ys₂ c hlen
    cases ys₁ with
    | nil => simp [addCarry]
    | cons _ _ => simp at hlen
  | cons x xs₁ ih =>
    intro xs₂ ys₁ ys₂ c hlen
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, addCarry]
      rw [ih xs₂ ys₁ ys₂ ((x + y + c) / 10) hlen]

lemma addCarry_replicate (u v c : ℕ) (hu : u < 10) (hv : v < 10) (hc : c ≤ 1) :
    ∀ k : ℕ, 1 ≤ k →
      addCarry (List.replicate k u) (List.replicate k v) c =
        ((u + v + c) % 10 :: List.replicate (k - 1) ((u + v + (u + v + c) / 10) % 10),
         (u + v + c) / 10) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    induction k generalizing c with
    | zero => simp [addCarry]
    | succ k ih =>
      rw [List.replicate_succ (n := k + 1) (a := u), List.replicate_succ (n := k + 1) (a := v)]
      dsimp only [addCarry]
      have hc1 : (u + v + c) / 10 ≤ 1 := by omega
      have hsame : (u + v + (u + v + c) / 10) / 10 = (u + v + c) / 10 := by omega
      rw [ih ((u + v + c) / 10) hc1 (by omega), hsame]
      simp [List.replicate_succ]

lemma addCarry_last_ne_zero (xs ys : List ℕ) (c : ℕ)
    (hlen : xs.length = ys.length) (hne : xs ≠ [])
    (hxs : ∀ d ∈ xs, 1 ≤ d ∧ d < 10) (hys : ∀ d ∈ ys, 1 ≤ d ∧ d < 10) (_hc : c ≤ 1)
    (hco : (addCarry xs ys c).2 = 0) :
    ∀ hne' : (addCarry xs ys c).1 ≠ [], (addCarry xs ys c).1.getLast hne' ≠ 0 := by
  have hyne : ys ≠ [] := by
    intro h; rw [h] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hxs' : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hys' : ys = ys.dropLast ++ [ys.getLast hyne] := (List.dropLast_append_getLast hyne).symm
  have hdlen : xs.dropLast.length = ys.dropLast.length := by simp [hlen]
  have hsplit := addCarry_append xs.dropLast [xs.getLast hne] ys.dropLast [ys.getLast hyne] c hdlen
  rw [← hxs', ← hys'] at hsplit
  have hx1 := hxs (xs.getLast hne) (List.getLast_mem hne)
  have hy1 := hys (ys.getLast hyne) (List.getLast_mem hyne)
  have hr2 : addCarry [xs.getLast hne] [ys.getLast hyne] (addCarry xs.dropLast ys.dropLast c).2 =
      ([(xs.getLast hne + ys.getLast hyne + (addCarry xs.dropLast ys.dropLast c).2) % 10],
       (xs.getLast hne + ys.getLast hyne + (addCarry xs.dropLast ys.dropLast c).2) / 10) := by
    simp [addCarry]
  have hfst : (addCarry xs ys c).1 =
      (addCarry xs.dropLast ys.dropLast c).1 ++
        [(xs.getLast hne + ys.getLast hyne + (addCarry xs.dropLast ys.dropLast c).2) % 10] := by
    rw [hsplit]; dsimp only; rw [hr2]
  have hsnd : (addCarry xs ys c).2 =
      (xs.getLast hne + ys.getLast hyne + (addCarry xs.dropLast ys.dropLast c).2) / 10 := by
    rw [hsplit]; dsimp only; rw [hr2]
  rw [hsnd] at hco
  intro hne'
  simp only [hfst, List.getLast_append_singleton]
  omega

lemma digits_add_reverse (t : ℕ) (ht : 0 < t) (hpos : ∀ d ∈ Nat.digits 10 t, 0 < d) :
    let D := Nat.digits 10 t
    let r := addCarry D D.reverse 0
    Nat.digits 10 (t + Nat.ofDigits 10 D.reverse) = r.1 ++ if r.2 = 1 then [1] else [] := by
  intro D r
  have hDne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne'
  have hDb : ∀ d ∈ D, 1 ≤ d ∧ d < 10 := fun d hd =>
    ⟨hpos d hd, Nat.digits_lt_base (by decide : 1 < 10) hd⟩
  have hDrb : ∀ d ∈ D.reverse, 1 ≤ d ∧ d < 10 := fun d hd => hDb d (List.mem_reverse.mp hd)
  obtain ⟨hl, hd, hco, hval⟩ := addCarry_spec D D.reverse 0 (by simp)
    (fun d h => (hDb d h).2) (fun d h => (hDrb d h).2) (by decide)
  change r.1.length = D.length at hl
  change ∀ d ∈ r.1, d < 10 at hd
  change r.2 ≤ 1 at hco
  change Nat.ofDigits 10 D + Nat.ofDigits 10 D.reverse + 0 =
    Nat.ofDigits 10 r.1 + 10 ^ D.length * r.2 at hval
  have htval : Nat.ofDigits 10 D = t := Nat.ofDigits_digits 10 t
  have hsum : t + Nat.ofDigits 10 D.reverse = Nat.ofDigits 10 (r.1 ++ if r.2 = 1 then [1] else []) := by
    rw [Nat.ofDigits_append, hl, ← htval]
    have hcases : r.2 = 0 ∨ r.2 = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0] at hval ⊢
      simp at hval ⊢
      exact hval
    · rw [h1] at hval ⊢
      simp only [↓reduceIte, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, mul_one]
      omega
  rw [hsum]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hm
    simp only [List.mem_append] at hm
    rcases hm with hm | hm
    · exact hd d hm
    · split_ifs at hm <;> simp_all
  · intro hne
    have hcases : r.2 = 0 ∨ r.2 = 1 := by omega
    rcases hcases with h0 | h1
    · have hnil : (r.1 ++ if r.2 = 1 then [1] else []) = r.1 := by simp [h0]
      simp only [hnil]
      have hne1 : r.1 ≠ [] := by rwa [hnil] at hne
      exact addCarry_last_ne_zero D D.reverse 0 (by simp) hDne hDb hDrb (by decide) h0 hne1
    · simp only [h1, ↓reduceIte, List.getLast_append_singleton, ne_eq, one_ne_zero, not_false_eq_true]

lemma ofDigits_append_replicate_zero (L : List ℕ) (m : ℕ) :
    Nat.ofDigits 10 (L ++ List.replicate m 0) = Nat.ofDigits 10 L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, Nat.ofDigits_append_zero, ih]

lemma count_filter_ne_zero (L : List ℕ) (d : ℕ) :
    (L.filter (fun x => decide (x ≠ 0))).count d + (if d = 0 then L.count 0 else 0) = L.count d := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0 <;> by_cases hxd : x = d <;> by_cases hd : d = 0 <;> simp_all

lemma rats_digits_perm (raw : List ℕ) (hb : ∀ d ∈ raw, d < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 (raw.mergeSort (fun x y => decide (y ≤ x))))).Perm
      (raw.filter (fun d => decide (d ≠ 0))) := by
  let S := raw.mergeSort (fun x y => decide (y ≤ x))
  let F := raw.filter (fun d => decide (d ≠ 0))
  let P := F.mergeSort (fun x y => decide (y ≤ x))
  have hSP : S = P ++ List.replicate (raw.count 0) 0 := by
    apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _)
    · have hP : P.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
      simp only [List.pairwise_append, List.pairwise_replicate, List.mem_replicate, hP, true_and]
      exact ⟨Or.inr le_rfl, fun a _ b ⟨_, h0⟩ => by omega⟩
    · rw [List.perm_iff_count]
      intro d
      rw [(List.mergeSort_perm raw _).count_eq, List.count_append,
          (List.mergeSort_perm F _).count_eq, List.count_replicate]
      dsimp only [F]
      have hcf := count_filter_ne_zero raw d
      by_cases h0 : d = 0
      · subst h0; simp_all
      · simp [h0, beq_eq_false_iff_ne.mpr (Ne.symm h0)] at hcf ⊢
  have hP_lt : ∀ d ∈ P, d < 10 := by
    intro d hd
    have hmem : d ∈ raw.filter (fun d => decide (d ≠ 0)) := (List.mergeSort_perm F _).mem_iff.mp hd
    exact hb d (List.mem_filter.mp hmem).1
  have hP_pos : ∀ d ∈ P, d ≠ 0 := by
    intro d hd
    have hmem : d ∈ raw.filter (fun d => decide (d ≠ 0)) := (List.mergeSort_perm F _).mem_iff.mp hd
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  change (Nat.digits 10 (Nat.ofDigits 10 S)).Perm F
  rw [hSP, ofDigits_append_replicate_zero, Nat.digits_ofDigits 10 (by decide) P hP_lt]
  · exact List.mergeSort_perm F _
  · intro hne
    exact hP_pos _ (List.getLast_mem hne)

lemma rats_counts_and_length (t : ℕ) (ht : 0 < t) (hpos : ∀ d ∈ Nat.digits 10 t, 0 < d) :
    let D := Nat.digits 10 t
    let r := addCarry D D.reverse 0
    let raw := r.1 ++ if r.2 = 1 then [1] else []
    (∀ d, 1 ≤ d → (Nat.digits 10 (rats t)).count d = raw.count d) ∧
    (Nat.digits 10 (rats t)).length + r.1.count 0 = D.length + r.2 ∧
    (∀ d ∈ Nat.digits 10 (rats t), d ∈ raw) := by
  intro D r raw
  have hD : ∀ d ∈ D, d < 10 := fun d hd => Nat.digits_lt_base (by decide : 1 < 10) hd
  obtain ⟨hl, hd, hco, _⟩ := addCarry_spec D D.reverse 0 (by simp) hD
    (fun d h => hD d (List.mem_reverse.mp h)) (by decide)
  change r.1.length = D.length at hl
  change ∀ d ∈ r.1, d < 10 at hd
  change r.2 ≤ 1 at hco
  have hraw_lt : ∀ d ∈ raw, d < 10 := by
    intro d hm
    simp only [raw, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hd d hm
    · split_ifs at hm <;> simp_all
  have hdig : Nat.digits 10 (t + Nat.ofDigits 10 D.reverse) = raw :=
    digits_add_reverse t ht hpos
  have hperm : (Nat.digits 10 (rats t)).Perm (raw.filter (fun d => decide (d ≠ 0))) := by
    unfold rats
    dsimp only
    rw [hdig]
    exact rats_digits_perm raw hraw_lt
  have hraw_len : raw.length = D.length + r.2 := by
    have hcases : r.2 = 0 ∨ r.2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [raw, h0, hl]
    · simp [raw, h1, hl]
  have hraw_z : raw.count 0 = r.1.count 0 := by
    simp only [raw, List.count_append]
    split_ifs <;> simp
  have hfilt_len : (raw.filter (fun d => decide (d ≠ 0))).length + raw.count 0 = raw.length := by
    have h1 := List.length_eq_length_filter_add (f := fun d : ℕ => decide (d ≠ 0)) (l := raw)
    have h2 : (raw.filter (fun d : ℕ => !decide (d ≠ 0))).length = raw.count 0 := by
      rw [List.count_eq_length_filter]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases hx : x = 0 <;> simp [hx]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1
    rw [hperm.count_eq, List.count_filter]
    simp [show d ≠ 0 by omega]
  · rw [hperm.length_eq, ← hraw_z, hfilt_len, hraw_len]
  · intro d hm
    exact List.mem_of_mem_filter (hperm.mem_iff.mp hm)

def evalExpand (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → List ℕ × ℕ
  | [], c, cL =>
      if c = 0 then ([], cL)
      else
        let s := 2 * a
        let c1 := (s + cL) / 10
        ((s + cL) % 10 :: List.replicate (c - 1) ((s + c1) % 10), c1)
  | (u, v, k) :: rs, c, cL =>
      let s := u + v
      let cL1 := (s + cL) / 10
      let leftOut := (s + cL) % 10 :: List.replicate (k - 1) ((s + cL1) % 10)
      let mid := evalExpand a rs c cL1
      let cRo := (s + mid.2) / 10
      let rightOut := (s + mid.2) % 10 :: List.replicate (k - 1) ((s + cRo) % 10)
      (leftOut ++ mid.1 ++ rightOut, cRo)

lemma evalExpand_carry_le (a pu pv : ℕ) (ha : a ≤ 9) (hpu : pu ≤ 9) (runs : List (ℕ × ℕ × ℕ))
    (h : ValidRuns a pu pv runs) (c cL : ℕ) (hcL : cL ≤ 1) :
    (evalExpand a runs c cL).2 ≤ 1 := by
  induction runs generalizing pu pv cL with
  | nil =>
    simp only [evalExpand]
    split_ifs <;> omega
  | cons hd tl ih =>
    rcases hd with ⟨u, v, k⟩
    rcases h with ⟨_, hu2, _, hv2, _, _, _, _, htl⟩
    simp only [evalExpand]
    have hmid := ih u v (by omega) htl ((u + v + cL) / 10) (by omega)
    omega

lemma addCarry_expand_reverse (a pu pv : ℕ) (ha : a ≤ 9) (hpu : pu ≤ 9)
    (runs : List (ℕ × ℕ × ℕ)) (h : ValidRuns a pu pv runs) (c cL : ℕ) (hcL : cL ≤ 1) :
    addCarry (expand a runs c) (expand a runs c).reverse cL = evalExpand a runs c cL := by
  induction runs generalizing pu pv cL with
  | nil =>
    simp only [expand, evalExpand, List.reverse_replicate]
    cases c with
    | zero => simp [addCarry]
    | succ c =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hrep := addCarry_replicate a a cL (by omega) (by omega) hcL (c + 1) (by omega)
      simp only [show a + a = 2 * a by omega, Nat.add_sub_cancel] at hrep ⊢
      exact hrep
  | cons hd tl ih =>
    rcases hd with ⟨u, v, k⟩
    rcases h with ⟨_, hu2, _, hv2, _, _, _, hk, htl⟩
    simp only [expand, evalExpand, List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h1 := addCarry_append (List.replicate k u) (expand a tl c ++ List.replicate k v)
      (List.replicate k v) ((expand a tl c).reverse ++ List.replicate k u) cL (by simp)
    rw [h1]
    have hleft := addCarry_replicate u v cL (by omega) (by omega) hcL k hk
    rw [hleft]
    dsimp only
    have h2 := addCarry_append (expand a tl c) (List.replicate k v)
      (expand a tl c).reverse (List.replicate k u) ((u + v + cL) / 10) (by simp)
    rw [h2]
    dsimp only
    have hcL1 : (u + v + cL) / 10 ≤ 1 := by omega
    rw [ih u v (by omega) htl ((u + v + cL) / 10) hcL1]
    have hmidc := evalExpand_carry_le a u v ha (by omega) tl htl c ((u + v + cL) / 10) hcL1
    have hright := addCarry_replicate v u (evalExpand a tl c ((u + v + cL) / 10)).2
      (by omega) (by omega) hmidc k hk
    rw [hright]
    simp only [show v + u = u + v by omega]

-- ============================================================================
-- Section 6: The two elementary hand lemmas for a = 6
-- ============================================================================

lemma evalExpand6_zero_no_two :
    ∀ (pu pv : ℕ) (runs : List (ℕ × ℕ × ℕ)) (c cL : ℕ),
      pu ≤ 9 → ValidRuns 6 pu pv runs → cL ≤ 1 →
      (evalExpand 6 runs c cL).2 = 0 →
      2 ∈ (evalExpand 6 runs c cL).1 →
      7 ∈ (evalExpand 6 runs c cL).1 ∨
      8 ∈ (evalExpand 6 runs c cL).1 ∨
      2 ≤ (evalExpand 6 runs c cL).1.count 9 := by
  intro pu pv runs
  induction runs generalizing pu pv with
  | nil =>
    intro c cL _ _ _ hco h2
    cases c with
    | zero => simp [evalExpand] at h2
    | succ c => simp [evalExpand] at hco; omega
  | cons hd tl ih =>
    intro c cL hpu hvalid hcL hco h2
    rcases hd with ⟨u, v, k⟩
    rcases hvalid with ⟨hu1, hu2, hv1, hv2, hv3, _, _, hk, htl⟩
    have hmidc := evalExpand_carry_le 6 u v (by decide) (by omega) tl htl c ((u + v + cL) / 10) (by omega)
    simp only [evalExpand] at hco h2 ⊢
    have hs_ge : 7 ≤ u + v := by omega
    have hs_le : u + v + (evalExpand 6 tl c ((u + v + cL) / 10)).2 ≤ 9 := by omega
    have hnotL : 2 ∉ ((u + v + cL) % 10 :: List.replicate (k - 1) ((u + v + (u + v + cL) / 10) % 10)) := by
      simp only [List.mem_cons, List.mem_replicate, not_or, not_and]
      constructor <;> omega
    have hnotR : 2 ∉ ((u + v + (evalExpand 6 tl c ((u + v + cL) / 10)).2) % 10 ::
        List.replicate (k - 1) ((u + v + (u + v + (evalExpand 6 tl c ((u + v + cL) / 10)).2) / 10) % 10)) := by
      simp only [List.mem_cons, List.mem_replicate, not_or, not_and]
      constructor <;> omega
    have h2mid : 2 ∈ (evalExpand 6 tl c ((u + v + cL) / 10)).1 := by
      simp only [List.mem_append] at h2
      rcases h2 with (hL | hM) | hR
      · exact absurd hL hnotL
      · exact hM
      · exact absurd hR hnotR
    by_cases hmc0 : (evalExpand 6 tl c ((u + v + cL) / 10)).2 = 0
    · rcases ih u v c ((u + v + cL) / 10) (by omega) htl (by omega) hmc0 h2mid with h7 | h8 | h9
      · left; simp [h7]
      · right; left; simp [h8]
      · right; right; simp only [List.count_append]; omega
    · have hmc1 : (evalExpand 6 tl c ((u + v + cL) / 10)).2 = 1 := by omega
      have hs78 : u + v = 7 ∨ u + v = 8 := by omega
      rcases hs78 with hs7 | hs8
      · right; left
        simp only [List.mem_append, List.mem_cons]
        right; left; omega
      · by_cases hcL0 : cL = 0
        · right; left
          simp only [List.mem_append, List.mem_cons]
          left; left; left; omega
        · have hcL1 : cL = 1 := by omega
          right; right
          simp only [List.count_append, List.count_cons, show (u + v + cL) % 10 = 9 by omega,
                     show (u + v + (evalExpand 6 tl c ((u + v + cL) / 10)).2) % 10 = 9 by omega,
                     beq_self_eq_true, ↓reduceIte]
          omega

lemma a6_no_2291 (runs : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (hvalid : ValidRuns 6 9 0 runs)
    (hco : (evalExpand 6 runs c 0).2 = 0) :
    stateOfList true (evalExpand 6 runs c 0).1 ≠ ⟨.c0, .c2, .c0, .c0, .c0, .c0, .c0, .c1⟩ := by
  intro heq
  have h2 : 2 ≤ (evalExpand 6 runs c 0).1.count 2 := by
    have := congrArg State8.x1 heq
    exact capOf_eq_c2 this
  have h7 : (evalExpand 6 runs c 0).1.count 7 = 0 := by
    have := congrArg State8.x5 heq
    exact capOf_eq_c0 this
  have h8 : (evalExpand 6 runs c 0).1.count 8 = 0 := by
    have := congrArg State8.x6 heq
    exact capOf_eq_c0 this
  have h9 : (evalExpand 6 runs c 0).1.count 9 = 1 := by
    have := congrArg State8.x7 heq
    exact capOf_eq_c1 this
  have h2mem : 2 ∈ (evalExpand 6 runs c 0).1 := List.count_pos_iff.mp (by omega)
  rcases evalExpand6_zero_no_two 9 0 runs c 0 le_rfl hvalid (by decide) hco h2mem with m7 | m8 | c9
  · have := List.count_pos_iff.mpr m7; omega
  · have := List.count_pos_iff.mpr m8; omega
  · omega

lemma evalExpand6_ge9_le6 :
    ∀ (pu pv : ℕ) (runs : List (ℕ × ℕ × ℕ)) (c : ℕ),
      pu ≤ 9 → ValidRuns 6 pu pv runs →
      (∀ r ∈ runs, 9 ≤ r.1 + r.2.1) →
      (evalExpand 6 runs c 1).1.count 0 = 0 →
      ∀ d ∈ (evalExpand 6 runs c 1).1, d ≤ 6 := by
  intro pu pv runs
  induction runs generalizing pu pv with
  | nil =>
    intro c _ _ _ _ d hd
    cases c with
    | zero => simp [evalExpand] at hd
    | succ c =>
      simp only [evalExpand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                 List.mem_cons, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> omega
  | cons hd tl ih =>
    intro c hpu hvalid hge9 hz d hmem
    rcases hd with ⟨u, v, k⟩
    rcases hvalid with ⟨hu1, hu2, hv1, hv2, hv3, _, _, hk, htl⟩
    have huv9 : 9 ≤ u + v := hge9 (u, v, k) (by simp)
    simp only [evalExpand, List.count_append, List.count_cons] at hz
    have hnot9 : u + v ≠ 9 := by
      intro h9
      simp only [show (u + v + 1) % 10 = 0 by omega, beq_self_eq_true, ↓reduceIte] at hz
      omega
    have huv10 : 10 ≤ u + v := by omega
    have hcL1 : (u + v + 1) / 10 = 1 := by omega
    have hmidc := evalExpand_carry_le 6 u v (by decide) (by omega) tl htl c 1 le_rfl
    simp only [evalExpand, hcL1] at hmem
    simp only [hcL1] at hz
    simp only [List.mem_append] at hmem
    rcases hmem with (hL | hM) | hR
    · simp only [List.mem_cons, List.mem_replicate] at hL
      rcases hL with rfl | ⟨_, rfl⟩ <;> omega
    · exact ih u v c (by omega) htl (fun r hr => hge9 r (by simp [hr])) (by omega) d hM
    · simp only [List.mem_cons, List.mem_replicate] at hR
      rcases hR with rfl | ⟨_, rfl⟩ <;> omega

lemma evalExpand6_u6_no4567 :
    ∀ (pv : ℕ) (runs : List (ℕ × ℕ × ℕ)) (c cL : ℕ),
      ValidRuns 6 6 pv runs → 2 ≤ pv → cL ≤ 1 →
      ∀ d ∈ (evalExpand 6 runs c cL).1, d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 7 := by
  intro pv runs
  induction runs generalizing pv with
  | nil =>
    intro c cL _ _ hcL d hd
    cases c with
    | zero => simp [evalExpand] at hd
    | succ c =>
      simp only [evalExpand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                 List.mem_cons, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> omega
  | cons hd tl ih =>
    intro c cL hvalid hpv hcL d hmem
    rcases hd with ⟨u, v, k⟩
    rcases hvalid with ⟨hu1, hu2, hv1, hv2, hv3, _, hne66, hk, htl⟩
    have hu6 : u = 6 := by omega
    subst hu6
    have hv_lt : v ≤ 5 := by omega
    have hmidc := evalExpand_carry_le 6 6 v (by decide) (by decide) tl htl c ((6 + v + cL) / 10) (by omega)
    simp only [evalExpand, List.mem_append] at hmem
    rcases hmem with (hL | hM) | hR
    · simp only [List.mem_cons, List.mem_replicate] at hL
      rcases hL with rfl | ⟨_, rfl⟩ <;> omega
    · exact ih v c ((6 + v + cL) / 10) htl (by omega) (by omega) d hM
    · simp only [List.mem_cons, List.mem_replicate] at hR
      rcases hR with rfl | ⟨_, rfl⟩ <;> omega

lemma validRuns_all_bounds (a : ℕ) :
    ∀ (pu pv : ℕ) (runs : List (ℕ × ℕ × ℕ)),
      ValidRuns a pu pv runs →
      ∀ r ∈ runs, a ≤ r.1 ∧ r.1 ≤ pu ∧ pv ≤ r.2.1 ∧ r.2.1 ≤ a := by
  intro pu pv runs
  induction runs generalizing pu pv with
  | nil => intro _ r hr; simp at hr
  | cons hd tl ih =>
    intro h r hr
    rcases hd with ⟨u, v, k⟩
    rcases h with ⟨hu1, hu2, hv1, hv2, _, _, _, _, htl⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact ⟨hu1, hu2, hv1, hv2⟩
    · obtain ⟨a1, a2, b1, b2⟩ := ih u v htl r hmem
      exact ⟨a1, by omega, by omega, b2⟩

lemma evalExpand6_v2_case :
    ∀ (pu : ℕ) (runs : List (ℕ × ℕ × ℕ)) (c : ℕ),
      pu ≤ 9 → ValidRuns 6 pu 2 runs →
      (evalExpand 6 runs c 1).1.count 0 = 0 →
      (∃ d ∈ (evalExpand 6 runs c 1).1, 7 ≤ d) →
      9 ∈ (evalExpand 6 runs c 1).1 ∧
      ∀ d ∈ (evalExpand 6 runs c 1).1, d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 7 := by
  intro pu runs
  induction runs generalizing pu with
  | nil =>
    intro c _ _ _ hex
    obtain ⟨d, hd, h7⟩ := hex
    cases c with
    | zero => simp [evalExpand] at hd
    | succ c =>
      simp only [evalExpand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                 List.mem_cons, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> omega
  | cons hd tl ih =>
    intro c hpu hvalid hz hex
    rcases hd with ⟨u, v, k⟩
    rcases hvalid with ⟨hu1, hu2, hv1, hv2, hv3, hne_prev, hne66, hk, htl⟩
    by_cases hv3' : 3 ≤ v
    · exfalso
      have hge9 : ∀ r ∈ ((u, v, k) :: tl), 9 ≤ r.1 + r.2.1 := by
        intro r hr
        rcases r with ⟨ru, rv, rk⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | htl_m
        · dsimp only; omega
        · have hb2 := validRuns_all_bounds 6 u v tl htl (ru, rv, rk) htl_m
          dsimp only at hb2 ⊢; omega
      have hle6 := evalExpand6_ge9_le6 pu 2 ((u, v, k) :: tl) c hpu
        ⟨hu1, hu2, hv1, hv2, hv3, hne_prev, hne66, hk, htl⟩ hge9 hz
      obtain ⟨d, hd, h7⟩ := hex
      have := hle6 d hd
      omega
    · have hv2eq : v = 2 := by omega
      subst hv2eq
      have hmidc := evalExpand_carry_le 6 u 2 (by decide) (by omega) tl htl c ((u + 2 + 1) / 10) (by omega)
      have hu_cases : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
      rcases hu_cases with rfl | rfl | rfl | rfl
      · constructor
        · simp [evalExpand]
        · intro d hm
          simp only [evalExpand, List.mem_append] at hm
          rcases hm with (hL | hM) | hR
          · simp only [List.mem_cons, List.mem_replicate] at hL
            rcases hL with rfl | ⟨_, rfl⟩ <;> omega
          · exact evalExpand6_u6_no4567 2 tl c ((6 + 2 + 1) / 10) htl le_rfl (by omega) d hM
          · simp only [List.mem_cons, List.mem_replicate] at hR
            rcases hR with rfl | ⟨_, rfl⟩ <;> omega
      · exfalso
        simp only [evalExpand, List.count_append, List.count_cons, show (7 + 2 + 1) % 10 = 0 by decide,
                   beq_self_eq_true, ↓reduceIte] at hz
        omega
      · simp only [evalExpand, List.count_append, List.count_cons] at hz
        have hmidc1 : (evalExpand 6 tl c 1).2 ≤ 1 := hmidc
        have hmid_c1 : (evalExpand 6 tl c 1).2 = 1 := by
          by_contra hne1
          have h0 : (evalExpand 6 tl c 1).2 = 0 := by omega
          simp only [show (8 + 2 + 1) / 10 = 1 by decide, h0, show (8 + 2 + 0) % 10 = 0 by decide,
                     beq_self_eq_true, ↓reduceIte] at hz
          omega
        have hz_mid : (evalExpand 6 tl c 1).1.count 0 = 0 := by
          simp only [show (8 + 2 + 1) / 10 = 1 by decide] at hz
          omega
        have hex_mid : ∃ d ∈ (evalExpand 6 tl c 1).1, 7 ≤ d := by
          obtain ⟨d, hd, h7⟩ := hex
          simp only [evalExpand, show (8 + 2 + 1) / 10 = 1 by decide, hmid_c1, List.mem_append] at hd
          rcases hd with (hL | hM) | hR
          · simp only [List.mem_cons, List.mem_replicate] at hL
            rcases hL with rfl | ⟨_, rfl⟩ <;> omega
          · exact ⟨d, hM, h7⟩
          · simp only [List.mem_cons, List.mem_replicate] at hR
            rcases hR with rfl | ⟨_, rfl⟩ <;> omega
        obtain ⟨h9, hno⟩ := ih 8 c (by decide) htl hz_mid hex_mid
        constructor
        · simp only [evalExpand, show (8 + 2 + 1) / 10 = 1 by decide, List.mem_append]
          left; right; exact h9
        · intro d hm
          simp only [evalExpand, show (8 + 2 + 1) / 10 = 1 by decide, hmid_c1, List.mem_append] at hm
          rcases hm with (hL | hM) | hR
          · simp only [List.mem_cons, List.mem_replicate] at hL
            rcases hL with rfl | ⟨_, rfl⟩ <;> omega
          · exact hno d hM
          · simp only [List.mem_cons, List.mem_replicate] at hR
            rcases hR with rfl | ⟨_, rfl⟩ <;> omega
      · exfalso
        have hpu9 : pu = 9 := by omega
        exact hne_prev ⟨hpu9.symm, rfl⟩

lemma a6_dL1_clean (runs : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (hvalid : ValidRuns 6 9 0 runs)
    (hco : (evalExpand 6 runs c 0).2 = 1)
    (hz : (evalExpand 6 runs c 0).1.count 0 = 0) :
    let raw := (evalExpand 6 runs c 0).1 ++ [1]
    let s := stateOfList true raw
    (s.x0 ≠ .c0 ∧ s.x5 = .c0 ∧ s.x6 = .c0 ∧ s.x7 = .c0) ∨
    (s.x0 = .c2 ∧ s.x2 = .c0 ∧ s.x3 = .c0 ∧ s.x4 = .c0 ∧ s.x5 = .c0 ∧ s.x7 ≠ .c0) := by
  intro raw s
  have h1raw : 1 ≤ raw.count 1 := by simp [raw]
  have hx0ne : s.x0 ≠ .c0 := by
    intro h
    have := capOf_eq_c0 h
    omega
  by_cases hall : ∀ d ∈ (evalExpand 6 runs c 0).1, d ≤ 6
  · left
    refine ⟨hx0ne, ?_, ?_, ?_⟩
    · have : raw.count 7 = 0 := List.count_eq_zero.mpr (by
        intro hm; simp only [raw, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · have := hall 7 hm; omega
        · omega)
      simp [s, stateOfList, this, capOf]
    · have : raw.count 8 = 0 := List.count_eq_zero.mpr (by
        intro hm; simp only [raw, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · have := hall 8 hm; omega
        · omega)
      simp [s, stateOfList, this, capOf]
    · have : raw.count 9 = 0 := List.count_eq_zero.mpr (by
        intro hm; simp only [raw, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · have := hall 9 hm; omega
        · omega)
      simp [s, stateOfList, this, capOf]
  · right
    push Not at hall
    obtain ⟨d7, hd7, hgt6⟩ := hall
    cases runs with
    | nil =>
      exfalso
      cases c with
      | zero => simp [evalExpand] at hco
      | succ c =>
        simp only [evalExpand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                   List.mem_cons, List.mem_replicate] at hd7
        rcases hd7 with rfl | ⟨_, rfl⟩ <;> omega
    | cons hd tl =>
      rcases hd with ⟨u, v, k⟩
      rcases hvalid with ⟨hu1, hu2, hv1, hv2, hv3, _, hne66, hk, htl⟩
      have hmidc := evalExpand_carry_le 6 u v (by decide) (by omega) tl htl c ((u + v + 0) / 10) (by omega)
      simp only [evalExpand] at hco hz hd7
      have hnot10 : u + v ≠ 10 := by
        intro h10
        simp only [List.count_append, List.count_cons, show (u + v + 0) % 10 = 0 by omega,
                   beq_self_eq_true, ↓reduceIte] at hz
        omega
      have hge11 : 11 ≤ u + v := by
        by_contra hlt
        have h9 : u + v = 9 ∧ (evalExpand 6 tl c ((u + v + 0) / 10)).2 = 1 := by omega
        simp only [List.count_append, List.count_cons,
                   show (u + v + (evalExpand 6 tl c ((u + v + 0) / 10)).2) % 10 = 0 by omega,
                   beq_self_eq_true, ↓reduceIte] at hz
        omega
      have hcL1 : (u + v + 0) / 10 = 1 := by omega
      have hmidc' : (evalExpand 6 tl c 1).2 ≤ 1 := by rwa [hcL1] at hmidc
      have hz_mid : (evalExpand 6 tl c 1).1.count 0 = 0 := by
        simp only [hcL1, List.count_append] at hz
        omega
      have hd7_mid : d7 ∈ (evalExpand 6 tl c 1).1 := by
        simp only [hcL1, List.mem_append] at hd7
        rcases hd7 with (hL | hM) | hR
        · simp only [List.mem_cons, List.mem_replicate] at hL
          rcases hL with rfl | ⟨_, rfl⟩ <;> omega
        · exact hM
        · simp only [List.mem_cons, List.mem_replicate] at hR
          rcases hR with rfl | ⟨_, rfl⟩ <;> omega
      have hv_ge2 : 2 ≤ v := by omega
      by_cases hv3' : 3 ≤ v
      · exfalso
        have hge9 : ∀ r ∈ tl, 9 ≤ r.1 + r.2.1 := by
          intro r hr
          have hb := validRuns_all_bounds 6 u v tl htl r hr
          omega
        have := evalExpand6_ge9_le6 u v tl c (by omega) htl hge9 hz_mid d7 hd7_mid
        omega
      · have hv2eq : v = 2 := by omega
        have hu9eq : u = 9 := by omega
        subst hv2eq; subst hu9eq
        obtain ⟨h9mid, hno_mid⟩ := evalExpand6_v2_case 9 tl c le_rfl htl hz_mid ⟨d7, hd7_mid, by omega⟩
        have h1_out : 1 ∈ (evalExpand 6 ((9, 2, k) :: tl) c 0).1 := by
          simp [evalExpand]
        have h1_cnt : 2 ≤ raw.count 1 := by
          simp only [raw, List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte]
          have := List.count_pos_iff.mpr h1_out
          omega
        have h9_out : 9 ∈ raw := by
          simp only [raw, evalExpand, List.mem_append]
          left; left; right; exact h9mid
        have hno_raw : ∀ d ∈ raw, d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 7 := by
          intro d hm
          simp only [raw, evalExpand, List.mem_append, List.mem_singleton] at hm
          rcases hm with ((hL | hM) | hR) | rfl
          · simp only [List.mem_cons, List.mem_replicate] at hL
            rcases hL with rfl | ⟨_, rfl⟩ <;> omega
          · exact hno_mid d hM
          · simp only [List.mem_cons, List.mem_replicate] at hR
            rcases hR with rfl | ⟨_, rfl⟩ <;> omega
          · omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s, stateOfList]
          cases h : raw.count 1 with
          | zero => omega
          | succ n => cases n with | zero => omega | succ _ => rfl
        · have : raw.count 4 = 0 := List.count_eq_zero.mpr (fun hm => (hno_raw 4 hm).1 rfl)
          simp [s, stateOfList, this, capOf]
        · have : raw.count 5 = 0 := List.count_eq_zero.mpr (fun hm => (hno_raw 5 hm).2.1 rfl)
          simp [s, stateOfList, this, capOf]
        · have : raw.count 6 = 0 := List.count_eq_zero.mpr (fun hm => (hno_raw 6 hm).2.2.1 rfl)
          simp [s, stateOfList, this, capOf]
        · have : raw.count 7 = 0 := List.count_eq_zero.mpr (fun hm => (hno_raw 7 hm).2.2.2 rfl)
          simp [s, stateOfList, this, capOf]
        · intro h
          have := capOf_eq_c0 h
          have := List.count_pos_iff.mpr h9_out
          omega

-- ============================================================================
-- Section 7: Pruned DFS checker, 13 kernel-verified facts, and soundness
-- ============================================================================

def updHasLe (b : ℕ) (h : Bool) (d : ℕ) : Bool := h || (1 ≤ d && d ≤ b)
def updHasGe (b : ℕ) (h : Bool) (d : ℕ) : Bool := h || (b ≤ d)

def isPruned (isA3 : Bool) (targetR : ℕ) (cRf : Bool) (zeros : ℕ) (inSt : State8) : Bool :=
  let maxOut := if isA3 then 3 else if cRf then 3 else 4
  if targetR ≤ 2 then !canReach isA3 targetR inSt || (b2n cRf + maxOut ≤ zeros + targetR)
  else zeros > 0

def checkLeaf (isA3 : Bool) (targetR : ℕ) (cRf : Bool)
    (cL cRo : Bool) (zeros : ℕ) (inSt outSt : State8) (hLe hGe ne : Bool) : Bool :=
  let a := if isA3 then 3 else 6
  let ok0 :=
    if ne && (cL == cRo) && hLe && hGe then
      if targetR == 3 then
        if isExc3 inSt then true else b2n cRf + pot6 outSt ≤ zeros + pot3 inSt
      else
        if potIn isA3 inSt == targetR && !(isA3 && isExc3 inSt) then
          b2n cRf + potOut isA3 outSt ≤ zeros + targetR
        else true
    else true
  let totC := 2 * a + b2n cL
  let cMid := decide (10 ≤ totC)
  let dC := totC % 10
  let ok1 :=
    if cMid == cRo then
      let outC := addOut isA3 outSt dC 1
      if targetR == 3 then
        if isExc3 inSt then true else b2n cRf + pot6 outC ≤ zeros + pot3 inSt
      else
        if potIn isA3 inSt == targetR && !(isA3 && isExc3 inSt) then
          b2n cRf + potOut isA3 outC ≤ zeros + targetR
        else true
    else true
  ok0 && ok1

def checkChildren
    (rec : ℕ → ℕ → Bool → Bool → ℕ → State8 → State8 → Bool → Bool → Bool → Bool)
    (isA3 : Bool) (targetR : ℕ) (pu pv : ℕ) (cL cRo : Bool)
    (zeros : ℕ) (inSt outSt : State8) (hLe hGe ne : Bool) : Bool :=
  let a := if isA3 then 3 else 6
  let b := if isA3 then 6 else 3
  let us := if isA3 then [9, 8, 7, 6, 5, 4, 3] else [9, 8, 7, 6]
  let vs := if isA3 then [1, 2, 3] else [1, 2, 3, 4, 5, 6]
  us.all fun u =>
    if u > pu then true
    else if targetR ≤ 2 && !canReach isA3 targetR (addIn isA3 inSt u 1) then true
    else
      vs.all fun v =>
        if v < pv || (u == pu && v == pv) || (u == a && v == a) || (!ne && targetR == 3 && u + v < 11) then true
        else
          let s := u + v
          let totL := s + b2n cL
          let dL0 := totL % 10
          let cL1 := decide (10 ≤ totL)
          let dL1 := (s + b2n cL1) % 10
          let checkCR (cRi : Bool) : Bool :=
            let totR := s + b2n cRi
            if decide (10 ≤ totR) != cRo then true
            else
              let dR0 := totR % 10
              let dR1 := (s + b2n cRo) % 10
              let ks := if (cL != cL1) || (cRi != cRo) then [1, 2, 3] else [1, 2]
              ks.all fun k =>
                let z0 := (if dL0 == 0 then 1 else 0) + (if dR0 == 0 then 1 else 0)
                let z1 := (if dL1 == 0 then 1 else 0) + (if dR1 == 0 then 1 else 0)
                let nz := zeros + z0 + (k - 1) * z1
                let inSt' := addIn isA3 (addIn isA3 inSt u k) v k
                let out0 := addOut isA3 (addOut isA3 outSt dL0 1) dR0 1
                let outSt' := if k > 1 then addOut isA3 (addOut isA3 out0 dL1 (k - 1)) dR1 (k - 1) else out0
                let hLe0 := updHasLe b (updHasLe b hLe dL0) dR0
                let hGe0 := updHasGe b (updHasGe b hGe dL0) dR0
                let hLe' := if k > 1 then updHasLe b (updHasLe b hLe0 dL1) dR1 else hLe0
                let hGe' := if k > 1 then updHasGe b (updHasGe b hGe0 dL1) dR1 else hGe0
                rec u v cL1 cRi nz inSt' outSt' hLe' hGe' true
          checkCR false && checkCR true

def checkDFS (isA3 : Bool) (targetR : ℕ) (cRf : Bool) :
    ℕ → ℕ → ℕ → Bool → Bool → ℕ → State8 → State8 → Bool → Bool → Bool → Bool
  | 0, _, _, cL, cRo, zeros, inSt, outSt, hLe, hGe, ne =>
      if isPruned isA3 targetR cRf zeros inSt then true
      else checkLeaf isA3 targetR cRf cL cRo zeros inSt outSt hLe hGe ne
  | fuel' + 1, pu, pv, cL, cRo, zeros, inSt, outSt, hLe, hGe, ne =>
      if isPruned isA3 targetR cRf zeros inSt then true
      else checkLeaf isA3 targetR cRf cL cRo zeros inSt outSt hLe hGe ne &&
           checkChildren (checkDFS isA3 targetR cRf fuel') isA3 targetR pu pv cL cRo zeros inSt outSt hLe hGe ne

def runCheck (isA3 : Bool) (targetR : ℕ) (cRf : Bool) : Bool :=
  let outInit := if cRf then addOut isA3 emptyS 1 1 else emptyS
  checkDFS isA3 targetR cRf 9 9 0 false cRf 0 emptyS outInit cRf false false

lemma chk_3_0_f : runCheck true 0 false = true := by decide +kernel
lemma chk_3_0_t : runCheck true 0 true = true := by decide +kernel
lemma chk_3_1_f : runCheck true 1 false = true := by decide +kernel
lemma chk_3_1_t : runCheck true 1 true = true := by decide +kernel
lemma chk_3_2_f : runCheck true 2 false = true := by decide +kernel
lemma chk_3_2_t : runCheck true 2 true = true := by decide +kernel
lemma chk_3_3_t : runCheck true 3 true = true := by decide +kernel
lemma chk_6_0_f : runCheck false 0 false = true := by decide +kernel
lemma chk_6_0_t : runCheck false 0 true = true := by decide +kernel
lemma chk_6_1_f : runCheck false 1 false = true := by decide +kernel
lemma chk_6_1_t : runCheck false 1 true = true := by decide +kernel
lemma chk_6_2_f : runCheck false 2 false = true := by decide +kernel
lemma chk_6_2_t : runCheck false 2 true = true := by decide +kernel

lemma b2n_decide_ge10 {x : ℕ} (hx : x < 20) : b2n (decide (10 ≤ x)) = x / 10 := by
  by_cases h : 10 ≤ x
  · simp [b2n, h]; omega
  · simp [b2n, h]; omega

lemma eq_of_b2n_eq {a b : Bool} (h : b2n a = b2n b) : a = b := by
  cases a <;> cases b <;> simp [b2n] at h ⊢

lemma updHasLe_iff (b : ℕ) (h : Bool) (d : ℕ) :
    updHasLe b h d = true ↔ h = true ∨ (1 ≤ d ∧ d ≤ b) := by
  simp [updHasLe]

lemma updHasGe_iff (b : ℕ) (h : Bool) (d : ℕ) :
    updHasGe b h d = true ↔ h = true ∨ b ≤ d := by
  simp [updHasGe]

lemma addOut_stateOfList_comm (isA3 : Bool) (L : List ℕ) (d₁ k₁ d₂ k₂ : ℕ) :
    addOut isA3 (addOut isA3 (stateOfList (!isA3) L) d₁ k₁) d₂ k₂ =
    addOut isA3 (addOut isA3 (stateOfList (!isA3) L) d₂ k₂) d₁ k₁ := by
  rw [addOut_stateOfList, addOut_stateOfList, addOut_stateOfList, addOut_stateOfList]
  apply stateOfList_perm
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append]
  omega

lemma out_run_trunc (isA3 : Bool) (s : State8) (d0 d1 k k' : ℕ)
    (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (heq : (d0 = d1 ∧ min k' 2 = min k 2) ∨ min (k' - 1) 2 = min (k - 1) 2) :
    addOut isA3 (addOut isA3 s d0 1) d1 (k' - 1) =
    addOut isA3 (addOut isA3 s d0 1) d1 (k - 1) := by
  rcases heq with ⟨rfl, hm⟩ | hm
  · rw [addOut_add, addOut_add, show 1 + (k' - 1) = k' by omega, show 1 + (k - 1) = k by omega,
        ← addOut_min2, hm, addOut_min2]
  · rw [← addOut_min2 isA3 _ d1 (k' - 1), hm, addOut_min2]

lemma isPruned_sound (isA3 : Bool) (targetR : ℕ) (cRf : Bool)
    (zeros : ℕ) (inSt : State8) (inPref outPref : List ℕ)
    (runs : List (ℕ × ℕ × ℕ)) (c : ℕ) (cL : Bool)
    (hpr : isPruned isA3 targetR cRf zeros inSt = true)
    (hIn : inSt = stateOfList isA3 inPref)
    (hZ : zeros ≤ outPref.count 0)
    (hC1 : cRf = true → 1 ∈ outPref)
    (hNoExc : (isA3 && isExc3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c))) = false)
    (hMode : (targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c)) = targetR) ∨
             (targetR = 3 ∧ isA3 = true ∧ cRf = true ∧
              (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1).count 0 = 0)) :
    b2n cRf + potOut isA3 (stateOfList (!isA3) (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1)) ≤
      (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1).count 0 +
      potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c)) := by
  set a := if isA3 then 3 else 6
  set finalIn := inPref ++ expand a runs c
  set finalOut := outPref ++ (evalExpand a runs c (b2n cL)).1
  have hmaxOut : potOut isA3 (stateOfList (!isA3) finalOut) ≤ (if isA3 then 3 else if cRf then 3 else 4) := by
    cases isA3
    · dsimp only [potOut, Bool.false_eq_true, ↓reduceIte]
      cases cRf
      · exact pot3_le_four _
      · apply pot3_le_three_of_c1
        have h1m : 1 ∈ finalOut := List.mem_append_left _ (hC1 rfl)
        have h1p : 0 < finalOut.count 1 := List.count_pos_iff.mpr h1m
        intro h0
        have := capOf_eq_c0 h0
        omega
    · exact pot6_le_three _
  have hZfin : zeros ≤ finalOut.count 0 := by
    simp only [finalOut, List.count_append]; omega
  unfold isPruned at hpr
  dsimp only at hpr
  rcases hMode with ⟨ht2, hpot⟩ | ⟨rfl, rfl, rfl, hz0⟩
  · simp only [ht2, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpr
    rcases hpr with hncr | hle
    · exfalso
      have hcr := canReach_of_eq isA3 targetR ht2 (stateOfList isA3 finalIn) hpot hNoExc
      have hleS : stateLe inSt (stateOfList isA3 finalIn) = true := by
        rw [hIn]; exact stateLe_stateOfList_append isA3 inPref (expand a runs c)
      have hcr0 := canReach_of_le isA3 targetR hleS hcr
      rw [hcr0] at hncr; cases hncr
    · rw [hpot]; omega
  · simp only [show ¬(3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hpr
    omega

lemma checkLeaf_sound (isA3 : Bool) (targetR : ℕ) (cRf : Bool)
    (cL cRo : Bool) (zeros : ℕ) (inSt outSt : State8) (hLe hGe ne : Bool)
    (inPref outPref : List ℕ) (c : ℕ)
    (hleaf : checkLeaf isA3 targetR cRf cL cRo zeros inSt outSt hLe hGe ne = true)
    (hne : ne = true ∨ 1 ≤ c)
    (hcar : (evalExpand (if isA3 then 3 else 6) [] c (b2n cL)).2 = b2n cRo)
    (hIn : inSt = stateOfList isA3 inPref)
    (hOut : outSt = stateOfList (!isA3) outPref)
    (hZ : zeros ≤ outPref.count 0)
    (hhLe : hLe = true ↔ ∃ d ∈ outPref, 1 ≤ d ∧ d ≤ (if isA3 then 6 else 3))
    (hhGe : hGe = true ↔ ∃ d ∈ outPref, (if isA3 then 6 else 3) ≤ d)
    (hBoth : 1 ≤ c ∨ ((∃ d ∈ outPref ++ (evalExpand (if isA3 then 3 else 6) [] c (b2n cL)).1,
                         1 ≤ d ∧ d ≤ (if isA3 then 6 else 3)) ∧
                      (∃ d ∈ outPref ++ (evalExpand (if isA3 then 3 else 6) [] c (b2n cL)).1,
                         (if isA3 then 6 else 3) ≤ d)))
    (hNoExc : (isA3 && isExc3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) [] c))) = false)
    (hMode : (targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) [] c)) = targetR) ∨
             (targetR = 3 ∧ isA3 = true ∧ cRf = true)) :
    b2n cRf + potOut isA3 (stateOfList (!isA3) (outPref ++ (evalExpand (if isA3 then 3 else 6) [] c (b2n cL)).1)) ≤
      (outPref ++ (evalExpand (if isA3 then 3 else 6) [] c (b2n cL)).1).count 0 +
      potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) [] c)) := by
  set a := if isA3 then 3 else 6
  set b := if isA3 then 6 else 3
  set finalIn := inPref ++ expand a [] c
  set finalOut := outPref ++ (evalExpand a [] c (b2n cL)).1
  have hfinalInSt : stateOfList isA3 finalIn = inSt := by
    rw [hIn]
    have hp : finalIn.Perm (List.replicate c a ++ inPref) := by
      simpa [finalIn, expand] using List.perm_append_comm
    rw [stateOfList_perm hp, stateOfList_replicate_med]
  have hZfin : zeros ≤ finalOut.count 0 := by
    simp only [finalOut, List.count_append]; omega
  unfold checkLeaf at hleaf
  dsimp only at hleaf
  obtain ⟨hok0, hok1⟩ := Bool.and_eq_true_iff.mp hleaf
  cases c with
  | zero =>
    have hne_t : ne = true := by rcases hne with h | h <;> simp_all
    have hcEq : cL = cRo := by
      simp only [evalExpand, ↓reduceIte] at hcar
      cases cL <;> cases cRo <;> simp [b2n] at hcar ⊢
    have hfinOut : finalOut = outPref := by simp [finalOut, evalExpand]
    have hfinOutSt : stateOfList (!isA3) finalOut = outSt := by rw [hOut, hfinOut]
    rcases hBoth with hc1 | ⟨hl, hg⟩
    · omega
    · change ∃ d ∈ finalOut, 1 ≤ d ∧ d ≤ b at hl
      change ∃ d ∈ finalOut, b ≤ d at hg
      rw [hfinOut] at hl hg
      have hhLe_t : hLe = true := hhLe.mpr hl
      have hhGe_t : hGe = true := hhGe.mpr hg
      simp only [hne_t, hcEq, beq_self_eq_true, hhLe_t, hhGe_t, Bool.and_self, ↓reduceIte] at hok0
      change b2n cRf + potOut isA3 (stateOfList (!isA3) finalOut) ≤ finalOut.count 0 + potIn isA3 (stateOfList isA3 finalIn)
      rw [hfinalInSt, hfinOutSt]
      rcases hMode with ⟨ht2, hpot⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hfinalInSt] at hpot hNoExc
        simp only [show (targetR == 3) = false by rw [beq_eq_false_iff_ne]; omega,
                   Bool.false_eq_true, ↓reduceIte,
                   hpot, beq_self_eq_true, hNoExc, Bool.not_false, Bool.and_self,
                   decide_eq_true_eq] at hok0
        rw [hpot]
        omega
      · rw [hfinalInSt] at hNoExc
        simp only [Bool.true_and] at hNoExc
        simp only [beq_self_eq_true, hNoExc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok0
        exact le_trans hok0 (Nat.add_le_add_right hZfin _)
  | succ c' =>
    have hcMid : decide (10 ≤ 2 * (if isA3 then 3 else 6) + b2n cL) = cRo := by
      apply eq_of_b2n_eq
      rw [b2n_decide_ge10 (by cases isA3 <;> cases cL <;> decide)]
      simpa [evalExpand, a] using hcar
    have hmed_d : (2 * a + (2 * a + b2n cL) / 10) % 10 = b := by
      cases isA3 <;> cases cL <;> decide
    have hfinOutSt : stateOfList (!isA3) finalOut = addOut isA3 outSt ((2 * a + b2n cL) % 10) 1 := by
      rw [hOut, addOut_stateOfList]
      have hp : finalOut.Perm (List.replicate c' b ++ (List.replicate 1 ((2 * a + b2n cL) % 10) ++ outPref)) := by
        simp only [finalOut, evalExpand, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                   Nat.add_sub_cancel, hmed_d, List.replicate_one, List.singleton_append]
        rw [List.perm_iff_count]
        intro x
        simp only [List.count_append, List.count_cons]
        omega
      rw [stateOfList_perm hp]
      have hmb : (if (!isA3) then 3 else 6) = b := by cases isA3 <;> rfl
      rw [← hmb, stateOfList_replicate_med]
    simp only [hcMid, beq_self_eq_true, ↓reduceIte] at hok1
    change b2n cRf + potOut isA3 (stateOfList (!isA3) finalOut) ≤ finalOut.count 0 + potIn isA3 (stateOfList isA3 finalIn)
    rw [hfinalInSt, hfinOutSt]
    dsimp only [a]
    rcases hMode with ⟨ht2, hpot⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hfinalInSt] at hpot hNoExc
      simp only [show (targetR == 3) = false by rw [beq_eq_false_iff_ne]; omega,
                 Bool.false_eq_true, ↓reduceIte,
                 hpot, beq_self_eq_true, hNoExc, Bool.not_false, Bool.and_self,
                 decide_eq_true_eq] at hok1
      rw [hpot]
      omega
    · rw [hfinalInSt] at hNoExc
      simp only [Bool.true_and] at hNoExc
      simp only [beq_self_eq_true, hNoExc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok1
      exact le_trans hok1 (Nat.add_le_add_right hZfin _)

lemma checkDFS_sound (isA3 : Bool) (targetR : ℕ) (cRf : Bool) :
    ∀ (fuel pu pv : ℕ) (cL cRo : Bool) (zeros : ℕ)
      (inSt outSt : State8) (hLe hGe ne : Bool)
      (inPref outPref : List ℕ) (runs : List (ℕ × ℕ × ℕ)) (c : ℕ),
      checkDFS isA3 targetR cRf fuel pu pv cL cRo zeros inSt outSt hLe hGe ne = true →
      pu ≤ 9 →
      ValidRuns (if isA3 then 3 else 6) pu pv runs →
      runs.length ≤ fuel →
      (ne = true ∨ runs ≠ [] ∨ 1 ≤ c) →
      (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).2 = b2n cRo →
      inSt = stateOfList isA3 inPref →
      outSt = stateOfList (!isA3) outPref →
      zeros ≤ outPref.count 0 →
      (hLe = true ↔ ∃ d ∈ outPref, 1 ≤ d ∧ d ≤ (if isA3 then 6 else 3)) →
      (hGe = true ↔ ∃ d ∈ outPref, (if isA3 then 6 else 3) ≤ d) →
      (cRf = true → 1 ∈ outPref) →
      (1 ≤ c ∨ ((∃ d ∈ outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1,
                   1 ≤ d ∧ d ≤ (if isA3 then 6 else 3)) ∧
                (∃ d ∈ outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1,
                   (if isA3 then 6 else 3) ≤ d))) →
      (isA3 && isExc3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c))) = false →
      ((targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c)) = targetR) ∨
       (targetR = 3 ∧ isA3 = true ∧ cRf = true ∧
        (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1).count 0 = 0 ∧
        (ne = false → cL = false ∧ cRo = true))) →
      b2n cRf + potOut isA3 (stateOfList (!isA3) (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1)) ≤
        (outPref ++ (evalExpand (if isA3 then 3 else 6) runs c (b2n cL)).1).count 0 +
        potIn isA3 (stateOfList isA3 (inPref ++ expand (if isA3 then 3 else 6) runs c)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pu pv cL cRo zeros inSt outSt hLe hGe ne inPref outPref runs c
      hchk hpu hval hflen hne hcar hIn hOut hZ hhLe hhGe hC1 hBoth hNoExc hMode
    cases runs with
    | cons _ _ => simp at hflen
    | nil =>
      simp only [checkDFS] at hchk
      split_ifs at hchk with hpr
      · exact isPruned_sound isA3 targetR cRf zeros inSt inPref outPref [] c cL
          hpr hIn hZ hC1 hNoExc (hMode.imp id fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩)
      · exact checkLeaf_sound isA3 targetR cRf cL cRo zeros inSt outSt hLe hGe ne inPref outPref c
          hchk (by rcases hne with h | h | h; exact Or.inl h; exact absurd rfl h; exact Or.inr h)
          hcar hIn hOut hZ hhLe hhGe hBoth hNoExc
          (hMode.imp id fun ⟨h1, h2, h3, _, _⟩ => ⟨h1, h2, h3⟩)
  | succ fuel' ih =>
    intro pu pv cL cRo zeros inSt outSt hLe hGe ne inPref outPref runs c
      hchk hpu hval hflen hne hcar hIn hOut hZ hhLe hhGe hC1 hBoth hNoExc hMode
    set a := if isA3 then 3 else 6
    set b := if isA3 then 6 else 3
    set finalIn := inPref ++ expand a runs c
    set finalOut := outPref ++ (evalExpand a runs c (b2n cL)).1
    set finalInSt := stateOfList isA3 finalIn
    set finalOutSt := stateOfList (!isA3) finalOut
    simp only [checkDFS] at hchk
    split_ifs at hchk with hpr
    · exact isPruned_sound isA3 targetR cRf zeros inSt inPref outPref runs c cL
        hpr hIn hZ hC1 hNoExc (hMode.imp id fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩)
    · obtain ⟨hleaf, hch⟩ := Bool.and_eq_true_iff.mp hchk
      cases runs with
      | nil =>
        exact checkLeaf_sound isA3 targetR cRf cL cRo zeros inSt outSt hLe hGe ne inPref outPref c
          hleaf (by rcases hne with h | h | h; exact Or.inl h; exact absurd rfl h; exact Or.inr h)
          hcar hIn hOut hZ hhLe hhGe hBoth hNoExc
          (hMode.imp id fun ⟨h1, h2, h3, _, _⟩ => ⟨h1, h2, h3⟩)
      | cons hd tl =>
        rcases hd with ⟨u, v, k⟩
        rcases hval with ⟨hu1, hu2, hv1, hv2, hv3, hne_uv, hne_aa, hk, htl⟩
        unfold checkChildren at hch
        dsimp only at hch
        have hu_mem : u ∈ (if isA3 then [9, 8, 7, 6, 5, 4, 3] else [9, 8, 7, 6]) := by
          dsimp only [a] at hu1
          cases isA3 <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hu1 ⊢ <;> omega
        have hv_mem : v ∈ (if isA3 then [1, 2, 3] else [1, 2, 3, 4, 5, 6]) := by
          dsimp only [a] at hv2
          cases isA3 <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hv2 ⊢ <;> omega
        have hchk_u := List.all_eq_true.mp hch u hu_mem
        simp only [show ¬(u > pu) by omega, ↓reduceIte] at hchk_u
        have hnot_prune_u : (targetR ≤ 2 && !canReach isA3 targetR (addIn isA3 inSt u 1)) = false := by
          cases hle2 : decide (targetR ≤ 2)
          · simp
          · simp only [Bool.true_and, Bool.not_eq_false']
            have ht2 : targetR ≤ 2 := of_decide_eq_true hle2
            rcases hMode with ⟨_, hpot⟩ | ⟨rfl, _⟩
            · have hcr := canReach_of_eq isA3 targetR ht2 finalInSt hpot hNoExc
              have hleS : stateLe (addIn isA3 inSt u 1) finalInSt = true := by
                change stateLe (addIn isA3 inSt u 1) (stateOfList isA3 finalIn) = true
                rw [hIn, addIn_stateOfList]
                have hp : finalIn.Perm ((List.replicate 1 u ++ inPref) ++
                    (List.replicate (k - 1) u ++ expand a tl c ++ List.replicate k v)) := by
                  rw [List.perm_iff_count]
                  intro x
                  simp only [finalIn, expand, List.count_append, List.count_replicate]
                  split_ifs <;> omega
                rw [stateOfList_perm hp]
                exact stateLe_stateOfList_append isA3 _ _
              exact canReach_of_le isA3 targetR hleS hcr
            · omega
        simp only [hnot_prune_u, Bool.false_eq_true, ↓reduceIte] at hchk_u
        have hchk_v := List.all_eq_true.mp hchk_u v hv_mem
        have huv11 : (!ne && targetR == 3 && decide (u + v < 11)) = false := by
          cases hne_c : ne
          · cases htr : (targetR == 3)
            · simp
            · have ht3 : targetR = 3 := of_decide_eq_true htr
              rcases hMode with ⟨ht2, _⟩ | ⟨_, rfl, rfl, hz0, hinit⟩
              · omega
              · obtain ⟨hcL0, hcRo1⟩ := hinit hne_c
                subst hcL0; subst hcRo1
                have hmidc := evalExpand_carry_le 3 u v (by decide) (by omega) tl htl c ((u + v) / 10) (by omega)
                simp only [finalOut, a, evalExpand, b2n, Bool.false_eq_true, ↓reduceIte,
                           Nat.add_zero, List.count_append, List.count_cons] at hcar hz0
                have hnot10 : u + v ≠ 10 := by
                  intro h10
                  simp only [show (u + v) % 10 = 0 by omega, beq_self_eq_true, ↓reduceIte] at hz0
                  omega
                have hge11 : 11 ≤ u + v := by
                  by_contra hlt
                  have h9 : u + v = 9 ∧ (evalExpand 3 tl c ((u + v) / 10)).2 = 1 := by omega
                  simp only [show (u + v + (evalExpand 3 tl c ((u + v) / 10)).2) % 10 = 0 by omega,
                             beq_self_eq_true, ↓reduceIte] at hz0
                  omega
                simp [show ¬(u + v < 11) by omega]
          · simp
        have hskip_v : (decide (v < pv) || (u == pu && v == pv) ||
            (u == (if isA3 then 3 else 6) && v == (if isA3 then 3 else 6)) ||
            (!ne && targetR == 3 && decide (u + v < 11))) = false := by
          simp only [huv11, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                     decide_eq_false_iff_not, beq_eq_false_iff_ne]
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · by_cases h1 : u = pu
            · right; intro h2; exact hne_uv ⟨h1, h2⟩
            · left; exact h1
          · by_cases h1 : u = (if isA3 then 3 else 6)
            · right; intro h2; exact hne_aa ⟨h1, h2⟩
            · left; exact h1
        simp only [hskip_v, Bool.false_eq_true, ↓reduceIte] at hchk_v
        set s := u + v
        set cL1 := decide (10 ≤ s + b2n cL)
        have hcL1_eq : b2n cL1 = (s + b2n cL) / 10 :=
          b2n_decide_ge10 (by cases cL <;> simp [b2n] <;> omega)
        have hmid_le := evalExpand_carry_le a u v (by cases isA3 <;> decide) (by omega) tl htl c ((s + b2n cL) / 10) (by cases cL <;> simp [b2n] <;> omega)
        set cRi := decide ((evalExpand a tl c (b2n cL1)).2 = 1)
        have hcRi_eq : b2n cRi = (evalExpand a tl c (b2n cL1)).2 := by
          have hle : (evalExpand a tl c (b2n cL1)).2 ≤ 1 := by rw [hcL1_eq]; exact hmid_le
          dsimp only [cRi]
          cases h : (evalExpand a tl c (b2n cL1)).2 with
          | zero => rfl
          | succ m =>
            have hm0 : m = 0 := by omega
            subst hm0; rfl
        have hcRo_eq : decide (10 ≤ s + b2n cRi) = cRo := by
          apply eq_of_b2n_eq
          rw [b2n_decide_ge10 (by cases cRi <;> simp [b2n] <;> omega), hcRi_eq, hcL1_eq]
          simpa [evalExpand, s] using hcar
        have hchk_cRi :
            (let dR0 := (s + b2n cRi) % 10
             let dR1 := (s + b2n cRo) % 10
             let ks := if (cL != cL1) || (cRi != cRo) then [1, 2, 3] else [1, 2]
             ks.all fun k' =>
               let dL0 := (s + b2n cL) % 10
               let dL1 := (s + b2n cL1) % 10
               let z0 := (if dL0 == 0 then 1 else 0) + (if dR0 == 0 then 1 else 0)
               let z1 := (if dL1 == 0 then 1 else 0) + (if dR1 == 0 then 1 else 0)
               let nz := zeros + z0 + (k' - 1) * z1
               let inSt' := addIn isA3 (addIn isA3 inSt u k') v k'
               let out0 := addOut isA3 (addOut isA3 outSt dL0 1) dR0 1
               let outSt' := if k' > 1 then addOut isA3 (addOut isA3 out0 dL1 (k' - 1)) dR1 (k' - 1) else out0
               let hLe0 := updHasLe b (updHasLe b hLe dL0) dR0
               let hGe0 := updHasGe b (updHasGe b hGe dL0) dR0
               let hLe' := if k' > 1 then updHasLe b (updHasLe b hLe0 dL1) dR1 else hLe0
               let hGe' := if k' > 1 then updHasGe b (updHasGe b hGe0 dL1) dR1 else hGe0
               checkDFS isA3 targetR cRf fuel' u v cL1 cRi nz inSt' outSt' hLe' hGe' true) = true := by
          have ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hchk_v
          cases hci : cRi
          · have hro : decide (10 ≤ s + b2n false) = cRo := by rw [← hci]; exact hcRo_eq
            simp only [hro, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hf
            exact hf
          · have hro : decide (10 ≤ s + b2n true) = cRo := by rw [← hci]; exact hcRo_eq
            simp only [hro, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
            exact ht
        set k' := min k (if (cL != cL1) || (cRi != cRo) then 3 else 2)
        have hk'_mem : k' ∈ (if (cL != cL1) || (cRi != cRo) then [1, 2, 3] else [1, 2]) := by
          simp only [k']
          split_ifs <;> (simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        have hchk_next := List.all_eq_true.mp hchk_cRi k' hk'_mem
        set dL0 := (s + b2n cL) % 10
        set dL1 := (s + b2n cL1) % 10
        set dR0 := (s + b2n cRi) % 10
        set dR1 := (s + b2n cRo) % 10
        set leftOut := dL0 :: List.replicate (k - 1) dL1
        set rightOut := dR0 :: List.replicate (k - 1) dR1
        set inPref' := List.replicate k v ++ List.replicate k u ++ inPref
        set outPref' := leftOut ++ rightOut ++ outPref
        have hpermIn : (inPref' ++ expand a tl c).Perm finalIn := by
          rw [List.perm_iff_count]
          intro x
          simp only [inPref', finalIn, expand, List.count_append]
          omega
        have hpermOut : (outPref' ++ (evalExpand a tl c (b2n cL1)).1).Perm finalOut := by
          have hcL1_div : (u + v + b2n cL) / 10 = b2n cL1 := hcL1_eq.symm
          have hcRi_div : (evalExpand a tl c (b2n cL1)).2 = b2n cRi := hcRi_eq.symm
          have hcRo_div : (u + v + b2n cRi) / 10 = b2n cRo := by
            rw [← hcRo_eq]
            exact (b2n_decide_ge10 (by cases cRi <;> simp [b2n] <;> omega)).symm
          have heval : (evalExpand a ((u, v, k) :: tl) c (b2n cL)).1 =
              leftOut ++ (evalExpand a tl c (b2n cL1)).1 ++ rightOut := by
            simp only [evalExpand, hcL1_div, hcRi_div, hcRo_div]
            rfl
          rw [List.perm_iff_count]
          intro x
          simp only [outPref', finalOut, heval, List.count_append]
          omega
        have hIn' : addIn isA3 (addIn isA3 inSt u k') v k' = stateOfList isA3 inPref' := by
          have hmk : min k' 2 = min k 2 := by
            simp only [k']; split_ifs <;> omega
          rw [← addIn_min2 isA3 _ v k', hmk, addIn_min2,
              ← addIn_min2 isA3 inSt u k', hmk, addIn_min2,
              hIn, addIn_stateOfList, addIn_stateOfList, ← List.append_assoc]
        have hOut' :
            (if k' > 1 then addOut isA3 (addOut isA3 (addOut isA3 (addOut isA3 outSt dL0 1) dR0 1) dL1 (k' - 1)) dR1 (k' - 1)
             else addOut isA3 (addOut isA3 outSt dL0 1) dR0 1) =
            stateOfList (!isA3) outPref' := by
          have hcondL : (dL0 = dL1 ∧ min k' 2 = min k 2) ∨ min (k' - 1) 2 = min (k - 1) 2 := by
            by_cases hfl : cL = cL1
            · left
              refine ⟨by simp [dL0, dL1, hfl], ?_⟩
              simp only [k']; split_ifs <;> omega
            · right
              have hne_b : (cL != cL1) = true := bne_iff_ne.mpr hfl
              simp only [k', hne_b, Bool.true_or, ↓reduceIte]
              omega
          have hcondR : (dR0 = dR1 ∧ min k' 2 = min k 2) ∨ min (k' - 1) 2 = min (k - 1) 2 := by
            by_cases hfr : cRi = cRo
            · left
              refine ⟨by simp [dR0, dR1, hfr], ?_⟩
              simp only [k']; split_ifs <;> omega
            · right
              have hne_b : (cRi != cRo) = true := bne_iff_ne.mpr hfr
              simp only [k', hne_b, Bool.or_true, ↓reduceIte]
              omega
          have hk'1 : 1 ≤ k' := by simp only [k']; split_ifs <;> omega
          have hrew :
              (if k' > 1 then addOut isA3 (addOut isA3 (addOut isA3 (addOut isA3 outSt dL0 1) dR0 1) dL1 (k' - 1)) dR1 (k' - 1)
               else addOut isA3 (addOut isA3 outSt dL0 1) dR0 1) =
              addOut isA3 (addOut isA3 (addOut isA3 (addOut isA3 outSt dL0 1) dL1 (k' - 1)) dR0 1) dR1 (k' - 1) := by
            split_ifs with h
            · rw [hOut, addOut_stateOfList, addOut_stateOfList_comm]
            · have hk'eq : k' = 1 := by omega
              rw [hk'eq]
              simp [addOut_zero]
          rw [hrew, out_run_trunc isA3 outSt dL0 dL1 k k' hk hk'1 hcondL,
              out_run_trunc isA3 _ dR0 dR1 k k' hk hk'1 hcondR,
              hOut, addOut_stateOfList, addOut_stateOfList, addOut_stateOfList, addOut_stateOfList]
          apply stateOfList_perm
          rw [List.perm_iff_count]
          intro x
          simp only [outPref', leftOut, rightOut, List.count_append, List.count_cons, List.count_replicate]
          split_ifs <;> omega
        have hZ' : zeros + ((if dL0 == 0 then 1 else 0) + (if dR0 == 0 then 1 else 0)) +
            (k' - 1) * ((if dL1 == 0 then 1 else 0) + (if dR1 == 0 then 1 else 0)) ≤ outPref'.count 0 := by
          have hkle : k' ≤ k := by simp only [k']; split_ifs <;> omega
          simp only [outPref', leftOut, rightOut, List.count_append, List.count_cons, List.count_replicate, beq_iff_eq]
          have h5 : (if dL1 = 0 then k - 1 else 0) = (k - 1) * (if dL1 = 0 then 1 else 0) := by
            by_cases h : dL1 = 0 <;> simp [h]
          have h6 : (if dR1 = 0 then k - 1 else 0) = (k - 1) * (if dR1 = 0 then 1 else 0) := by
            by_cases h : dR1 = 0 <;> simp [h]
          have hmul : (k' - 1) * ((if dL1 = 0 then 1 else 0) + (if dR1 = 0 then 1 else 0)) ≤
              (k - 1) * ((if dL1 = 0 then 1 else 0) + (if dR1 = 0 then 1 else 0)) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [h5, h6]
          split_ifs at hmul ⊢ <;> omega
        have hk'_gt1 : k' > 1 ↔ k > 1 := by simp only [k']; split_ifs <;> omega
        have hhLe' : (if k' > 1 then updHasLe b (updHasLe b (updHasLe b (updHasLe b hLe dL0) dR0) dL1) dR1
                      else updHasLe b (updHasLe b hLe dL0) dR0) = true ↔
                      ∃ d ∈ outPref', 1 ≤ d ∧ d ≤ b := by
          split_ifs with hgt
          · have hk2 : 2 ≤ k := by have := hk'_gt1.mp hgt; omega
            simp only [updHasLe_iff, hhLe, outPref', leftOut, rightOut, List.mem_append,
                       List.mem_cons, List.mem_replicate]
            constructor
            · rintro ((((⟨d, hm, h⟩ | h) | h) | h) | h)
              · exact ⟨d, Or.inr hm, h⟩
              · exact ⟨dL0, Or.inl (Or.inl (Or.inl rfl)), h⟩
              · exact ⟨dR0, Or.inl (Or.inr (Or.inl rfl)), h⟩
              · exact ⟨dL1, Or.inl (Or.inl (Or.inr ⟨by omega, rfl⟩)), h⟩
              · exact ⟨dR1, Or.inl (Or.inr (Or.inr ⟨by omega, rfl⟩)), h⟩
            · rintro ⟨d, ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | hm, h⟩
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inr h
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨d, hm, h⟩)))
          · have hk1 : k = 1 := by have := mt hk'_gt1.mpr hgt; omega
            simp only [updHasLe_iff, hhLe, outPref', leftOut, rightOut, hk1, Nat.sub_self,
                       List.replicate_zero, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ((⟨d, hm, h⟩ | h) | h)
              · exact ⟨d, Or.inr hm, h⟩
              · exact ⟨dL0, Or.inl (Or.inl rfl), h⟩
              · exact ⟨dR0, Or.inl (Or.inr rfl), h⟩
            · rintro ⟨d, (rfl | rfl) | hm, h⟩
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl ⟨d, hm, h⟩)
        have hhGe' : (if k' > 1 then updHasGe b (updHasGe b (updHasGe b (updHasGe b hGe dL0) dR0) dL1) dR1
                      else updHasGe b (updHasGe b hGe dL0) dR0) = true ↔
                      ∃ d ∈ outPref', b ≤ d := by
          split_ifs with hgt
          · have hk2 : 2 ≤ k := by have := hk'_gt1.mp hgt; omega
            simp only [updHasGe_iff, hhGe, outPref', leftOut, rightOut, List.mem_append,
                       List.mem_cons, List.mem_replicate]
            constructor
            · rintro ((((⟨d, hm, h⟩ | h) | h) | h) | h)
              · exact ⟨d, Or.inr hm, h⟩
              · exact ⟨dL0, Or.inl (Or.inl (Or.inl rfl)), h⟩
              · exact ⟨dR0, Or.inl (Or.inr (Or.inl rfl)), h⟩
              · exact ⟨dL1, Or.inl (Or.inl (Or.inr ⟨by omega, rfl⟩)), h⟩
              · exact ⟨dR1, Or.inl (Or.inr (Or.inr ⟨by omega, rfl⟩)), h⟩
            · rintro ⟨d, ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | hm, h⟩
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inr h
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨d, hm, h⟩)))
          · have hk1 : k = 1 := by have := mt hk'_gt1.mpr hgt; omega
            simp only [updHasGe_iff, hhGe, outPref', leftOut, rightOut, hk1, Nat.sub_self,
                       List.replicate_zero, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ((⟨d, hm, h⟩ | h) | h)
              · exact ⟨d, Or.inr hm, h⟩
              · exact ⟨dL0, Or.inl (Or.inl rfl), h⟩
              · exact ⟨dR0, Or.inl (Or.inr rfl), h⟩
            · rintro ⟨d, (rfl | rfl) | hm, h⟩
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl ⟨d, hm, h⟩)
        have hC1' : cRf = true → 1 ∈ outPref' := fun h => List.mem_append_right _ (hC1 h)
        have hBoth' : 1 ≤ c ∨ ((∃ d ∈ outPref' ++ (evalExpand a tl c (b2n cL1)).1, 1 ≤ d ∧ d ≤ b) ∧
            (∃ d ∈ outPref' ++ (evalExpand a tl c (b2n cL1)).1, b ≤ d)) := by
          rcases hBoth with hc1 | ⟨⟨d1, hm1, h1⟩, ⟨d2, hm2, h2⟩⟩
          · exact Or.inl hc1
          · exact Or.inr ⟨⟨d1, hpermOut.symm.subset hm1, h1⟩, ⟨d2, hpermOut.symm.subset hm2, h2⟩⟩
        have hInEq : stateOfList isA3 (inPref' ++ expand a tl c) = finalInSt :=
          stateOfList_perm hpermIn
        have hOutEq : stateOfList (!isA3) (outPref' ++ (evalExpand a tl c (b2n cL1)).1) = finalOutSt :=
          stateOfList_perm hpermOut
        have hZEq : (outPref' ++ (evalExpand a tl c (b2n cL1)).1).count 0 = finalOut.count 0 :=
          hpermOut.count_eq 0
        have hNoExc' : (isA3 && isExc3 (stateOfList isA3 (inPref' ++ expand a tl c))) = false := by
          rw [hInEq]; exact hNoExc
        have hMode' : (targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 (inPref' ++ expand a tl c)) = targetR) ∨
            (targetR = 3 ∧ isA3 = true ∧ cRf = true ∧
             (outPref' ++ (evalExpand a tl c (b2n cL1)).1).count 0 = 0 ∧ (true = false → cL1 = false ∧ cRi = true)) := by
          rw [hInEq, hZEq]
          rcases hMode with h | ⟨h1, h2, h3, h4, _⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3, h4, fun h => by cases h⟩
        have hres := ih u v cL1 cRi
          (zeros + ((if dL0 == 0 then 1 else 0) + (if dR0 == 0 then 1 else 0)) +
            (k' - 1) * ((if dL1 == 0 then 1 else 0) + (if dR1 == 0 then 1 else 0)))
          (addIn isA3 (addIn isA3 inSt u k') v k')
          (if k' > 1 then addOut isA3 (addOut isA3 (addOut isA3 (addOut isA3 outSt dL0 1) dR0 1) dL1 (k' - 1)) dR1 (k' - 1)
           else addOut isA3 (addOut isA3 outSt dL0 1) dR0 1)
          (if k' > 1 then updHasLe b (updHasLe b (updHasLe b (updHasLe b hLe dL0) dR0) dL1) dR1
           else updHasLe b (updHasLe b hLe dL0) dR0)
          (if k' > 1 then updHasGe b (updHasGe b (updHasGe b (updHasGe b hGe dL0) dR0) dL1) dR1
           else updHasGe b (updHasGe b hGe dL0) dR0)
          true inPref' outPref' tl c
          hchk_next (by omega) htl (by simp at hflen; omega) (Or.inl rfl) hcRi_eq.symm
          hIn' hOut' hZ' hhLe' hhGe' hC1' hBoth' hNoExc' hMode'
        rw [hInEq, hOutEq, hZEq] at hres
        exact hres

lemma runCheck_sound (isA3 : Bool) (targetR : ℕ) (cRf : Bool)
    (hchk : runCheck isA3 targetR cRf = true)
    (runs : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (hval : ValidRuns (if isA3 then 3 else 6) 9 0 runs)
    (hne : runs ≠ [] ∨ 1 ≤ c)
    (hcar : (evalExpand (if isA3 then 3 else 6) runs c 0).2 = b2n cRf)
    (hBoth : (∃ d ∈ (evalExpand (if isA3 then 3 else 6) runs c 0).1 ++ (if cRf then [1] else []),
                1 ≤ d ∧ d ≤ (if isA3 then 6 else 3)) ∧
             (∃ d ∈ (evalExpand (if isA3 then 3 else 6) runs c 0).1 ++ (if cRf then [1] else []),
                (if isA3 then 6 else 3) ≤ d))
    (hNoExc : (isA3 && isExc3 (stateOfList isA3 (expand (if isA3 then 3 else 6) runs c))) = false)
    (hMode : (targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 (expand (if isA3 then 3 else 6) runs c)) = targetR) ∨
             (targetR = 3 ∧ isA3 = true ∧ cRf = true ∧
              (evalExpand (if isA3 then 3 else 6) runs c 0).1.count 0 = 0)) :
    b2n cRf + potOut isA3 (stateOfList (!isA3)
        ((evalExpand (if isA3 then 3 else 6) runs c 0).1 ++ if cRf then [1] else [])) ≤
      (evalExpand (if isA3 then 3 else 6) runs c 0).1.count 0 +
      potIn isA3 (stateOfList isA3 (expand (if isA3 then 3 else 6) runs c)) := by
  set a := if isA3 then 3 else 6
  set b := if isA3 then 6 else 3
  set outInit := if cRf then [1] else []
  set raw := (evalExpand a runs c 0).1 ++ outInit
  have hperm : (outInit ++ (evalExpand a runs c 0).1).Perm raw := List.perm_append_comm
  have hOutInit : (if cRf then addOut isA3 emptyS 1 1 else emptyS) = stateOfList (!isA3) outInit := by
    cases cRf
    · simp [outInit, stateOfList_nil]
    · simp only [outInit, ↓reduceIte]
      rw [← stateOfList_nil (!isA3), addOut_stateOfList]
      rfl
  have hlen9 : runs.length ≤ 9 := validRuns_length_le a 9 0 runs hval
  have hZeq : (outInit ++ (evalExpand a runs c 0).1).count 0 = (evalExpand a runs c 0).1.count 0 := by
    cases cRf <;> simp [outInit]
  have hBoth' : 1 ≤ c ∨ ((∃ d ∈ outInit ++ (evalExpand a runs c 0).1, 1 ≤ d ∧ d ≤ b) ∧
      (∃ d ∈ outInit ++ (evalExpand a runs c 0).1, b ≤ d)) :=
    Or.inr ⟨⟨hBoth.1.choose, hperm.symm.subset hBoth.1.choose_spec.1, hBoth.1.choose_spec.2⟩,
            ⟨hBoth.2.choose, hperm.symm.subset hBoth.2.choose_spec.1, hBoth.2.choose_spec.2⟩⟩
  have hMode' : (targetR ≤ 2 ∧ potIn isA3 (stateOfList isA3 ([] ++ expand a runs c)) = targetR) ∨
      (targetR = 3 ∧ isA3 = true ∧ cRf = true ∧ (outInit ++ (evalExpand a runs c 0).1).count 0 = 0 ∧
       (false = false → false = false ∧ cRf = true)) := by
    rcases hMode with h | ⟨rfl, rfl, rfl, hz0⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨rfl, rfl, rfl, by simpa [hZeq] using hz0, fun _ => ⟨rfl, rfl⟩⟩
  have hres := checkDFS_sound isA3 targetR cRf 9 9 0 false cRf 0 emptyS
    (if cRf then addOut isA3 emptyS 1 1 else emptyS) cRf false false [] outInit runs c
    hchk le_rfl hval hlen9 (Or.inr hne) hcar (stateOfList_nil isA3).symm hOutInit
    (Nat.zero_le _)
    (by cases cRf <;> cases isA3 <;> simp [outInit])
    (by cases cRf <;> cases isA3 <;> simp [outInit])
    (by intro h; simp [outInit, h])
    hBoth' (by simpa using hNoExc) hMode'
  change b2n cRf + potOut isA3 (stateOfList (!isA3) (outInit ++ (evalExpand a runs c 0).1)) ≤
      (outInit ++ (evalExpand a runs c 0).1).count 0 + potIn isA3 (stateOfList isA3 ([] ++ expand a runs c)) at hres
  rw [List.nil_append, stateOfList_perm hperm, hZeq] at hres
  exact hres

-- ============================================================================
-- Section 8: Assembling the full theorem H2
-- ============================================================================

def P_fn (a t : ℕ) : ℕ :=
  if a = 3 then pot3 (stateOfList true (Nat.digits 10 t))
  else if a = 6 then pot6 (stateOfList false (Nat.digits 10 t))
  else 0

lemma P_fn_le_four (a t : ℕ) : P_fn a t ≤ 4 := by
  unfold P_fn
  split_ifs
  · exact pot3_le_four _
  · exact le_trans (pot6_le_three _) (by decide)
  · omega

lemma good_has_both (b u : ℕ) (hu : 0 < u) (hpos : ∀ d ∈ Nat.digits 10 u, 0 < d)
    (hmed : ∀ p ∈ (Nat.digits 10 u).zip (Nat.digits 10 u).reverse,
      (p.1 ≤ b ∨ p.2 ≤ b) ∧ (b ≤ p.1 ∨ b ≤ p.2)) :
    (∃ d ∈ Nat.digits 10 u, 1 ≤ d ∧ d ≤ b) ∧ (∃ d ∈ Nat.digits 10 u, b ≤ d) := by
  set D := Nat.digits 10 u
  have hne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hu.ne'
  have hne_z : D.zip D.reverse ≠ [] := by
    intro h
    have hl : (D.zip D.reverse).length = 0 := by rw [h]; rfl
    simp only [List.length_zip, List.length_reverse, min_self] at hl
    exact hne (List.eq_nil_of_length_eq_zero hl)
  cases hz : D.zip D.reverse with
  | nil => exact absurd hz hne_z
  | cons p ps =>
    have hp : p ∈ D.zip D.reverse := by rw [hz]; simp
    have hm := hmed p hp
    obtain ⟨hp1, hp2r⟩ := List.of_mem_zip hp
    have hp2 : p.2 ∈ D := List.mem_reverse.mp hp2r
    constructor
    · rcases hm.1 with h | h
      · exact ⟨p.1, hp1, hpos p.1 hp1, h⟩
      · exact ⟨p.2, hp2, hpos p.2 hp2, h⟩
    · rcases hm.2 with h | h
      · exact ⟨p.1, hp1, h⟩
      · exact ⟨p.2, hp2, h⟩

theorem main_H2 : OMA.R_oeis_a164338_R2_H2_R1.H2 := by
  refine ⟨P_fn, P_fn_le_four, ?_⟩
  intro a t ha Df goodf hg1 hg2
  obtain ⟨ht_pos, ht_pw, ht_dpos, ht_med⟩ := hg1
  obtain ⟨hr_pos, hr_pw, hr_dpos, hr_med⟩ := hg2
  set D := Nat.digits 10 t
  have hDb : ∀ d ∈ D, 1 ≤ d ∧ d ≤ 9 := fun d hd =>
    ⟨ht_dpos d hd, Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd)⟩
  have hDne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht_pos.ne'
  obtain ⟨hcnt_eq, hlen_eq, hmem_raw⟩ := rats_counts_and_length t ht_pos ht_dpos
  obtain ⟨hboth1, hboth2⟩ := good_has_both (9 - a) (rats t) hr_pos hr_dpos hr_med
  rcases ha with rfl | rfl
  · -- Case a = 3
    by_cases he : isExc3 (stateOfList true D) = true
    · exact Or.inr ⟨rfl, exc_of_isExc3 t ht_pw ht_dpos ht_med he⟩
    · left
      have heF : isExc3 (stateOfList true D) = false := Bool.eq_false_iff.mpr he
      obtain ⟨runs, c, hval, hne, hD_exp⟩ := decompose_good 3 (by decide) D hDne ht_pw hDb ht_med
      have hadd : addCarry D D.reverse 0 = evalExpand 3 runs c 0 := by
        rw [hD_exp]
        exact addCarry_expand_reverse 3 9 0 (by decide) (by decide) runs hval c 0 (by decide)
      set r := evalExpand 3 runs c 0
      have hc_le : r.2 ≤ 1 := evalExpand_carry_le 3 9 0 (by decide) (by decide) runs hval c 0 (by decide)
      set cRf := decide (r.2 = 1)
      have hcRf_eq : r.2 = b2n cRf := by
        cases h : r.2 with
        | zero => simp [cRf, b2n, h]
        | succ m =>
          have hm0 : m = 0 := by omega
          subst hm0
          simp [cRf, b2n, h]
      set raw := r.1 ++ if cRf then [1] else []
      have hraw_eq : (addCarry D D.reverse 0).1 ++ (if (addCarry D D.reverse 0).2 = 1 then [1] else []) = raw := by
        rw [hadd]
        simp [raw, cRf]
      have hstate_out : stateOfList false (Nat.digits 10 (rats t)) = stateOfList false raw := by
        simp only [stateOfList, Bool.false_eq_true, ↓reduceIte]
        rw [← hraw_eq]
        dsimp only [D]
        simp only [hcnt_eq 1 (by decide), hcnt_eq 2 (by decide), hcnt_eq 3 (by decide),
                   hcnt_eq 4 (by decide), hcnt_eq 5 (by decide), hcnt_eq 7 (by decide),
                   hcnt_eq 8 (by decide), hcnt_eq 9 (by decide)]
      have hraw_both : (∃ d ∈ raw, 1 ≤ d ∧ d ≤ 6) ∧ (∃ d ∈ raw, 6 ≤ d) := by
        rw [← hraw_eq]
        exact ⟨⟨hboth1.choose, hmem_raw _ hboth1.choose_spec.1, hboth1.choose_spec.2⟩,
               ⟨hboth2.choose, hmem_raw _ hboth2.choose_spec.1, hboth2.choose_spec.2⟩⟩
      have hgoal_iff : (Nat.digits 10 (rats t)).length + P_fn 6 (rats t) ≤ D.length + P_fn 3 t ↔
          b2n cRf + pot6 (stateOfList false raw) ≤ r.1.count 0 + pot3 (stateOfList true (expand 3 runs c)) := by
        simp only [P_fn, show (6 : ℕ) ≠ 3 by decide, ↓reduceIte, hstate_out]
        change (Nat.digits 10 (rats t)).length + pot6 (stateOfList false raw) ≤ D.length + pot3 (stateOfList true D) ↔ _
        have hpot_eq : pot3 (stateOfList true D) = pot3 (stateOfList true (expand 3 runs c)) := by rw [hD_exp]
        rw [hpot_eq]
        change (Nat.digits 10 (rats t)).length + (addCarry D D.reverse 0).1.count 0 =
          D.length + (addCarry D D.reverse 0).2 at hlen_eq
        rw [hadd] at hlen_eq
        change (Nat.digits 10 (rats t)).length + r.1.count 0 = D.length + r.2 at hlen_eq
        rw [hcRf_eq] at hlen_eq
        omega
      rw [hgoal_iff]
      have hnoExc : (true && isExc3 (stateOfList true (expand 3 runs c))) = false := by
        rw [← hD_exp]; simpa using heF
      have hp3_le := pot3_le_four (stateOfList true (expand 3 runs c))
      have hp6_le := pot6_le_three (stateOfList false raw)
      cases hp : pot3 (stateOfList true (expand 3 runs c)) with
      | zero =>
        cases hc : cRf
        · have h := runCheck_sound true 0 false chk_3_0_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
            (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
          simpa [r, raw, hc, hp, potIn, potOut] using h
        · have h := runCheck_sound true 0 true chk_3_0_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
            (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
          simpa [r, raw, hc, hp, potIn, potOut] using h
      | succ p1 =>
        cases p1 with
        | zero =>
          cases hc : cRf
          · have h := runCheck_sound true 1 false chk_3_1_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
              (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
            simpa [r, raw, hc, hp, potIn, potOut] using h
          · have h := runCheck_sound true 1 true chk_3_1_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
              (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
            simpa [r, raw, hc, hp, potIn, potOut] using h
        | succ p2 =>
          cases p2 with
          | zero =>
            cases hc : cRf
            · have h := runCheck_sound true 2 false chk_3_2_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
                (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
              simpa [r, raw, hc, hp, potIn, potOut] using h
            · have h := runCheck_sound true 2 true chk_3_2_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
                (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inl ⟨by decide, hp⟩)
              simpa [r, raw, hc, hp, potIn, potOut] using h
          | succ p3 =>
            cases p3 with
            | zero =>
              by_cases hstep : cRf = true ∧ r.1.count 0 = 0
              · rcases hstep with ⟨hc, hz0⟩
                have h := runCheck_sound true 3 true chk_3_3_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
                  (by simpa [r, hc, raw] using hraw_both) hnoExc (Or.inr ⟨rfl, rfl, rfl, hz0⟩)
                simpa [r, raw, hc, hp, potIn, potOut] using h
              · cases hc : cRf
                · simp [b2n]
                  omega
                · have hne0 : r.1.count 0 ≠ 0 := fun h0 => hstep ⟨hc, h0⟩
                  simp [b2n]
                  omega
            | succ p4 =>
              have : p4 = 0 := by omega
              subst this
              cases cRf <;> simp [b2n] <;> omega
  · -- Case a = 6
    left
    obtain ⟨runs, c, hval, hne, hD_exp⟩ := decompose_good 6 (by decide) D hDne ht_pw hDb ht_med
    have hadd : addCarry D D.reverse 0 = evalExpand 6 runs c 0 := by
      rw [hD_exp]
      exact addCarry_expand_reverse 6 9 0 (by decide) (by decide) runs hval c 0 (by decide)
    set r := evalExpand 6 runs c 0
    have hc_le : r.2 ≤ 1 := evalExpand_carry_le 6 9 0 (by decide) (by decide) runs hval c 0 (by decide)
    set cRf := decide (r.2 = 1)
    have hcRf_eq : r.2 = b2n cRf := by
      cases h : r.2 with
      | zero => simp [cRf, b2n, h]
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        simp [cRf, b2n, h]
    set raw := r.1 ++ if cRf then [1] else []
    have hraw_eq : (addCarry D D.reverse 0).1 ++ (if (addCarry D D.reverse 0).2 = 1 then [1] else []) = raw := by
      rw [hadd]
      simp [raw, cRf]
    have hstate_out : stateOfList true (Nat.digits 10 (rats t)) = stateOfList true raw := by
      simp only [stateOfList, ↓reduceIte]
      rw [← hraw_eq]
      dsimp only [D]
      simp only [hcnt_eq 1 (by decide), hcnt_eq 2 (by decide), hcnt_eq 4 (by decide),
                 hcnt_eq 5 (by decide), hcnt_eq 6 (by decide), hcnt_eq 7 (by decide),
                 hcnt_eq 8 (by decide), hcnt_eq 9 (by decide)]
    have hraw_both : (∃ d ∈ raw, 1 ≤ d ∧ d ≤ 3) ∧ (∃ d ∈ raw, 3 ≤ d) := by
      rw [← hraw_eq]
      exact ⟨⟨hboth1.choose, hmem_raw _ hboth1.choose_spec.1, hboth1.choose_spec.2⟩,
             ⟨hboth2.choose, hmem_raw _ hboth2.choose_spec.1, hboth2.choose_spec.2⟩⟩
    have hgoal_iff : (Nat.digits 10 (rats t)).length + P_fn 3 (rats t) ≤ D.length + P_fn 6 t ↔
        b2n cRf + pot3 (stateOfList true raw) ≤ r.1.count 0 + pot6 (stateOfList false (expand 6 runs c)) := by
      simp only [P_fn, show (6 : ℕ) ≠ 3 by decide, ↓reduceIte, hstate_out]
      change (Nat.digits 10 (rats t)).length + pot3 (stateOfList true raw) ≤ D.length + pot6 (stateOfList false D) ↔ _
      have hpot_eq : pot6 (stateOfList false D) = pot6 (stateOfList false (expand 6 runs c)) := by rw [hD_exp]
      rw [hpot_eq]
      change (Nat.digits 10 (rats t)).length + (addCarry D D.reverse 0).1.count 0 =
        D.length + (addCarry D D.reverse 0).2 at hlen_eq
      rw [hadd] at hlen_eq
      change (Nat.digits 10 (rats t)).length + r.1.count 0 = D.length + r.2 at hlen_eq
      rw [hcRf_eq] at hlen_eq
      omega
    rw [hgoal_iff]
    have hp6_le := pot6_le_three (stateOfList false (expand 6 runs c))
    have hp3_le := pot3_le_four (stateOfList true raw)
    cases hp : pot6 (stateOfList false (expand 6 runs c)) with
    | zero =>
      cases hc : cRf
      · have h := runCheck_sound false 0 false chk_6_0_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
          (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
        simpa [r, raw, hc, hp, potIn, potOut] using h
      · have h := runCheck_sound false 0 true chk_6_0_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
          (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
        simpa [r, raw, hc, hp, potIn, potOut] using h
    | succ p1 =>
      cases p1 with
      | zero =>
        cases hc : cRf
        · have h := runCheck_sound false 1 false chk_6_1_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
            (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
          simpa [r, raw, hc, hp, potIn, potOut] using h
        · have h := runCheck_sound false 1 true chk_6_1_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
            (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
          simpa [r, raw, hc, hp, potIn, potOut] using h
      | succ p2 =>
        cases p2 with
        | zero =>
          cases hc : cRf
          · have h := runCheck_sound false 2 false chk_6_2_f runs c hval hne (by simpa [r, hc] using hcRf_eq)
              (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
            simpa [r, raw, hc, hp, potIn, potOut] using h
          · have h := runCheck_sound false 2 true chk_6_2_t runs c hval hne (by simpa [r, hc] using hcRf_eq)
              (by simpa [r, hc, raw] using hraw_both) rfl (Or.inl ⟨by decide, hp⟩)
            simpa [r, raw, hc, hp, potIn, potOut] using h
        | succ p3 =>
          have : p3 = 0 := by omega
          subst this
          cases hc : cRf
          · -- cRf = false => r.2 = 0
            have hr2 : r.2 = 0 := by rw [hcRf_eq, hc]; rfl
            have hraw0 : raw = r.1 := by simp [raw, hc]
            have hne2291 : stateOfList true raw ≠ ⟨.c0, .c2, .c0, .c0, .c0, .c0, .c0, .c1⟩ := by
              rw [hraw0]
              exact a6_no_2291 runs c hval hr2
            have hp3_3 := pot3_le_three_of_ne (stateOfList true raw) hne2291
            simp only [b2n, Bool.false_eq_true, ↓reduceIte]
            omega
          · -- cRf = true => r.2 = 1
            have hr2 : r.2 = 1 := by rw [hcRf_eq, hc]; rfl
            have hraw1 : raw = r.1 ++ [1] := by simp [raw, hc]
            by_cases hz0 : r.1.count 0 = 0
            · have hcl := a6_dL1_clean runs c hval hr2 hz0
              rw [← hraw1] at hcl
              have hp3_2 := pot3_le_two_of_clean (stateOfList true raw) hcl
              simp only [b2n, ↓reduceIte]
              omega
            · have h1m : 1 ∈ raw := by simp [hraw1]
              have hc1ne : (stateOfList true raw).x0 ≠ .c0 := by
                intro h0
                have := capOf_eq_c0 h0
                have := List.count_pos_iff.mpr h1m
                omega
              have hp3_3 := pot3_le_three_of_c1 (stateOfList true raw) hc1ne
              simp only [b2n, ↓reduceIte]
              omega

end OMA_H2_Aux

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1.H2 := OMA_H2_Aux.main_H2
