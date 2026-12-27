import OMAReductions.R_bb6_integer_map_96_R2

-- Credit: @damred
-- Source: https://github.com/google-deepmind/cryptids
/- The sweep patterns follow the machine specification in google-deepmind/cryptids,
   BusyBeaver/BB6/Accelerations/FixedArityReduction/
   M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD.lean.
   We track finite blank margins explicitly. A return to a pair of zeros consumes
   one alternating pair, removes a one on the right, and adds three on the left. -/
namespace BB96Sweeps

open OMA.S_bb6_integer_map_96 Symbol

private abbrev Tape := List Symbol
private def Z (i : ℕ) := List.replicate i s0
private def I (n : ℕ) (l : Tape) := List.replicate n s1 ++ l
private def P (n : ℕ) (l : Tape) := (List.replicate n [s0,s1]).flatten ++ l
private def Q (n : ℕ) (l : Tape) := (List.replicate n [s1,s0]).flatten ++ l

private def ar (l r : Tape) : Option Cfg :=
  some ⟨.A, l, r.headD s0, r.tail⟩
private def br (l r : Tape) : Option Cfg :=
  some ⟨.B, l, r.headD s0, r.tail⟩
private def dl (l r : Tape) : Option Cfg :=
  some ⟨.D, l.tail, l.headD s0, r⟩
private def turn (l : Tape) (b : ℕ) (r : Tape) :=
  ar l (s0 :: s0 :: Q b r)

private def tick (o : Option Cfg) := o.bind step
private def Walk (x y : Option Cfg) : Prop := ∃ n : ℕ, tick^[n] x = y

private theorem joinWalk {x y z : Option Cfg} (h : Walk x y) (g : Walk y z) : Walk x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  exact ⟨n+m, by rw [Function.iterate_add_apply, hm, hn]⟩

private theorem addOnes (n m : ℕ) (l : Tape) : I (n+m) l = I n (I m l) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change s1 :: I (n+m) l = s1 :: I n (I m l)
    rw [ih]

private theorem addP (n m : ℕ) (l : Tape) : P (n+m) l = P n (P m l) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change s0 :: s1 :: P (n+m) l = s0 :: s1 :: P n (P m l)
    rw [ih]

private theorem addQ (n m : ℕ) (l : Tape) : Q (n+m) l = Q n (Q m l) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change s1 :: s0 :: Q (n+m) l = s1 :: s0 :: Q n (Q m l)
    rw [ih]

private theorem cross0 (b : ℕ) (l : Tape) : s0 :: Q b l = P b (s0 :: l) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change s0 :: s1 :: (s0 :: Q b l) = s0 :: s1 :: P b (s0 :: l)
    rw [ih]

private theorem cross1 (b : ℕ) (l : Tape) : s1 :: P b l = Q b (s1 :: l) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change s1 :: s0 :: (s1 :: P b l) = s1 :: s0 :: Q b (s1 :: l)
    rw [ih]

private theorem rightA (b : ℕ) (l r : Tape) : Walk (ar l (P b r)) (ar (P b l) r) := by
  induction b generalizing l with
  | zero => exact ⟨0,rfl⟩
  | succ b ih =>
    have h := ih (s0 :: s1 :: l)
    rw [addP b 1 l]
    exact joinWalk (y := ar (s0 :: s1 :: l) (P b r)) ⟨2,rfl⟩ h

private theorem rightB (b : ℕ) (l r : Tape) : Walk (br l (Q b r)) (br (Q b l) r) := by
  induction b generalizing l with
  | zero => exact ⟨0,rfl⟩
  | succ b ih =>
    have h := ih (s1 :: s0 :: l)
    rw [addQ b 1 l]
    exact joinWalk (y := br (s1 :: s0 :: l) (Q b r)) ⟨2,rfl⟩ h

private theorem leftD (b : ℕ) (l r : Tape) : Walk (dl (P b l) r) (dl l (Q b r)) := by
  induction b generalizing r with
  | zero => exact ⟨0,rfl⟩
  | succ b ih =>
    have h := ih (s1 :: s0 :: r)
    rw [addQ b 1 r]
    exact joinWalk (y := dl (P b l) (s1 :: s0 :: r)) ⟨2,rfl⟩ h

private theorem leftA (b : ℕ) (l r : Tape) :
    Walk (ar (Q b l) (s1 :: r)) (ar l (I (2*b+1) r)) := by
  induction b generalizing r with
  | zero => exact ⟨0,rfl⟩
  | succ b ih =>
    rw [show 2*(b+1)+1 = 2*b+1+2 by omega, addOnes (2*b+1) 2]
    exact joinWalk (y := ar (Q b l) (I 3 r)) ⟨4,rfl⟩ (ih (s1 :: s1 :: r))

private theorem blank (l : Tape) (j : ℕ) :
    Walk (tick (ar l (Z j))) (ar (s1 :: l) (I 2 (Z (j-3)))) := by
  match j with
  | 0 | 1 | 2 | _+3 => exact ⟨2,rfl⟩

private theorem pull (b : ℕ) (l : Tape) (j : ℕ) :
    Walk (tick (ar (P b l) (Z j))) (ar (s1 :: l) (I (2*b+2) (Z (j-3)))) := by
  have h := blank (P b l) j
  rw [cross1] at h
  rw [show 2*b+2 = (2*b+1)+1 by omega, addOnes (2*b+1) 1]
  exact joinWalk h (leftA b (s1 :: l) (s1 :: Z (j-3)))

private theorem cross01 (b : ℕ) (r : Tape) : s0 :: Q b (s1 :: r) = P (b+1) r := by
  rw [cross0, addP]
  rfl

private theorem pairExit (b : ℕ) (l r : Tape) :
    Walk (dl (s1 :: s1 :: l) (Q b (s1 :: r))) (ar (P (b+1) (s0 :: l)) r) := by
  refine joinWalk (y := ar (s0 :: l) (s0 :: Q b (s1 :: r))) ⟨2,rfl⟩ ?_
  rw [cross01]
  exact rightA _ _ _

private theorem singleExit (i : ℕ) (r : Tape) :
    Walk (dl (s1 :: Z i) (s1 :: r)) (ar (Z (i-1)) (I 3 r)) := by
  cases i <;> exact ⟨3,rfl⟩

private theorem edgeD (i : ℕ) (r : Tape) :
    Walk (dl (Z i) r) (ar (Z (i-2)) (s0 :: s0 :: r)) := by
  match i with
  | 0 | 1 | _+2 => exact ⟨1,rfl⟩

private theorem origin (b i : ℕ) (r : Tape) :
    Walk (tick (ar (P b (Z i)) (s1 :: r))) (turn (Z (i-2)) b (s1 :: r)) :=
  joinWalk (leftD b (Z i) (s1 :: r)) (edgeD i _)

private theorem singlePair (b i : ℕ) (r : Tape) :
    Walk (dl (s1 :: Z i) (Q (b+1) (s1 :: r)))
      (ar (P (b+3) (s1 :: Z (i-1-2))) r) := by
  let l := Z (i-1-2)
  let t := Q b (s1 :: r)
  refine joinWalk (singleExit i (s0 :: t)) ?_
  refine joinWalk (y := dl (Z (i-1)) (I 3 (s0 :: t))) ⟨1,rfl⟩ ?_
  refine joinWalk (edgeD (i-1) _) ?_
  refine joinWalk (y := ar (s0 :: s1 :: s1 :: l) (s0 :: s1 :: s0 :: t)) ⟨9,rfl⟩ ?_
  have h := rightA (b+2) (s0 :: s1 :: s1 :: l) r
  rw [addP (b+2) 1]
  change Walk (ar (s0 :: s1 :: s1 :: l) (s0 :: s1 :: s0 :: Q b (s1 :: r))) _
  rw [cross01]
  exact h

private theorem turnStep (b : ℕ) (l r : Tape) :
    Walk (turn l (b+1) (s1 :: s1 :: r)) (turn (I 3 l) b (s1 :: r)) := by
  refine joinWalk (y := br (s0 :: I 3 l) (Q b (s1 :: s1 :: r))) ⟨4,rfl⟩ ?_
  refine joinWalk (rightB b _ _) ?_
  refine joinWalk (y := dl (s0 :: Q b (s0 :: I 3 l)) (s1 :: r)) ⟨2,rfl⟩ ?_
  rw [cross0]
  exact joinWalk (leftD b _ _) ⟨1,rfl⟩

private theorem turnLoop (n b : ℕ) (l r : Tape) :
    Walk (turn l (b+n) (I (n+1) r)) (turn (I (3*n) l) b (s1 :: r)) := by
  induction n generalizing l with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+3 by omega, addOnes (3*n) 3]
    exact joinWalk (turnStep (b+n) l (I n r)) (ih (I 3 l))

private theorem turnEnd (b : ℕ) (l : Tape) (j : ℕ) :
    Walk (turn l b (s1 :: Z j)) (ar (P 2 (s0 :: l)) (I (2*b+1) (Z (j-3)))) := by
  cases b with
  | zero =>
    match j with
    | 0 | 1 | 2 | _+3 => exact ⟨15,rfl⟩
  | succ b =>
    refine joinWalk (y := br (s0 :: I 3 l) (Q b (s1 :: Z j))) ⟨4,rfl⟩ ?_
    refine joinWalk (rightB b _ _) ?_
    refine joinWalk (y := tick (ar (s0 :: Q b (s0 :: I 3 l)) (Z j))) ⟨2,rfl⟩ ?_
    rw [cross0]
    refine joinWalk (pull b _ j) ?_
    rw [show 2*(b+1)+1 = (2*b+2)+1 by omega]
    exact ⟨13,rfl⟩

private theorem exitThree (l : Tape) (j : ℕ) :
    Walk (turn l 0 (I 3 (Z j))) (ar (I 2 l) (I 6 (Z (j-3)))) := by
  match j with
  | 0 | 1 | 2 | _+3 => exact ⟨22,rfl⟩

private theorem exitFour (l : Tape) (j : ℕ) :
    Walk (turn l 0 (I 4 (Z j))) (ar (I 4 l) (I 4 (Z (j-2)))) := by
  match j with
  | 0 | 1 | _+2 => exact ⟨14,rfl⟩

private theorem exitMore (l r : Tape) :
    Walk (turn l 0 (I 5 r)) (ar (P 2 (I 3 l)) r) := ⟨9,rfl⟩

private def start (a b d i j : ℕ) := ar (P b (I a (Z i))) (I d (Z j))

private def Rel (a b d x y z : ℕ) : Prop :=
  ∀ i j, ∃ m i' j' : ℕ, 0 < m ∧ tick^[m] (start a b d i j) = start x y z i' j'

private theorem liftWalk {a b d x y z : ℕ}
    (h : ∀ i j, ∃ i' j', Walk (tick (start a b d i j)) (start x y z i' j')) :
    Rel a b d x y z := by
  intro i j
  obtain ⟨p,q,n,hn⟩ := h i j
  exact ⟨n+1,p,q,by omega,by rw [Function.iterate_succ_apply]; exact hn⟩

private theorem noRight (a b : ℕ) : Rel a b 0 (a+1) 0 (2*b+2) := by
  apply liftWalk
  intro i j
  exact ⟨i,j-3,pull b (I a (Z i)) j⟩

private theorem threeLeft (a b d : ℕ) : Rel (a+3) b (d+1) a (b+2) d := by
  apply liftWalk
  intro i j
  refine ⟨i,j,?_⟩
  have h := pairExit b (I (a+1) (Z i)) (I d (Z j))
  unfold start
  rw [addP (b+1) 1]
  exact joinWalk (leftD b (I (a+3) (Z i)) (I (d+1) (Z j))) h

private theorem twoLeft (b d : ℕ) : Rel 2 b (d+1) 0 (b+1) d := by
  apply liftWalk
  intro i j
  exact ⟨i+1,j,joinWalk (leftD b (I 2 (Z i)) (I (d+1) (Z j)))
    (pairExit b (Z i) (I d (Z j)))⟩

private theorem oneLeft (b d : ℕ) : Rel 1 (b+1) (d+1) 1 (b+3) d := by
  apply liftWalk
  intro i j
  exact ⟨i-1-2,j,joinWalk (leftD (b+1) (I 1 (Z i)) (I (d+1) (Z j)))
    (singlePair b i (I d (Z j)))⟩

private theorem oneAlone (d : ℕ) : Rel 1 0 (d+1) 0 0 (d+3) := by
  apply liftWalk
  intro i j
  exact ⟨i-1,j,singleExit i (I d (Z j))⟩

private theorem shortRight (b : ℕ) (i j : ℕ) :
    Walk (tick (start 0 b 1 i j)) (start 0 2 (2*b+1) (i-2+1) (j-3)) :=
  joinWalk (origin b i (Z j)) (turnEnd b (Z (i-2)) j)

private theorem alone : Rel 0 0 1 0 2 5 := by
  apply liftWalk
  intro i j
  refine ⟨i-2+1-2+1,j-3-3,joinWalk (shortRight 0 i j) ?_⟩
  exact joinWalk (y := tick (start 0 2 1 (i-2+1) (j-3))) ⟨1,rfl⟩
    (shortRight 2 (i-2+1) (j-3))

private theorem shortPairs (b : ℕ) : Rel 0 (b+1) 1 0 2 (2*b+3) := by
  rw [show 2*b+3 = 2*(b+1)+1 by omega]
  apply liftWalk
  intro i j
  exact ⟨i-2+1,j-3,shortRight (b+1) i j⟩

private theorem manyPairs (r s : ℕ) : Rel 0 (r+s+1) (s+2) (3*s+2) 3 (2*r+1) := by
  apply liftWalk
  intro i j
  refine ⟨i-2,j-3,joinWalk (origin (r+s+1) i (I (s+1) (Z j))) ?_⟩
  refine joinWalk (turnLoop (s+1) r (Z (i-2)) (Z j)) ?_
  rw [show 3*(s+1) = 3*s+2+1 by omega]
  exact turnEnd r (I (3*s+2+1) (Z (i-2))) j

private theorem drain (b i : ℕ) (r : Tape) :
    Walk (tick (ar (P b (Z i)) (I (b+1) r))) (turn (I (3*b) (Z (i-2))) 0 (s1 :: r)) := by
  have h := turnLoop b 0 (Z (i-2)) r
  rw [Nat.zero_add] at h
  exact joinWalk (origin b i (I b r)) h

private theorem extraThree (b : ℕ) : Rel 0 b (b+3) (3*b+2) 0 6 := by
  apply liftWalk
  intro i j
  refine ⟨i-2,j-3,?_⟩
  unfold start
  rw [addOnes (b+1) 2]
  exact joinWalk (drain b i (I 2 (Z j))) (exitThree (I (3*b) (Z (i-2))) j)

private theorem extraFour (b : ℕ) : Rel 0 b (b+4) (3*b+4) 0 4 := by
  apply liftWalk
  intro i j
  refine ⟨i-2,j-2,?_⟩
  unfold start
  rw [addOnes (b+1) 3]
  exact joinWalk (drain b i (I 3 (Z j))) (exitFour (I (3*b) (Z (i-2))) j)

private theorem extraMore (b k : ℕ) : Rel 0 b (b+5+k) (3*b+3) 2 k := by
  apply liftWalk
  intro i j
  refine ⟨i-2,j,?_⟩
  unfold start
  rw [addOnes (b+5) k, addOnes (b+1) 4]
  exact joinWalk (drain b i (I 4 (I k (Z j)))) (exitMore (I (3*b) (Z (i-2))) (I k (Z j)))

end BB96Sweeps

open BB96Sweeps

theorem OMA.solution : OMA.R_bb6_integer_map_96_R2.H1 := by
  unfold OMA.R_bb6_integer_map_96_R2.H1
  simp only [List.append_assoc]
  exact ⟨noRight, threeLeft, twoLeft, oneLeft, oneAlone, alone, shortPairs, manyPairs,
    extraThree, extraFour, extraMore⟩
