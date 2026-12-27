import OMAReductions.R_oeis_a284026_R2_H2_R1

-- Credit: @damred. Two ticks behind the front, each dyadic 2 by 2 block
-- is determined by the front at its coarse position and two successors.
namespace Rule782Diagonal
open OMA.S_oeis_a284026 OMA.R_oeis_a284026_R2_H2_R1

private def F (i j : ℕ) := cell 782 (i+j) i j
private def L (i j : ℕ) := cell 782 (i+j+2) i j

private lemma swapF (i j : ℕ) : F j i = F i j := by
  unfold F
  rw [Nat.add_comm, cell_swap]

private lemma swapL (i j : ℕ) : L j i = L i j := by
  unfold L
  rw [Nat.add_comm j i, cell_swap]

private lemma axis (i : ℕ) : F i 0 = true := by
  simpa only [F, Nat.add_zero, Nat.cast_zero] using endpoint i

private lemma pascal (i j : ℕ) :
    F (i+1) (j+1) = (F i (j+1) ^^ F (i+1) j) := by
  unfold F
  rw [Nat.add_succ (i+1) j, cell]
  dsimp only
  rw [cell_outside _ (↑(i+1 : ℕ)) (↑(j+1 : ℕ)) (by omega),
    cell_outside _ (↑(i+1 : ℕ)+1) (↑(j+1 : ℕ)) (by omega),
    cell_outside _ (↑(i+1 : ℕ)) (↑(j+1 : ℕ)+1) (by omega),
    show (↑(i+1 : ℕ) : ℤ) - 1 = i by omega,
    show (↑(j+1 : ℕ) : ℤ) - 1 = j by omega,
    show i+(j+1) = i+1+j by omega]
  cases cell 782 (i+1+j) i (j+1 : ℕ) <;>
    cases cell 782 (i+1+j) (i+1 : ℕ) j <;> rfl

private lemma lagAxis (i : ℕ) : cell 782 (i+1) i 0 = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cell]
    dsimp only
    rw [endpoint, cell_outside _ (↑(i+1 : ℕ)+1) 0 (by omega),
      show (↑(i+1 : ℕ) : ℤ) - 1 = i by omega, ih,
      cell_outside _ (↑(i+1 : ℕ)) (0+1) (by omega),
      cell_outside _ (↑(i+1 : ℕ)) (0-1) (by omega)]
    rfl

private lemma lag (i j : ℕ) : cell 782 (i+j+1) i j = F i j := by
  induction i generalizing j with
  | zero => simpa [swapF j 0, axis, cell_swap _ (↑j) 0] using lagAxis j
  | succ i ih =>
    induction j with
    | zero => simpa [axis] using lagAxis (i+1)
    | succ j hj =>
      rw [cell]
      dsimp only
      rw [cell_outside _ (↑(i+1 : ℕ)+1) (↑(j+1 : ℕ)) (by omega),
        cell_outside _ (↑(i+1 : ℕ)) (↑(j+1 : ℕ)+1) (by omega),
        show (↑(i+1 : ℕ) : ℤ) - 1 = i by omega,
        show (↑(j+1 : ℕ) : ℤ) - 1 = j by omega]
      have h := ih (j+1)
      rw [show i+(j+1)+1 = i+1+(j+1) by omega] at h
      rw [show i+1+j+1 = i+1+(j+1) by omega] at hj
      rw [h, hj, show cell 782 (i+1+(j+1)) (i+1 : ℕ) (j+1 : ℕ) = F (i+1) (j+1) from rfl, pascal]
      cases F i (j+1) <;> cases F (i+1) j <;> rfl

private lemma axis' (i : ℕ) : F 0 i = true := (swapF i 0).trans (axis _)

private lemma one (i : ℕ) : F i 1 = decide (i%2 = 0) := leading_one i

private lemma dyad (i j : ℕ) :
    F (2*i) (2*j) = F i j ∧ F (2*i+1) (2*j) = F i j ∧
    F (2*i) (2*j+1) = F i j ∧ F (2*i+1) (2*j+1) = false := by
  induction i generalizing j with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, swapF (2*j) 1, swapF (2*j+1) 1, one, one]
    simp [axis', show 2*j%2=0 by omega]
  | succ i ih =>
    induction j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, one, one]
      simp [axis, show 2*(i+1)%2=0 by omega]
    | succ j hj =>
      obtain ⟨_, hw, _, hw'⟩ := ih (j+1)
      obtain ⟨_, _, hs, hs'⟩ := hj
      have u : F (2*(i+1)) (2*(j+1)) = F (i+1) (j+1) := by
        rw [show 2*(i+1) = 2*i+1+1 by omega, show 2*(j+1) = 2*j+1+1 by omega,
          pascal, pascal i j]
        rw [show 2*j+1+1=2*(j+1) by omega, show 2*i+1+1=2*(i+1) by omega, hw, hs]
      have v : F (2*(i+1)+1) (2*(j+1)) = F (i+1) (j+1) := by
        rw [show 2*(j+1)=2*j+1+1 by omega, pascal]
        rw [show 2*j+1+1=2*(j+1) by omega, u, hs', Bool.xor_false]
      have w : F (2*(i+1)) (2*(j+1)+1) = F (i+1) (j+1) := by
        rw [show 2*(i+1)=2*i+1+1 by omega, pascal, hw',
          show 2*i+1+1=2*(i+1) by omega, u, Bool.false_xor]
      exact ⟨u,v,w,by rw [pascal,v,w,Bool.xor_self]⟩

private def rule (a e w n s : Bool) :=
  (782 : ℕ).testBit (a.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private def prev : ℕ → ℕ → Bool
  | 0, j => F 1 j
  | i+1, j => L i j

private lemma west (i j : ℕ) :
    cell 782 (i+j+1) ((i:ℤ)-1) j = prev i j := by
  cases i with
  | zero =>
    rw [Nat.zero_add, Nat.cast_zero, zero_sub, cell_neg_i]
    rw [prev, F]
    rw [Nat.add_comm 1 j, Nat.cast_one]
  | succ i =>
    rw [show (↑(i+1 : ℕ) : ℤ)-1 = i by omega, show i+1+j+1 = i+j+2 by omega]
    rfl

private lemma step (i j : ℕ) :
    L i j = rule (F i j) (F (i+1) j) (prev i j) (F i (j+1)) (prev j i) := by
  unfold L
  rw [show i+j+2 = i+j+1+1 by omega, cell]
  dsimp only
  have south := west j i
  rw [Nat.add_comm j i, cell_swap _ (i:ℤ)] at south
  have east : cell 782 (i+j+1) (↑i+1) j = F (i+1) j := by
    unfold F
    rw [Nat.cast_add, Nat.cast_one, show i+1+j=i+j+1 by omega]
  have north : cell 782 (i+j+1) i (↑j+1) = F i (j+1) := by
    unfold F
    rw [Nat.cast_add, Nat.cast_one, show i+(j+1)=i+j+1 by omega]
  rw [lag, west, south, east, north]
  rfl

private def preF : ℕ → ℕ → Bool
  | 0, _ => false
  | i+1, j => F i j

private lemma splitF (i j : ℕ) (nz : i+j ≠ 0) :
    F i j = (preF i j ^^ preF j i) := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [axis, axis', preF]
  | succ i =>
    cases j with
    | zero => simp [axis, preF]
    | succ j => rw [pascal, preF, preF, swapF (i+1) j]

private lemma corner (x y : ℕ) :
    F x y = true → F (x+1) y = true → F x (y+1) = false → preF x y = true := by
  intro ha hb hc
  obtain ⟨i, rfl|rfl⟩ : ∃ i, x = 2*i ∨ x = 2*i+1 := ⟨x/2, by omega⟩ <;>
    obtain ⟨j, rfl|rfl⟩ : ∃ j, y = 2*j ∨ y = 2*j+1 := ⟨y/2, by omega⟩
  · rw [(dyad i j).1] at ha
    rw [(dyad i j).2.2.1, ha] at hc
    contradiction
  · rw [(dyad i j).2.2.2] at hb
    contradiction
  · rw [(dyad i j).2.1] at ha
    rw [preF, (dyad i j).1, ha]
  · rw [(dyad i j).2.2.2] at ha
    contradiction

private def ll (a b c : Bool) := a && b && c
private def lr (a b c : Bool) := (a || b) && !(ll a b c)
private def ur (a b c : Bool) := !a && b && c

private def Block (x y : ℕ) : Prop :=
  let a := F x y
  let b := F (x+1) y
  let c := F x (y+1)
  L (2*x) (2*y) = ll a b c ∧
  L (2*x+1) (2*y) = lr a b c ∧
  L (2*x) (2*y+1) = lr a c b ∧
  L (2*x+1) (2*y+1) = ur a b c

private lemma input (x y : ℕ) (ih : ∀ i, x = i+1 → Block i y) :
    prev (2*x) (2*y) = lr (preF x y) (F x y) (F x y ^^ F x (y+1)) ∧
    prev (2*x) (2*y+1) = ur (preF x y) (F x y) (F x y ^^ F x (y+1)) := by
  cases x with
  | zero =>
    rw [Nat.mul_zero, prev, prev, swapF (2*y) 1, swapF (2*y+1) 1, one, one, axis', axis']
    simp [preF, lr, ll, ur]
  | succ x =>
    obtain ⟨_, e, _, d⟩ := ih x rfl
    have hc : (F (x+1) y ^^ F (x+1) (y+1)) = F x (y+1) := by
      rw [pascal]
      cases F (x+1) y <;> cases F x (y+1) <;> rfl
    rw [show 2*(x+1)=2*x+1+1 by omega, prev, prev, preF, hc]
    exact ⟨e,d⟩

private lemma reflect {x y : ℕ} (h : Block x y) : Block y x := by
  obtain ⟨e, f, g, k⟩ := h
  unfold Block
  dsimp only
  rw [swapF x y, swapF x (y+1), swapF (x+1) y, swapL (2*x) (2*y),
    swapL (2*x) (2*y+1), swapL (2*x+1) (2*y), swapL (2*x+1) (2*y+1)]
  simp only [e, f, g, k, ll, ur, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm, and_self]

-- The full transition table, conditional on Pascal's rule and the two corner constraints.
private lemma update : ∀ a b c w s : Bool,
    a = (w ^^ s) →
    (a = true → b = true → c = false → w = true) →
    (a = true → c = true → b = false → s = true) →
    rule a a (lr w a (a ^^ c)) a (lr s a (a ^^ b)) = ll a b c ∧
    rule a b (ll a b c) false (ur s a (a ^^ b)) = lr a b c ∧
    rule a false (ur w a (a ^^ c)) c (ll a b c) = lr a c b ∧
    rule false b (lr a c b) c (lr a b c) = ur a b c := by decide

private lemma advance (x y : ℕ) (nz : x+y ≠ 0)
    (ihx : ∀ i, x = i+1 → Block i y) (ihy : ∀ j, y = j+1 → Block x j) :
    Block x y := by
  obtain ⟨wx, wx'⟩ := input x y ihx
  obtain ⟨sy, sy'⟩ := input y x (fun j hj => reflect (ihy j hj))
  have hs := corner y x
  rw [swapF x y, swapF x (y+1), swapF (x+1) y] at hs
  rw [swapF x y, swapF (x+1) y] at sy sy'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := update _ _ _ _ _ (splitF x y nz) (corner x y) hs
  obtain ⟨u,v,w,k⟩ := dyad x y
  have e : L (2*x) (2*y) = ll (F x y) (F (x+1) y) (F x (y+1)) := by
    rw [step,u,v,w,wx,sy]
    exact h₀
  have f : L (2*x+1) (2*y) = lr (F x y) (F (x+1) y) (F x (y+1)) := by
    rw [step,v,k,prev,e,sy',show 2*x+1+1=2*(x+1) by omega,(dyad (x+1) y).1]
    exact h₁
  have g : L (2*x) (2*y+1) = lr (F x y) (F x (y+1)) (F (x+1) y) := by
    rw [step,w,k,prev,swapL (2*x) (2*y),e,wx',show 2*y+1+1=2*(y+1) by omega,(dyad x (y+1)).1]
    exact h₂
  refine ⟨e,f,g,?_⟩
  rw [step,k,prev,prev,swapL (2*x+1) (2*y),g,f,show 2*x+1+1=2*(x+1) by omega,
    show 2*y+1+1=2*(y+1) by omega,(dyad (x+1) y).2.2.1,(dyad x (y+1)).2.1]
  exact h₃

private lemma blocks (x y : ℕ) : Block x y := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => exact ⟨rfl,rfl,rfl,rfl⟩
    | succ y ih =>
      apply advance _ _ (by omega)
      · intro i hi; omega
      · intro j hj; obtain rfl : j = y := (by omega); exact ih
  | succ x ih =>
    induction y with
    | zero =>
      apply advance _ _ (by omega)
      · intro i hi; obtain rfl : i = x := (by omega); exact ih 0
      · intro j hj; omega
    | succ y hj =>
      apply advance _ _ (by omega)
      · intro i hi; obtain rfl : i = x := (by omega); exact ih _
      · intro j h; obtain rfl : j = y := (by omega); exact hj

private lemma outer (k : ℕ) : F (2^k-1) (2^k) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 0 < 2^k := Nat.pow_pos (by decide)
    rw [pow_succ, Nat.mul_comm (2^k), show 2*2^k-1 = 2*(2^k-1)+1 by omega,
      (dyad (2^k-1) (2^k)).2.1, ih]

-- The upper right cell in this block is on: the coarse diagonal
-- front is off while its two adjacent forward sites are on.
private lemma diagonal (k : ℕ) (hk : 1 ≤ k) :
    L (2*(2^k-1)+1) (2*(2^k-1)+1) = true := by
  let z := 2^k-1
  have hp : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have hz : 0 < z := by unfold z; omega
  have u : F z z = false := by
    unfold F
    rw [← two_mul, leading_diag z hz]
  have v : F z (z+1) = true := by
    rw [show z+1=2^k by unfold z; omega]
    exact outer k
  change L (2*z+1) (2*z+1) = true
  rw [(blocks z z).2.2.2, u, v, swapF z (z+1), v]
  rfl

end Rule782Diagonal

open Rule782Diagonal OMA.S_oeis_a284026

theorem OMA.solution : OMA.R_oeis_a284026_R2_H2_R1.H2 := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  have h := diagonal k (by omega)
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  unfold L at h
  have ht : 2*(2^k-1)+1 + (2*(2^k-1)+1)+2 = 2^(k+2) := by
    rw [pow_succ, pow_succ]
    omega
  have hz : ((2*(2^k-1)+1 : ℕ) : ℤ) = 2^((k+2)-1)-1 := by
    rw [show k+2-1=k+1 by omega, pow_succ]
    push_cast
    rw [Int.natCast_sub hp]
    push_cast
    ring
  rw [ht, hz] at h
  exact h
