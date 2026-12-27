import OMAReductions.R_oeis_a284026_R2

-- Reduction oeis-a284026.R2.H2.R1 of step oeis-a284026.R2.H2
-- Credit: @flash631
/-!
# A284026. A parity test for a missed pulse in Rule 782

Chai Wah Wu conjectured a formula for the axis read as binary digits.
See https://oeis.org/A284026 and the formal statement by @clementtrecourt.
The partial sum in @ipt01titus's R2 counts missed pulses with a delay.

H1 locates a miss at a single off-axis cell. H2 concerns the diagonal two
ticks behind the first arrival. I have separate Lean proofs of these two
facts. The remaining question is H3. Count only sites where at least three
neighbours are lit or where a lit cell has no lit neighbours. In each bit
position choose a time shift or one of four spatial shifts. Omit the paths
with no time shift. For every odd T from 21 on, is this count even?

The local rule differs from the linear sum of its neighbours over the
two-element field precisely at those sites. The power-of-two shifts turn
their sum into a final value plus a rotated square on the earlier slice.
Reflection reduces that square to six entries. H2 handles the only entry
strictly inside the front apart from the origin. Thus even parity keeps
the signal at (2,1) lit, making every summand of R2.H2 vanish.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b868a922d68b0e49ce32f71814f8a70b84dcece/proofs/oeis-a284026.R2.H1.lean (via LTS Wiki)
-- Credit: @mmokshadevi, @NOELOO6, @qu1r0ra, @thehalvo

namespace OMA.R_oeis_a284026_R2_H2_R1
open Finset OMA.S_oeis_a284026

/-- Paired row residual in terms of the odd-time signal. -/
def H1 : Prop :=
  let miss (k : ℕ) : ℤ := if cell 782 (2 * ((k+1)/2) + 21) 2 1 then 0 else 1
  ∀ k : ℕ, a (k+32) + a (k+30) - 256 * (a (k+24) + a (k+22)) + 1020 =
    512 * miss k - 2 * miss (k+8)

/-- Two ticks behind the diagonal front at a power of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let z : ℤ := 2^(m-1) - 1
    cell 782 (2^m) z z = true

/-- The parity of exceptional sites, counted with the indicated shifts. -/
def H3 : Prop :=
  let event (s : ℕ) (i j : ℤ) : ZMod 2 :=
    let c := cell 782 s
    let u := (c (i+1) j).toNat + (c (i-1) j).toNat +
      (c i (j+1)).toNat + (c i (j-1)).toNat
    if 3 ≤ u ∨ (u = 0 ∧ c i j = true) then 1 else 0
  ∀ m T : ℕ, 4 ≤ m → 21 ≤ T → T % 2 = 1 → 2^m ≤ T → T < 2^(m+1) →
    let r := T - 2^m
    let count : ℕ → ℕ → ℤ → ℤ → ZMod 2 :=
      Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → ZMod 2)
        (fun s i j => if s = r then 0 else event s i j)
        (fun d v s i j => v (s+2^d) i j +
          (v s (i+2^d) j + v s (i-2^d) j + v s i (j+2^d) + v s i (j-2^d)))
    count m r 2 1 = 0

theorem nil2 (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem doubling (f : ℤ → ℤ → ZMod 2) (p i j : ℤ) :
    let g := fun (x y : ℤ) => f (x+p) y + f (x-p) y + f x (y+p) + f x (y-p)
    g (i+p) j + g (i-p) j + g i (j+p) + g i (j-p) =
      f (i+p*2) j + f (i-p*2) j + f i (j+p*2) + f i (j-p*2) := by
  dsimp
  simp only [add_sub_cancel_right, sub_add_cancel,
    show i+p+p = i+p*2 by omega, show i-p-p = i-p*2 by omega,
    show j+p+p = j+p*2 by omega, show j-p-p = j-p*2 by omega]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]

theorem square_double (f : ℤ → ℤ → ZMod 2) (p : ℕ) (i j : ℤ) :
    let g := fun (x y : ℤ) => ∑ a ∈ range p, ∑ b ∈ range p,
      f (x + (a:ℤ) + (b:ℤ) - ((p:ℤ) - 1)) (y + (a:ℤ) - (b:ℤ))
    g (i+p) j + g (i-p) j + g i (j+p) + g i (j-p) =
      ∑ a ∈ range (p*2), ∑ b ∈ range (p*2),
        f (i + (a:ℤ) + (b:ℤ) - ((↑(p*2 : ℕ):ℤ) - 1)) (j + (a:ℤ) - (b:ℤ)) := by
  dsimp only
  rw [show p * 2 = p + p by omega]
  simp only [sum_range_add, Nat.cast_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring_nf

theorem cancel_block (t a b c d A B C D : ZMod 2) :
    t + (a + b + c + d) + ((a + A) + (b + B) + (c + C) + (d + D)) =
      t + (A + B + C + D) := by
  calc
    _ = t + ((a + b + c + d) + (a + b + c + d)) + (A + B + C + D) := by ac_rfl
    _ = _ := by rw [nil2, add_zero]

-- The unrestricted recurrence telescopes to a difference of two slices.
-- Zeroing one time in the initial data gives the rotated square instead.
theorem transport (F : ℕ → ℤ → ℤ → ZMod 2) (r : ℕ)
    (V : ℕ → ℕ → ℤ → ℤ → ZMod 2)
    (zero : ∀ x y, V 0 r x y = 0)
    (init : ∀ s, r < s → ∀ x y, V 0 s x y =
      F (s+1) x y + (F s (x+1) y + F s (x-1) y + F s x (y+1) + F s x (y-1)))
    (step : ∀ d s i j, V (d+1) s i j = V d (s+2^d) i j +
      (V d s (i+2^d) j + V d s (i-2^d) j + V d s i (j+2^d) + V d s i (j-2^d))) :
    ∀ n x y, V n r x y = F (r+2^n) x y +
      ∑ a ∈ range (2^n), ∑ b ∈ range (2^n),
        F (r+1) (x + (a:ℤ) + (b:ℤ) - ((↑(2^n : ℕ):ℤ) - 1)) (y + (a:ℤ) - (b:ℤ)) := by
  have shift : ∀ (n s : ℕ), r < s → ∀ x y, V n s x y =
      F (s+2^n) x y + (F s (x+2^n) y + F s (x-2^n) y + F s x (y+2^n) + F s x (y-2^n)) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using init
    | succ d ih =>
      intro s hs x y
      have hs' : r < s + 2^d := hs.trans_le (Nat.le_add_right s _)
      rw [step, ih _ hs', ih _ hs, ih _ hs, ih _ hs, ih _ hs, cancel_block]
      rw [show s + 2^d + 2^d = s + 2^(d+1) by rw [pow_succ]; omega]
      congr 1
      simpa only [pow_succ] using doubling (F s) (2^d) x y
  intro n
  induction n with
  | zero =>
    intro x y
    simp [zero, nil2]
  | succ d ih =>
    intro x y
    have hp : 0 < (2:ℕ)^d := by positivity
    rw [step, shift d _ (by omega), ih, ih, ih, ih, cancel_block]
    rw [show r + 2^d + 2^d = r + 2^(d+1) by rw [pow_succ]; omega]
    congr 1
    simpa only [pow_succ, Nat.cast_pow, Nat.cast_ofNat] using
      square_double (F (r+1)) (2^d) x y

-- Reflection and support lemmas adapted from @NOELOO6, @qu1r0ra and @thehalvo,
-- also used in @mmokshadevi's proof of R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16ef417d1f6c429783680070616cdb5485f894a5/reductions/oeis-a284026.R1.lean (via LTS Wiki)
lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    simp only [cell]
    rw [ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

theorem origin_on (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cell, ih]
    simp only [zero_add, zero_sub]
    rw [cell_neg_i, cell_neg_j, cell_swap t 1 0]
    cases cell 782 t 1 0 <;> rfl

theorem endpoint (t : ℕ) : cell 782 t t 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cell]
    rw [cell_outside t (↑(t+1 : ℕ)) 0 (by omega), cell_outside t (↑(t+1 : ℕ)+1) 0 (by omega),
      show (↑(t+1 : ℕ) : ℤ) - 1 = t by omega, ih,
      cell_outside t (↑(t+1 : ℕ)) (0+1) (by omega), cell_outside t (↑(t+1 : ℕ)) (0-1) (by omega)]
    rfl

theorem leading_one (t : ℕ) : cell 782 (t+1) t 1 = decide (t % 2 = 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cell]
    dsimp only
    rw [cell_outside (t+1) (↑(t+1 : ℕ)) 1 (by omega), cell_outside (t+1) (↑(t+1 : ℕ)+1) 1 (by omega),
      show (↑(t+1 : ℕ) : ℤ) - 1 = t by omega, ih, cell_outside (t+1) (↑(t+1 : ℕ)) (1+1) (by omega),
      show (1 : ℤ) - 1 = 0 by rfl, endpoint]
    by_cases ht : t % 2 = 0
    · rw [decide_eq_true ht, decide_eq_false (show (t+1)%2 ≠ 0 by omega)]
      rfl
    · rw [decide_eq_false ht, decide_eq_true (show (t+1)%2 = 0 by omega)]
      rfl

theorem leading_diag (z : ℕ) (hz : 0 < z) : cell 782 (2*z) z z = false := by
  obtain ⟨t, ht⟩ : ∃ t, 2*z = t+1 := ⟨2*z-1, by omega⟩
  rw [ht]
  simp only [cell]
  rw [cell_outside t z z (by omega), cell_outside t (z+1) z (by omega),
     cell_outside t ((z:ℤ)) (z+1) (by omega), cell_swap t z (z-1)]
  cases cell 782 t z (z-1) <;> rfl

private theorem centered (g : ℤ → ZMod 2) (even : ∀ i, g (-i) = g i) (n : ℕ) :
    (∑ a ∈ range (2*n+1), g ((a:ℤ) - (n:ℤ))) = g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n+1) + 1 = ((2*n+1)+1)+1 by omega,
        sum_range_succ, sum_range_succ']
      have hmiddle :
          (∑ a ∈ range (2*n+1), g (↑(a+1) - (↑(n+1):ℤ))) = g 0 := by
        rw [← ih]
        apply sum_congr rfl
        intro a ha
        congr 1
        omega
      rw [hmiddle]
      have hleft : ((0:ℕ):ℤ) - ↑(n+1) = -((n:ℤ)+1) := by omega
      have hright : (↑((2*n+1)+1):ℤ) - ↑(n+1) = (n:ℤ)+1 := by omega
      rw [hleft, hright, even, add_assoc, nil2, add_zero]

private theorem centered_one (g : ℤ → ZMod 2) (even : ∀ i, g (-i) = g i)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ a ∈ range (2*k), g ((a:ℤ) + 1 - (k:ℤ))) = g 0 + g (k:ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n+1 := ⟨k-1, by omega⟩
  rw [show 2*(n+1) = (2*n+1)+1 by omega, sum_range_succ]
  congr 1
  · rw [← centered g even n]
    apply sum_congr rfl
    intro a ha
    congr 1
    omega
  · congr 1
    omega

private theorem centered_two (g : ℤ → ZMod 2) (even : ∀ i, g (-i) = g i)
    (k : ℕ) (hk : 2 ≤ k) :
    (∑ a ∈ range (2*k), g ((a:ℤ) + 2 - (k:ℤ))) =
      g 0 + g ((k:ℤ)-1) + g (k:ℤ) + g ((k:ℤ)+1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n+2 := ⟨k-2, by omega⟩
  rw [show 2*(n+2) = (((2*n+1)+1)+1)+1 by omega,
    sum_range_succ, sum_range_succ, sum_range_succ]
  have hmiddle :
      (∑ a ∈ range (2*n+1), g ((a:ℤ) + 2 - (↑(n+2):ℤ))) = g 0 := by
    rw [← centered g even n]
    apply sum_congr rfl
    intro a ha
    congr 1
    omega
  have hfirst : (↑(2*n+1):ℤ) + 2 - ↑(n+2) = (↑(n+2):ℤ)-1 := by omega
  have hsecond : (↑((2*n+1)+1):ℤ) + 2 - ↑(n+2) = (↑(n+2):ℤ) := by omega
  have hthird : (↑(((2*n+1)+1)+1):ℤ) + 2 - ↑(n+2) = (↑(n+2):ℤ)+1 := by omega
  rw [hmiddle, hfirst, hsecond, hthird]

theorem six (f : ℤ → ℤ → ZMod 2)
    (swap : ∀ i j, f i j = f j i) (neg : ∀ i j, f i (-j) = f i j)
    (k : ℕ) (hk : 2 ≤ k) :
    (∑ a ∈ range (2*k), ∑ b ∈ range (2*k),
      f (2 + (a:ℤ) + (b:ℤ) - ((↑(2*k : ℕ) : ℤ) - 1)) (1 + (a:ℤ) - (b:ℤ))) =
      f 0 0 + f (2*(k:ℤ)) 0 + f (2*(k:ℤ)-1) 1 + f (2*(k:ℤ)+1) 1 +
      f ((k:ℤ)-1) ((k:ℤ)-1) + f ((k:ℤ)+1) ((k:ℤ)+1) := by
  let F := fun i j : ℤ => f (i+j) (i-j)
  have hswap (i j : ℤ) : F i j = F j i := by
    dsimp [F]
    rw [show j+i = i+j by omega, show j-i = -(i-j) by omega, neg]
  have hright (i j : ℤ) : F i (-j) = F i j := by
    dsimp [F]
    rw [show i + -j = i-j by omega, show i - -j = i+j by omega, swap (i-j) (i+j)]
  have hleft (i j : ℤ) : F (-i) j = F i j := by
    rw [hswap (-i) j, hright, hswap j i]
  have hrotation :
      (∑ a ∈ range (2*k), ∑ b ∈ range (2*k),
        f (2 + (a:ℤ) + (b:ℤ) - ((↑(2*k : ℕ) : ℤ) - 1)) (1 + (a:ℤ) - (b:ℤ))) =
      ∑ a ∈ range (2*k), ∑ b ∈ range (2*k),
        F ((a:ℤ)+2-(k:ℤ)) ((b:ℤ)+1-(k:ℤ)) := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    dsimp [F]
    apply congrArg₂ f <;> omega
  have hcolumns :
      (∑ a ∈ range (2*k), ∑ b ∈ range (2*k),
        F ((a:ℤ)+2-(k:ℤ)) ((b:ℤ)+1-(k:ℤ))) =
      ∑ a ∈ range (2*k), (F ((a:ℤ)+2-(k:ℤ)) 0 + F ((a:ℤ)+2-(k:ℤ)) (k:ℤ)) := by
    apply sum_congr rfl
    intro a ha
    exact centered_one (F ((a:ℤ)+2-(k:ℤ))) (hright _) k (by omega)
  rw [hrotation, hcolumns, sum_add_distrib]
  rw [centered_two (fun i => F i 0) (fun i => hleft i 0) k hk,
    centered_two (fun i => F i (k:ℤ)) (fun i => hleft i (k:ℤ)) k hk]
  change _ + _ + F (k:ℤ) 0 + _ + (_ + _ + _ + _) = _
  rw [hswap (k:ℤ) 0]
  calc
    _ = F 0 0 + F (k:ℤ) (k:ℤ) + F ((k:ℤ)-1) (k:ℤ) + F ((k:ℤ)+1) (k:ℤ) +
        F ((k:ℤ)-1) 0 + F ((k:ℤ)+1) 0 + (F 0 (k:ℤ) + F 0 (k:ℤ)) := by ac_rfl
    _ = _ := by
      rw [nil2, add_zero, hswap ((k:ℤ)-1) (k:ℤ)]
      dsimp [F]
      simp only [add_zero, sub_zero, sub_self]
      rw [show (k:ℤ)+(k:ℤ) = 2*(k:ℤ) by omega,
        show (k:ℤ)+((k:ℤ)-1) = 2*(k:ℤ)-1 by omega,
        show (k:ℤ)-((k:ℤ)-1) = 1 by omega,
        show (k:ℤ)+1+(k:ℤ) = 2*(k:ℤ)+1 by omega,
        show (k:ℤ)+1-(k:ℤ) = 1 by omega]
theorem correction (c e w n s : Bool) :
    let u := e.toNat + w.toNat + n.toNat + s.toNat
    (if 3 ≤ u ∨ (u = 0 ∧ c = true) then (1 : ZMod 2) else 0) =
      (if (782 : ℕ).testBit (c.toNat + 2*u) then (1 : ZMod 2) else 0) +
        ((if e then 1 else 0) + (if w then 1 else 0) +
          (if n then 1 else 0) + (if s then 1 else 0)) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

-- For even t ≤ 2^m the skew square has odd population. Only at
-- t = 2^m do the axis endpoint and the inner diagonal both contribute.
theorem oldterm (h2 : H2) (m t : ℕ) (hm : 4 ≤ m) (ht : t ≤ 2^m) (he : t%2 = 0) :
    (∑ a ∈ range (2^m), ∑ b ∈ range (2^m),
      if cell 782 t (2 + (a:ℤ) + (b:ℤ) - ((↑(2^m : ℕ) : ℤ) - 1)) (1 + (a:ℤ) - (b:ℤ))
      then (1 : ZMod 2) else 0) = 1 := by
  let k : ℕ := 2^(m-1)
  have hk : 2 ≤ k := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m-1 by omega)
  have hp : 2^m = 2*k := by
    calc
      _ = 2^((m-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ = 2*k := by rw [pow_succ, Nat.mul_comm]
  have ht' : t ≤ 2*k := by omega
  let f := fun i j => if cell 782 t i j then (1 : ZMod 2) else 0
  have hf := six f (by intro i j; dsimp only [f]; rw [cell_swap t j i])
    (by intro i j; dsimp only [f]; rw [cell_neg_j]) k hk
  have hnear : cell 782 t (2*(k:ℤ)-1) 1 = false := by
    by_cases hb : t = 2*k
    · have hz := leading_one (2*k-1)
      rw [show 2*k-1+1 = t by omega,
        show (↑(2*k-1 : ℕ) : ℤ) = 2*(k:ℤ)-1 by omega,
        decide_eq_false (show (2*k-1)%2 ≠ 0 by omega)] at hz
      exact hz
    · exact cell_outside _ _ _ (by omega)
  have hpair : cell 782 t ((k:ℤ)-1) ((k:ℤ)-1) = cell 782 t (2*(k:ℤ)) 0 := by
    by_cases hb : t = 2*k
    · have ha := h2 m hm
      have hz : (k:ℤ) = 2^(m-1) := by simp [k]
      rw [show 2*(k:ℤ) = (t:ℤ) by omega, endpoint, show t = 2^m by omega, hz]
      exact ha
    · rw [cell_outside t (2*(k:ℤ)) 0 (by omega)]
      by_cases hc : t = 2*(k-1)
      · rw [hc, show (k:ℤ)-1 = ↑(k-1 : ℕ) by omega]
        exact leading_diag (k-1) (by omega)
      · exact cell_outside _ _ _ (by omega)
  rw [hp, hf]
  dsimp only [f]
  rw [origin_on, hnear, cell_outside t (2*(k:ℤ)+1) 1 (by omega), hpair,
    cell_outside t ((k:ℤ)+1) ((k:ℤ)+1) (by omega)]
  simp only [if_true, Bool.false_eq_true, if_false, add_zero, add_assoc, nil2]

theorem live (h2 : H2) (h3 : H3) (T : ℕ) (ht : 21 ≤ T) (ho : T%2 = 1) :
    cell 782 T 2 1 = true := by
  obtain ⟨m, hm, hlo, hhi⟩ : ∃ m : ℕ, 4 ≤ m ∧ 2^m ≤ T ∧ T < 2^(m+1) := by
    have hex : ∃ n : ℕ, T < 2^(n+1) := ⟨T, (Nat.lt_two_pow_self : T < 2^T).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ T))⟩
    let m := Nat.find hex
    have hhi : T < 2^(m+1) := Nat.find_spec hex
    have hm : 4 ≤ m := by
      by_contra h
      have h' : 2^(m+1) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlo : ¬ T < 2^(m-1+1) := Nat.find_min hex (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hlo
    exact ⟨m, hm, by omega, hhi⟩
  unfold H3 at h3
  extract_lets event at h3
  specialize h3 m T hm ht ho hlo hhi
  extract_lets r count at h3
  let F := fun (s : ℕ) (i j : ℤ) => if cell 782 s i j then (1 : ZMod 2) else 0
  have jump := transport F r count
    (by intro x y; simp [count])
    (by
      intro s hs x y
      change (if s = r then 0 else event s x y) = _
      rw [if_neg (by omega : s ≠ r)]
      exact correction (cell 782 s x y) (cell 782 s (x+1) y) (cell 782 s (x-1) y)
        (cell 782 s x (y+1)) (cell 782 s x (y-1)))
    (by intros; rfl) m 2 1
  have hr : r + 2^m = T := Nat.sub_add_cancel hlo
  have hs : r+1 ≤ 2^m := by rw [pow_succ] at hhi; omega
  have he : (r+1)%2 = 0 := by
    have hp : 2^m = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    omega
  rw [h3, hr] at jump
  dsimp only [F] at jump
  rw [oldterm h2 m (r+1) hm hs he] at jump
  by_contra hf
  rw [if_neg hf, zero_add] at jump
  exact zero_ne_one jump

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284026_R2.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  extract_lets miss at h1
  have hz (k : ℕ) : miss k = 0 := by
    dsimp only [miss]
    rw [if_pos (live h2 h3 _ (by omega) (by omega))]
  intro K
  refine ⟨K, le_rfl, ?_⟩
  rw [sum_eq_zero (fun k _ => by rw [h1, hz, hz]; norm_num)]
  norm_num

end OMA.R_oeis_a284026_R2_H2_R1
