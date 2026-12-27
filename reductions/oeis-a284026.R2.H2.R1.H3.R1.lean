import OMAReductions.R_oeis_a284026_R2_H2_R1

-- Reduction oeis-a284026.R2.H2.R1.H3.R1 of step oeis-a284026.R2.H2.R1.H3
-- Credit: @flash631

/-!
# Four readings on the sixth diagonal of Rule 782

For each even u = 30 + 4k ask two questions.
At time u+2 does (4,2) equal the disjunction of (4,2) and (3,3) at u?
At time u+2 can we exclude simultaneous black cells at (5,1) and (4,2)?

Their conjunction for all k is equivalent to the even path counts in the parent.
First calculate the diagonal at powers of two by a triangular array with a free
outer edge. The parent transport identity now works in both directions.

The local direction uses a finite invariant starting at time 29. Letters a to e
denote the five snapshots from t = u-1 to t+4. The digits are grid coordinates.
P is the set of 726 permitted inner states. The middle check Q has 229 states.
L admits 554 transitions of the exterior, allowing arbitrary data at distance
eleven. In particular the tables make no prediction about the actual exterior.
All three tables are supplied as bit sets and checked by kernel reduction.

At a first violation, the pulse at (2,1) survives through t+4 but fails at
t+6. Determining whether either violation ever occurs remains open.
-/

namespace OMA.R_oeis_a284026_R2_H2_R1_H3_R1
open OMA.S_oeis_a284026 (cell)

namespace FourSamples
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d54e66b22cf353fd6f41dc3d993384a855f458bd/reductions/oeis-a284026.R3.lean (via LTS Wiki)
-- Credit: @V16-git, @qu1r0ra, @thehalvo
-- Adapted checkerboard pairing, finite grid and moving gap on the axis.
lemma evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
        (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  let F (c e w n s : Bool) := (782 : ℕ).testBit (c.toNat +
    2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have st (u : ℕ) (a b : ℤ) : cell 782 (u+1) a b = F (cell 782 u a b)
      (cell 782 u (a+1) b) (cell 782 u (a-1) b)
      (cell 782 u a (b+1)) (cell 782 u a (b-1)) := rfl
  have idem (c e w n s) : F (F c e w n s) e w n s = F c e w n s := by
    unfold F
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have iso (c) : F c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [st, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), iso]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [st (t + 1), he, hw, hn, hs, st t i j, idem]

private lemma updateResult (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat+w.toNat+n.toNat+s.toNat)) =
      ((c ^^ (c && (e || w || (n || s)))) ||
       ((e ^^ w) ^^ ((e ^^ w) && (n || s))) ||
       ((n ^^ s) ^^ ((n ^^ s) && (e || w))) ||
       (e && w && n && s)) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
lemma initial :
    (∀ x y : ℕ, 22+y ≤ x+15 → x+y ≤ 22 →
      cell 782 30 (x+8) y = cell 782 22 x y) ∧
    (∀ t : ℕ, 22 ≤ t → t < 30 →
      cell 782 t ((t : ℤ)-14) 0 = false ∧ cell 782 t ((t : ℤ)-15) 0 = false) ∧
    (∀ x : ℤ, 2 ≤ x → x+14 ≤ 29 → cell 782 29 x 0 = false) ∧
    (∀ t : ℕ, 21 ≤ t → t < 29 → t % 2 = 1 → cell 782 t 2 1 = true) ∧
    (cell 782 29 1 0 = true ∧
     cell 782 29 2 1 = true ∧
     cell 782 29 3 2 = false ∧
     cell 782 29 4 1 = true ∧
     cell 782 29 3 3 = false ∧
     cell 782 29 6 1 = true ∧
     cell 782 29 5 2 = true ∧
     cell 782 29 4 3 = true ∧
     cell 782 29 7 1 = false ∧
     cell 782 29 6 2 = false ∧
     cell 782 29 5 3 = false ∧
     cell 782 29 4 4 = false ∧
     cell 782 29 8 1 = true ∧
     cell 782 29 7 2 = true ∧
     cell 782 29 6 3 = false ∧
     cell 782 29 5 4 = true ∧
     cell 782 29 5 5 = false) := by
  let addrGrid (i j : ℤ) := (9600+i+96*j).toNat
  let nextGrid (c : ℕ) : ℕ :=
    let e := c >>> 1
    let w := c <<< 1
    let n := c >>> 96
    let s := c <<< 96
    let h := e ||| w
    let v := n ||| s
    (c ^^^ (c &&& (h ||| v))) |||
    ((e ^^^ w) ^^^ ((e ^^^ w) &&& v)) |||
    ((n ^^^ s) ^^^ ((n ^^^ s) &&& h)) |||
    (e &&& w &&& n &&& s)
  let grid (u : ℕ) := Nat.rec (motive := fun _ => ℕ) (2^9600) (fun _ b => nextGrid b) u
  have grid_zero : grid 0 = 2^9600 := rfl
  have grid_step (u : ℕ) : grid (u+1) = nextGrid (grid u) := rfl
  have grid_proof (t : ℕ) (i j : ℤ)
      (h : t + i.natAbs + j.natAbs ≤ 96) :
      cell 782 t i j = (grid t).testBit (addrGrid i j) := by
    induction t generalizing i j with
    | zero =>
      rw [grid_zero]
      simp only [cell, Nat.testBit_two_pow, addrGrid]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      omega
    | succ t ih =>
      rw [evolve, updateResult, ih i j (by omega), ih (i+1) j (by omega),
        ih (i-1) j (by omega), ih i (j+1) (by omega), ih i (j-1) (by omega)]
      have dir : 96 ≤ addrGrid i j := by unfold addrGrid; omega
      have a : 1 + addrGrid i j = addrGrid (i+1) j := by unfold addrGrid; omega
      have b : addrGrid i j - 1 = addrGrid (i-1) j := by unfold addrGrid; omega
      have c : 96 + addrGrid i j = addrGrid i (j+1) := by unfold addrGrid; omega
      have d : addrGrid i j - 96 = addrGrid i (j-1) := by unfold addrGrid; omega
      rw [grid_step]
      simp only [nextGrid, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, a, b, c, d,
          decide_eq_true dir, decide_eq_true (show 1 ≤ addrGrid i j by omega), Bool.true_and]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ht : ∀ x : Fin 23, ∀ y : Fin 8, 22+y.val ≤ x.val+15 → x.val+y.val ≤ 22 →
        (grid 30).testBit (addrGrid (x.val+8) y.val) =
        (grid 22).testBit (addrGrid x.val y.val) := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro x y h1 h2
    rw [grid_proof 30 _ _ (by omega), grid_proof 22 _ _ (by omega)]
    exact ht ⟨x,by omega⟩ ⟨y,by omega⟩ h1 h2
  · have ht : ∀ t : Fin 30, 22 ≤ t.val →
        (grid t.val).testBit (addrGrid ((t.val : ℤ)-14) 0) = false ∧
        (grid t.val).testBit (addrGrid ((t.val : ℤ)-15) 0) = false := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro t lo hi
    rw [grid_proof t _ _ (by omega), grid_proof t _ _ (by omega)]
    exact ht ⟨t,hi⟩ lo
  · have ht : ∀ x : Fin 16, 2 ≤ x.val →
        (grid 29).testBit (addrGrid x.val 0) = false := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro x lo hi
    rw [grid_proof 29 _ _ (by omega)]
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x)] using
      ht ⟨x.toNat, by omega⟩ (show 2 ≤ x.toNat by omega)
  · have ht : ∀ t : Fin 29, 21 ≤ t.val → t.val % 2 = 1 →
        (grid t.val).testBit (addrGrid 2 1) = true := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro t lo hi odd
    rw [grid_proof t _ _ (by omega)]
    exact ht ⟨t,hi⟩ lo odd
  · simp only [grid_proof 29 1 0 (by decide),
      grid_proof 29 2 1 (by decide),
      grid_proof 29 3 2 (by decide),
      grid_proof 29 4 1 (by decide),
      grid_proof 29 3 3 (by decide),
      grid_proof 29 6 1 (by decide),
      grid_proof 29 5 2 (by decide),
      grid_proof 29 4 3 (by decide),
      grid_proof 29 7 1 (by decide),
      grid_proof 29 6 2 (by decide),
      grid_proof 29 5 3 (by decide),
      grid_proof 29 4 4 (by decide),
      grid_proof 29 8 1 (by decide),
      grid_proof 29 7 2 (by decide),
      grid_proof 29 6 3 (by decide),
      grid_proof 29 5 4 (by decide),
      grid_proof 29 5 5 (by decide)]
    unfold addrGrid grid nextGrid
    decide +kernel

private lemma travel (t : ℕ) (ht : 22 ≤ t) (x y : ℤ)
    (h : (t : ℤ) + y.natAbs ≤ x+15) :
    cell 782 (t+8) (x+8) y = cell 782 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases ho : 22 < x.natAbs + y.natAbs
    · rw [cell_outside _ _ _ (by omega), cell_outside _ _ _ (by omega)]
    have h0 := initial.1 x.natAbs y.natAbs (by omega) (by omega)
    rw [cell_natAbs (22+8) (x+8) y, cell_natAbs 22 x y,
      show ((x+8).natAbs : ℤ) = (x.natAbs : ℤ)+8 by omega]
    exact h0
  | succ t ht ih =>
    rw [show t+1+8 = (t+8)+1 by omega, evolve (t+8), evolve t x y,
      show x+8+1=(x+1)+8 by omega, show x+8-1=(x-1)+8 by omega,
      ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega)]

lemma rim (t : ℕ) (ht : 22 ≤ t) : cell 782 t ((t : ℤ)-14) 0 = false ∧
    cell 782 t ((t : ℤ)-15) 0 = false := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hb : t < 30
    · exact initial.2.1 t ht hb
    let u := t-8
    have hu : 22 ≤ u := by unfold u; omega
    obtain ⟨a,b⟩ := ih u (by unfold u; omega) hu
    have hu' : t = u+8 := by unfold u; omega
    rw [show (t : ℤ)-14 = ((u : ℤ)-14)+8 by omega,
      show (t : ℤ)-15 = ((u : ℤ)-15)+8 by omega, hu',
      travel u hu _ _ (by omega), travel u hu _ _ (by omega)]
    exact ⟨a,b⟩

end FourSamples

namespace PulseTriangle

-- In a triangular array, a zero immediately above two entries forces equality.
-- No condition on the first row is needed.
theorem rim_zero (n : ℕ) (f : ℕ → ℕ → Bool) (hn : n % 2 = 0)
    (diag : ∀ x, x ≤ n → n+2 ≤ x+x → f x x = false)
    (copy : ∀ x y, x ≤ n → y ≤ n → n+2 ≤ x+y → f x y = false →
      f (x-1) y = f x (y-1))
    (r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) (he : r % 2 = 0)
    (tail : ∀ z, r < z → z ≤ n → f n z = false) :
    f n r = false := by
  have move (a z : ℕ) (hz : r ≤ z) (ha : z+a ≤ n) :
      f (n-a) (z+a) = f n z := by
    induction a generalizing z with
    | zero => simp
    | succ a ih =>
      have h := ih (z+1) (by omega) (by omega)
      rw [tail (z+1) (by omega) (by omega), show z+1+a = z+(a+1) by omega] at h
      have e := copy (n-a) (z+(a+1)) (by omega) (by omega) (by omega) h
      rw [show n-a-1 = n-(a+1) by omega, show z+(a+1)-1 = z+a by omega] at e
      exact e.trans (ih z hz (by omega))
  let a := (n-r)/2
  rw [← move a r le_rfl (by dsimp [a]; omega),
    show n-a = r+a by dsimp [a]; omega]
  exact diag (r+a) (by dsimp [a]; omega) (by dsimp [a]; omega)

theorem far_corner (n : ℕ) (f : ℕ → ℕ → Bool) (g : ℕ → Bool) (hn : n % 2 = 0)
    (diag : ∀ x, x ≤ n → n+2 ≤ x+x → f x x = false)
    (copy : ∀ x y, x ≤ n → y ≤ n → n+2 ≤ x+y → f x y = false →
      f (x-1) y = f x (y-1))
    (first : g 0 = true)
    (edge : ∀ y, 1 ≤ y → y ≤ n → g y = (!f n y && !g (y-1))) :
    g n = true := by
  have claim (r : ℕ) (hrn : r ≤ n) (he : r % 2 = 0)
      (tail : ∀ z, r < z → z ≤ n → f n z = false) :
      g r = true := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases hr : r = 0
      · exact hr ▸ first
      have hz := rim_zero n f hn diag copy r (by omega) hrn he tail
      rw [edge r (by omega) hrn, hz, edge (r-1) (by omega) (by omega)]
      cases hc : f n (r-1)
      · have hprev := ih (r-1-1) (by omega) (by omega) (by omega) (by
          intro z h1 h2
          rcases (show z = r - 1 ∨ z = r ∨ r < z by omega) with h | h | h
          · rw [h, hc]
          · rw [h, hz]
          · exact tail z h h2)
        rw [hprev]
        rfl
      · rfl
  exact claim n le_rfl hn (by intros; omega)

end PulseTriangle

namespace BoundaryPulse
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R2_H2_R1

open FourSamples (evolve paired)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b868a922d68b0e49ce32f71814f8a70b84dcece/proofs/oeis-a284026.R2.H1.lean (via LTS Wiki)
-- Credit: @mmokshadevi, @NOELOO6, @qu1r0ra, @thehalvo
-- Adapted front and axis calculations.
private lemma front_split (k x y : ℕ) :
    (decide (x &&& y = 0)) = ((decide ((x / 2^k) &&& (y / 2^k) = 0)) && (decide ((x % 2^k) &&& (y % 2^k) = 0))) := by
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow, ← Bool.decide_and]
  have hz (v : ℕ) : v = 0 ↔ v / 2^k = 0 ∧ v % 2^k = 0 := by
    constructor
    · intro hv
      simp [hv]
    · rintro ⟨hd, hm⟩
      simpa [hd, hm] using (Nat.div_add_mod v (2^k)).symm
  exact decide_eq_decide.mpr (hz _)

private lemma split2 (x y : ℕ) :
    (decide (x &&& y = 0)) = ((decide ((x / 2) &&& (y / 2) = 0)) && (decide ((x % 2) &&& (y % 2) = 0))) := by
  exact front_split 1 x y

private lemma front_axis (y : ℕ) : (decide ((0 : ℕ) &&& y = 0)) = true := by simp
private lemma front_swap (x y : ℕ) : (decide (y &&& x = 0)) = (decide (x &&& y = 0)) := by simp [Nat.and_comm]

private lemma front_pascal (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (decide (x &&& y = 0)) = xor ((decide ((x - 1) &&& y = 0))) ((decide (x &&& (y - 1) = 0))) := by
  generalize hn : x + y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have split := split2 x y
    have west := split2 (x - 1) y
    have south := split2 x (y - 1)
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with ex | ex <;>
      rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with ey | ey <;>
      rw [split, west, south] <;>
      simp only [ex, ey,
        show (x - 1) % 2 = 1 - x % 2 by omega,
        show (y - 1) % 2 = 1 - y % 2 by omega] <;>
      simp only [show (decide ((0 : ℕ) &&& 0 = 0)) = true by decide,
        show (decide ((0 : ℕ) &&& 1 = 0)) = true by decide,
        show (decide ((1 : ℕ) &&& 0 = 0)) = true by decide, show (decide ((1 : ℕ) &&& 1 = 0)) = false by decide,
        Nat.sub_zero, Nat.sub_self, Bool.and_true, Bool.and_false]
    · rw [show (x - 1) / 2 = x / 2 - 1 by omega, show (y - 1) / 2 = y / 2 - 1 by omega]
      exact ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) (by omega) (by omega) rfl
    · rw [show (y - 1) / 2 = y / 2 by omega]
      cases (decide ((x / 2) &&& (y / 2) = 0)) <;> rfl
    · rw [show (x - 1) / 2 = x / 2 by omega]
      cases (decide ((x / 2) &&& (y / 2) = 0)) <;> rfl
    · rw [show (x - 1) / 2 = x / 2 by omega, show (y - 1) / 2 = y / 2 by omega]
      cases (decide ((x / 2) &&& (y / 2) = 0)) <;> rfl

private lemma leading (x y : ℕ) : cell 782 (x + y) x y = (decide (x &&& y = 0)) := by
  generalize hn : x + y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    by_cases hz : n = 0
    · have : x = 0 ∧ y = 0 := by omega
      obtain ⟨rfl, rfl⟩ := this
      subst n
      rfl
    rw [show n = (n - 1) + 1 by omega, evolve]
    rw [cell_outside (n - 1) (x : ℤ) (y : ℤ) (by omega),
      cell_outside (n - 1) ((x : ℤ) + 1) (y : ℤ) (by omega),
      cell_outside (n - 1) (x : ℤ) ((y : ℤ) + 1) (by omega)]
    have west (hx : 0 < x) :
        cell 782 (n - 1) ((x : ℤ) - 1) y = (decide ((x - 1) &&& y = 0)) := by
      rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]
      exact ih (n - 1) (by omega) (x - 1) y (by omega)
    have south (hy : 0 < y) :
        cell 782 (n - 1) x ((y : ℤ) - 1) = (decide (x &&& (y - 1) = 0)) := by
      rw [show (y : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) by omega]
      exact ih (n - 1) (by omega) x (y - 1) (by omega)
    by_cases hx : x = 0
    · subst x
      rw [south (by omega), front_axis, front_axis, cell_outside (n - 1) (((0 : ℕ) : ℤ) - 1) (y : ℤ) (by omega)]
      rfl
    by_cases hy : y = 0
    · subst y
      rw [west (by omega), ← front_swap, front_axis, ← front_swap, front_axis,
        cell_outside (n - 1) (x : ℤ) (((0 : ℕ) : ℤ) - 1) (by omega)]
      rfl
    rw [west (by omega), south (by omega), front_pascal x y (by omega) (by omega)]
    cases (decide ((x - 1) &&& y = 0)) <;> cases (decide (x &&& (y - 1) = 0)) <;> rfl

private lemma axis_certificate :
    ∀ r : Fin 4,
      (782 : ℕ).testBit
          (true.toNat + 2 * ((decide ((r.val + 1) % 2 = 0)).toNat +
            (decide ((r.val + 1) % 2 = 0)).toNat + true.toNat +
            (decide ((0 + r.val) % 4 = 0 ∨ (0 + r.val) % 4 = 3)).toNat)) =
        decide ((0 + ((r.val + 1) % 4)) % 4 = 0 ∨ (0 + ((r.val + 1) % 4)) % 4 = 3) := by
  decide

private lemma axis_step (y : ℕ) :
    (782 : ℕ).testBit
        (true.toNat + 2 * ((decide ((1 : ℕ) &&& (y + 1) = 0)).toNat +
          (decide ((1 : ℕ) &&& (y + 1) = 0)).toNat + true.toNat +
          (decide ((0 + (y % 4)) % 4 = 0 ∨ (0 + (y % 4)) % 4 = 3)).toNat)) =
      (decide ((0 + ((y + 1) % 4)) % 4 = 0 ∨ (0 + ((y + 1) % 4)) % 4 = 3)) := by
  simpa only [Nat.one_and_eq_mod_two,
    show (y % 4 + 1) % 2 = (y + 1) % 2 by omega,
    show (y % 4 + 1) % 4 = (y + 1) % 4 by omega]
    using axis_certificate ⟨y % 4, by omega⟩

private lemma lag_axis (y : ℕ) : cell 782 (y + 2) 0 y = (decide ((0 + (y % 4)) % 4 = 0 ∨ (0 + (y % 4)) % 4 = 3)) := by
  induction y with
  | zero => decide
  | succ y ih =>
    change cell 782 ((y + 2) + 1) 0 ((y + 1 : ℕ) : ℤ) = _
    have hc : cell 782 (y + 2) 0 ((y + 1 : ℕ) : ℤ) = true := by
      rw [paired (y + 1) 0 ((y + 1 : ℕ) : ℤ) (by omega)]
      simpa only [front_axis, Nat.zero_add, Nat.cast_zero] using leading 0 (y + 1)
    have he : cell 782 (y + 2) 1 ((y + 1 : ℕ) : ℤ) = (decide ((1 : ℕ) &&& (y + 1) = 0)) := by
      simpa only [show 1 + (y + 1) = y + 2 by omega, Nat.cast_one] using leading 1 (y + 1)
    have hn : cell 782 (y + 2) 0 ((y + 2 : ℕ) : ℤ) = true := by
      simpa only [front_axis, Nat.zero_add, Nat.cast_zero] using leading 0 (y + 2)
    rw [evolve, show (0 : ℤ) + 1 = 1 by decide, show (0 : ℤ) - 1 = -1 by decide, cell_neg_i,
      show ((y + 1 : ℕ) : ℤ) + 1 = ((y + 2 : ℕ) : ℤ) by omega,
      show ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) by omega, hc, he, hn, ih]
    exact axis_step y

private lemma dark (m x y : ℕ) (hx : x < 2^m) (hy : y < 2^m)
    (hs : 2^m ≤ x+y) : (decide (x &&& y = 0)) = false := by
  induction m generalizing x y with
  | zero => norm_num at hx hy hs; omega
  | succ m ih =>
    rw [pow_succ] at hx hy hs
    rw [split2]
    by_cases h : x%2 = 1 ∧ y%2 = 1
    · rw [h.1, h.2, show (decide ((1 : ℕ) &&& 1 = 0)) = false by decide, Bool.and_false]
    · rw [ih (x/2) (y/2) (by omega) (by omega) (by omega), Bool.false_and]

private lemma stripe (m y : ℕ) (hy : y < 2^m) : (decide ((2^m) &&& y = 0)) = true := by
  rw [Nat.two_pow_and]
  simp [Nat.testBit_lt_two_pow hy]

private lemma at_lag (v : ℕ → ℕ → Bool)
    (read : ∀ x y : ℕ, v x y = cell 782 (x+y+2) x y)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    v x y =
      (782 : ℕ).testBit
        ((decide (x &&& y = 0)).toNat + 2 * ((decide ((x + 1) &&& y = 0)).toNat +
          (v (x - 1) y).toNat + (decide (x &&& (y + 1) = 0)).toNat +
          (v x (y - 1)).toNat)) := by
  rw [read, evolve, paired (x+y) x y (by omega), leading]
  have a : cell 782 (x+y+1) ((x : ℤ)+1) y = (decide ((x+1) &&& y = 0)) := by
    simpa only [Nat.cast_add, Nat.cast_one, show x+1+y = x+y+1 by omega] using leading (x+1) y
  have b : cell 782 (x+y+1) x ((y : ℤ)+1) = (decide (x &&& (y+1) = 0)) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using leading x (y+1)
  rw [a, b, read (x-1) y, read x (y-1),
    show x-1+y+2 = x+y+1 by omega, show x+(y-1)+2 = x+y+1 by omega,
    show ((x-1 : ℕ) : ℤ) = (x:ℤ)-1 by omega, show ((y-1 : ℕ) : ℤ) = (y:ℤ)-1 by omega]

-- The corner conclusion uses no values of v on x+y = 2^m-1.
theorem free_edge (m n : ℕ) (hn : n+2 = 2^m) (he : n%2 = 0)
    (v : ℕ → ℕ → Bool) (first : v (n+1) 0 = true)
    (symm : ∀ x y, v x y = v y x)
    (step : ∀ x y, 0 < x → 0 < y → n+2 ≤ x+y →
      v x y =
        (782 : ℕ).testBit
          ((decide (x &&& y = 0)).toNat + 2 * ((decide ((x + 1) &&& y = 0)).toNat +
            (v (x - 1) y).toNat + (decide (x &&& (y + 1) = 0)).toNat +
            (v x (y - 1)).toNat))) :
    v (n+1) (n+1) = true := by
  have interior (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) (hs : n+2 ≤ x+y) :
      v x y = xor (v (x-1) y) (v x (y-1)) := by
    rw [step x y (by omega) (by omega) hs, dark m x y (by omega) (by omega) (by omega),
      dark m (x+1) y (by omega) (by omega) (by omega),
      dark m x (y+1) (by omega) (by omega) (by omega)]
    cases v (x-1) y <;> cases v x (y-1) <;> rfl
  have diag (x : ℕ) (hx : x ≤ n) (hs : n+2 ≤ x+x) : v x x = false := by
    rw [interior x x hx hx hs, symm (x-1) x]
    cases v x (x-1) <;> rfl
  have copy (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) (hs : n+2 ≤ x+y)
      (h : v x y = false) : v (x-1) y = v x (y-1) := by
    rw [interior x y hx hy hs] at h
    have aux (a b : Bool) (e : xor a b = false) : a = b := by
      cases a <;> cases b <;> first | rfl | contradiction
    exact aux _ _ h
  have edge (y : ℕ) (hy : 1 ≤ y) (hyn : y ≤ n) :
      v (n+1) y = (!v n y && !v (n+1) (y-1)) := by
    rw [step (n+1) y (by omega) hy (by omega), dark m (n+1) y (by omega) (by omega) (by omega),
      dark m (n+1) (y+1) (by omega) (by omega) (by omega),
      show n+1+1 = 2^m from hn, stripe m y (by omega), Nat.add_sub_cancel]
    cases v n y <;> cases v (n+1) (y-1) <;> rfl
  have h := PulseTriangle.far_corner n v (v (n+1)) he diag copy first edge
  rw [step (n+1) (n+1) (by omega) (by omega) (by omega), show n+1+1 = 2^m from hn,
    front_swap (2^m) (n+1), stripe m (n+1) (by omega),
    Nat.add_sub_cancel, h, symm n (n+1), h]
  cases (decide ((n+1) &&& (n+1) = 0)) <;> rfl

theorem anchor : H2 := by
  intro m hm
  dsimp only
  let q : ℕ := 2^(m-1)
  let z : ℕ := q - 1
  have hqpos : 0 < q := Nat.two_pow_pos _
  have hq4 : q = 4 * 2^(m-3) := by
    unfold q
    rw [show m - 1 = 2 + (m - 3) by omega, pow_add]
    rfl
  have hzpos : 0 < z := by
    have := Nat.two_pow_pos (m - 3)
    omega
  have hzmod : z % 4 = 3 := by omega
  have hs : z + 1 = q := by omega
  have hzcast : (z : ℤ) = 2^(m-1) - 1 := by
    simp [z, q, Nat.cast_sub (by omega : 1 ≤ q)]
  have htime : z + z + 2 = (2 : ℕ)^m := calc
    _ = q * 2 := by omega
    _ = _ := by
      unfold q
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  let v := fun x y : ℕ => cell 782 (x+y+2) x y
  have h0 : v z 0 = true := by
    dsimp [v]
    rw [cell_swap (z+2) 0 (z : ℤ), lag_axis, hzmod]
    rfl
  have vs (x y : ℕ) : v x y = v y x := by
    dsimp only [v]
    rw [Nat.add_comm x y, cell_swap]
  let n := z - 1
  have ez : n+1 = z := by dsimp [n]; omega
  have ev := free_edge (m-1) n (by change n+2 = q; omega) (by omega)
    v (by rw [ez]; exact h0) vs (fun x y hx hy _ => at_lag v (by intros; rfl) x y hx hy)
  rw [ez] at ev
  rw [← hzcast, ← htime]
  exact ev

theorem iff_signal : H3 ↔ ∀ T : ℕ, 21 ≤ T → T % 2 = 1 → cell 782 T 2 1 = true := by
  refine ⟨fun h => live anchor h, ?_⟩
  intro signal
  unfold H3
  extract_lets event
  intro m T hm ht ho hlo hhi
  extract_lets r count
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
  rw [hr] at jump
  dsimp only [F] at jump
  rw [oldterm anchor m (r+1) hm hs he, if_pos (signal T ht ho), nil2] at jump
  exact jump

end BoundaryPulse

namespace FourSamples
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R2_H2_R1

lemma gap_step (t : ℕ) (ht : 29 ≤ t) (h21 : cell 782 t 2 1 = true)
    (ih : ∀ x : ℤ, 2 ≤ x → x+14 ≤ t → cell 782 t x 0 = false) :
    ∀ x : ℤ, 2 ≤ x → x+14 ≤ (↑(t+1 : ℕ) : ℤ) → cell 782 (t+1) x 0 = false := by
  intro x lo hi
  by_cases a : x = 2
  · subst x
    rw [evolve]
    norm_num only
    rw [ih 2 (by decide) (by omega), ih 3 (by decide) (by omega), cell_neg_j t 2 1, h21]
    cases cell 782 t 1 0 <;> rfl
  have b := rim (t+1) (by omega)
  by_cases j : x+14 = (t : ℤ)+1
  · rw [show x = (↑(t+1 : ℕ) : ℤ)-14 by omega]
    exact b.1
  by_cases k : x+14 = (t : ℤ)
  · rw [show x = (↑(t+1 : ℕ) : ℤ)-15 by omega]
    exact b.2
  rw [evolve, ih x lo (by omega), ih (x+1) (by omega) (by omega),
      ih (x-1) (by omega) (by omega), show (0:ℤ)-1 = -1 by omega,
      show (0:ℤ)+1 = 1 by omega, cell_neg_j t x 1]
  cases cell 782 t x 1 <;> decide +kernel

-- At odd times a pulse at (2,1) determines the two inner diagonal readings.
lemma advance (t : ℕ) (ht : 29 ≤ t) (ho : t%2 = 1)
    (gap : ∀ x : ℤ, 2 ≤ x → x+14 ≤ t → cell 782 t x 0 = false)
    (h21 : cell 782 t 2 1 = true) :
    (∀ x : ℤ, 2 ≤ x → x+14 ≤ (↑(t+1 : ℕ) : ℤ) → cell 782 (t+1) x 0 = false) ∧
    (∀ x : ℤ, 2 ≤ x → x+14 ≤ (↑(t+2 : ℕ) : ℤ) → cell 782 (t+2) x 0 = false) ∧
    cell 782 (t+1) 2 2 = cell 782 t 3 2 ∧
    cell 782 (t+1) 3 1 = (!(cell 782 t 4 1 || cell 782 t 3 2)) ∧
    cell 782 (t+2) 1 0 = (!cell 782 t 1 0) ∧
    (cell 782 (t+2) 2 1 = true ↔ cell 782 t 1 0 = false ∨
      (cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true)) := by
  have gap' := gap_step t ht h21 gap
  have kept := (paired t 2 1 (by omega)).trans h21
  have h22 : cell 782 (t+1) 2 2 = cell 782 t 3 2 := by
    rw [evolve]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 2 1, h21]
    cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
  have h31 : cell 782 (t+1) 3 1 = (!(cell 782 t 4 1 || cell 782 t 3 2)) := by
    rw [evolve]
    norm_num only
    rw [gap 3 (by decide) (by omega), h21]
    cases cell 782 t 3 1 <;> cases cell 782 t 4 1 <;> cases cell 782 t 3 2 <;> rfl
  have h11 : cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
    rw [evolve]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 1 0, h21]
    cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl
  refine ⟨gap', gap_step (t+1) (by omega) kept gap', h22, h31, ?_, ?_⟩
  · rw [evolve (t+1)]
    norm_num only
    rw [gap' 2 (by decide) (by omega), origin_on, cell_neg_j (t+1) 1 1, h11,
        paired t 1 0 (by omega)]
    cases cell 782 t 1 0 <;> rfl
  · rw [evolve (t+1)]
    norm_num only
    rw [kept, h31, h11, h22, gap' 2 (by decide) (by omega)]
    cases cell 782 t 1 0 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> decide +kernel

end FourSamples

namespace FourSamples

-- P reads the first snapshot. Q checks the intermediate state.
-- L allows all possible outer updates used by the two checks.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate :
  let U := fun (o e w n s : Bool) =>
    (782 : ℕ).testBit (o.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  ∃ (P Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (L : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool),
    P false true true true false false false false true true false true false = true ∧
    (∀ (a81 a72 a63 a54 a91 a82 a73 a64 a55 a101 a92 a83 a74 a65 : Bool),
      let b91 := U a91 a101 a81 a92 false
      let b82 := U a82 a92 a72 a83 a81
      let b73 := U a73 a83 a63 a74 a72
      let b64 := U a64 a74 a54 a65 a63
      let b55 := U a55 a65 a54 a65 a54
      L a81 a72 a63 a54 a55 b91 b82 b73 b64 b55 = true) ∧
    (∀ (a33 a61 a52 a43 a71 a62 a53 a44 a81 a72 a63 a54 a55 : Bool),
      P a33 a61 a52 a43 a71 a62 a53 a44 a81 a72 a63 a54 a55 = true →
      let b33 := U a33 a43 false a43 false
      let b42 := U false a52 false a43 true
      let b51 := U false a61 true a52 false
      let c32 := U false b42 false b33 false
      let c41 := U true b51 false b42 false
      let b71 := U a71 a81 a61 a72 false
      let b62 := U a62 a72 a52 a63 a61
      let b53 := U a53 a63 a43 a54 a52
      let b44 := U a44 a54 a43 a54 a43
      let c61 := U a61 b71 b51 b62 false
      let c52 := U a52 b62 b42 b53 b51
      let c43 := U a43 b53 b33 b44 b42
      let d22 := c32
      let d31 := !(c41 || c32)
      let d33 := U b33 c43 c32 c43 c32
      let d42 := U b42 c52 c32 c43 c41
      let d51 := U b51 c61 c41 c52 false
      let e32 := U c32 d42 d22 d33 d31
      let e41 := U c41 d51 d31 d42 false
      ((e32 = false ∧ e41 = true) ↔
        (d42 = (b42 || b33)) ∧ (d51 = true → d42 = false)) ∧
      (e32 = false → e41 = true → ∀ (b91 b82 b73 b64 b55 : Bool),
        L a81 a72 a63 a54 a55 b91 b82 b73 b64 b55 = true →
        let c81 := U a81 b91 b71 b82 false
        let c72 := U a72 b82 b62 b73 b71
        let c63 := U a63 b73 b53 b64 b62
        let c54 := U a54 b64 b44 b55 b53
        let d71 := U b71 c81 c61 c72 false
        let d62 := U b62 c72 c52 c63 c61
        let d53 := U b53 c63 c43 c54 c52
        let d44 := U b44 c54 c43 c54 c43
        let e61 := U c61 d71 d51 d62 false
        let e52 := U c52 d62 d42 d53 d51
        let e43 := U c43 d53 d33 d44 d42
        Q d33 e61 e52 e43 d71 d62 d53 d44 c81 c72 c63 c54 b55 = true)) ∧
    (∀ (d33 e61 e52 e43 d71 d62 d53 d44 c81 c72 c63 c54 b55 : Bool),
      Q d33 e61 e52 e43 d71 d62 d53 d44 c81 c72 c63 c54 b55 = true → ∀ (d91 d82 d73 d64 d55 : Bool),
      L c81 c72 c63 c54 b55 d91 d82 d73 d64 d55 = true →
      let e81 := U c81 d91 d71 d82 false
      let e72 := U c72 d82 d62 d73 d71
      let e63 := U c63 d73 d53 d64 d62
      let e54 := U c54 d64 d44 d55 d53
      P d33 e61 e52 e43 d71 d62 d53 d44 e81 e72 e63 e54 d55 = true) := by
  refine ⟨(fun a33 a61 a52 a43 a71 a62 a53 a44 a81 a72 a63 a54 a55 =>
    (0x16611677f9d6f9ff00000000000000000000000000000000000000000000000077773761ffffffd6000000000000000000000000000000003803383b0000000000000000000000000b8b0b8b0000000000000000000000001b3b18030000000000000000000000000000000000000000000000000000000000000000630763670000000000000000000000000737003700000000969f969f00000000676767070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037363700000000009f0f9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006307636776637677f996f9ff000000000000000063676367969f969f000000006767670777777763ffffff9600000000000000000000000000000000390b393b0000000000000000fcd6fcfe000000000000000000000000d6dfd6df3b3b390b0000000000000000fefefcd600000000000000000000000000000000000000000000000060606060f016f0f600000000073700370000000000000000000000000000000077637761f6f6f01600000000000000000000000000000000000000000000000000000000000000000b8b0b8b00000000000000000000000000000000000000000000000000000000000000000000000000670767009f0f9f000000000000000000000000f090f0f000000000000000000000000000000000000000006300000077600000ff90000000000000000000000000000000cc0ccc0000000000000000000000000000000000000000000000000000000000000000390900000000000000000000fed200000000000000373637006707670097079700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ).testBit
      ((((((((((((a33.toNat * 2 + a61.toNat) * 2 + a52.toNat) * 2 + a43.toNat) * 2 + a71.toNat) * 2 + a62.toNat) * 2 + a53.toNat) * 2 + a44.toNat) * 2 + a81.toNat) * 2 + a72.toNat) * 2 + a63.toNat) * 2 + a54.toNat) * 2 + a55.toNat)),
    (fun d33 e61 e52 e43 d71 d62 d53 d44 c81 c72 c63 c54 b55 =>
    (0xc000000f30000000000000000000000000000000000000000000000000c0c0c00c2f3420000000000000000000000000000000000000000c0000000000000000000000000c000c00000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000f0000000000003003300000000000373027000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000c3c003033330000000000000000300430003000300000000000030303000c3c0c00033303000000000000000000000000000000000000c0c0c3000000000000000000d00cfc000000000000000000000000f000f00003c3010000000000000000000cfc0c00000000000000000000000000000000000000000000000000000000c000000030000000000003000000000000000000000000000000000000c4c0c400303030000000000000000000000000000000000000000000000000000000000000000000c000c000000000000000000000000000000000000000000000000000000000000000000000000000000c000c00030003000000000000000000000000000030000000000000000000000000000000000000000000020000003c00000033000000000000000000000000000000000c000c0000000000000000000000000000000000000000000000000000000000000000c10000000000000000000000fc000000000000000003030300c404c40030003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ).testBit
      ((((((((((((d33.toNat * 2 + e61.toNat) * 2 + e52.toNat) * 2 + e43.toNat) * 2 + d71.toNat) * 2 + d62.toNat) * 2 + d53.toNat) * 2 + d44.toNat) * 2 + c81.toNat) * 2 + c72.toNat) * 2 + c63.toNat) * 2 + c54.toNat) * 2 + b55.toNat)),
    (fun a81 a72 a63 a54 a55 b91 b82 b73 b64 b55 =>
    (0x9b939b009b939b003b393b00151515006707670067076700ef0fef00550555390b393b390b393b930b939b510551557663767776637677fee9feff555555550b9b0b9b0b9b0b9b0b3b0b3b051505156367636763676367e9efe9ef555555553b3b3b3b3b3b3b3b9b9b9b9b555555557777777777777777ffffffff55555555 : ℕ).testBit
      (((((((((a81.toNat * 2 + a72.toNat) * 2 + a63.toNat) * 2 + a54.toNat) * 2 + a55.toNat) * 2 + b91.toNat) * 2 + b82.toNat) * 2 + b73.toNat) * 2 + b64.toNat) * 2 + b55.toNat)), ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourSamples

namespace FourSamples
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R2_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem exact_test :
    (∀ T : ℕ, 21 ≤ T → T%2 = 1 → cell 782 T 2 1 = true) ↔
    ∀ k : ℕ, let t := 29+4*k
      (cell 782 (t+3) 4 2 = (cell 782 (t+1) 4 2 || cell 782 (t+1) 3 3)) ∧
      (cell 782 (t+3) 5 1 = true → cell 782 (t+3) 4 2 = false) := by
  have hc := certificate
  extract_lets U at hc
  obtain ⟨P, Q, L, seed, outer, step, last⟩ := hc
  let good (t : ℕ) :=
    (∀ x : ℤ, 2 ≤ x → x+14 ≤ t → cell 782 t x 0 = false) ∧
    cell 782 t 1 0 = true ∧ cell 782 t 2 1 = true ∧
    cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
    P (cell 782 t 3 3) (cell 782 t 6 1) (cell 782 t 5 2) (cell 782 t 4 3) (cell 782 t 7 1) (cell 782 t 6 2) (cell 782 t 5 3) (cell 782 t 4 4) (cell 782 t 8 1) (cell 782 t 7 2) (cell 782 t 6 3) (cell 782 t 5 4) (cell 782 t 5 5) = true
  let test (t : ℕ) :=
    (cell 782 (t+3) 4 2 = (cell 782 (t+1) 4 2 || cell 782 (t+1) 3 3)) ∧
    (cell 782 (t+3) 5 1 = true → cell 782 (t+3) 4 2 = false)
  have start : good 29 := by
    obtain ⟨i10, i21, i32, i41, i33, i61, i52, i43, i71, i62, i53, i44, i81, i72, i63, i54, i55⟩ := initial.2.2.2.2
    refine ⟨initial.2.2.1, i10, i21, i32, i41, ?_⟩
    rw [i33, i61, i52, i43, i71, i62, i53, i44, i81, i72, i63, i54, i55]
    exact seed
  have stencil (t : ℕ) (x y : ℤ) {o e w n s : Bool}
      (h : cell 782 t x y = o)
      (he : cell 782 t (x+1) y = e) (hw : cell 782 t (x-1) y = w)
      (hn : cell 782 t x (y+1) = n) (hs : cell 782 t x (y-1) = s) :
      cell 782 (t+1) x y = U o e w n s := by
    rw [← h, ← he, ← hw, ← hn, ← hs]
    rfl
  have omit42 (o e n : Bool) : U o e false n true = U false e false n true := by
    cases o <;> cases e <;> cases n <;> rfl
  have omit51 (o e n : Bool) : U o e true n false = U false e true n false := by
    cases o <;> cases e <;> cases n <;> rfl
  have allowed (t : ℕ) (ht : 29 ≤ t)
      (g0 : ∀ x : ℤ, 2 ≤ x → x+14 ≤ t → cell 782 t x 0 = false) :
      L (cell 782 t 8 1) (cell 782 t 7 2) (cell 782 t 6 3) (cell 782 t 5 4) (cell 782 t 5 5) (cell 782 (t+1) 9 1) (cell 782 (t+1) 8 2) (cell 782 (t+1) 7 3) (cell 782 (t+1) 6 4) (cell 782 (t+1) 5 5) = true := by
    have hb91 : cell 782 (t+1) 9 1 =
        U (cell 782 t 9 1) (cell 782 t 10 1) (cell 782 t 8 1) (cell 782 t 9 2) false :=
      stencil t 9 1 rfl rfl rfl rfl (g0 9 (by decide) (by omega))
    have hb82 : cell 782 (t+1) 8 2 =
        U (cell 782 t 8 2) (cell 782 t 9 2) (cell 782 t 7 2) (cell 782 t 8 3) (cell 782 t 8 1) :=
      stencil t 8 2 rfl rfl rfl rfl rfl
    have hb73 : cell 782 (t+1) 7 3 =
        U (cell 782 t 7 3) (cell 782 t 8 3) (cell 782 t 6 3) (cell 782 t 7 4) (cell 782 t 7 2) :=
      stencil t 7 3 rfl rfl rfl rfl rfl
    have hb64 : cell 782 (t+1) 6 4 =
        U (cell 782 t 6 4) (cell 782 t 7 4) (cell 782 t 5 4) (cell 782 t 6 5) (cell 782 t 6 3) :=
      stencil t 6 4 rfl rfl rfl rfl rfl
    have hb55 : cell 782 (t+1) 5 5 =
        U (cell 782 t 5 5) (cell 782 t 6 5) (cell 782 t 5 4) (cell 782 t 6 5) (cell 782 t 5 4) :=
      stencil t 5 5 rfl rfl (cell_swap t 5 4) (cell_swap t 6 5) rfl
    have hl := outer (cell 782 t 8 1) (cell 782 t 7 2) (cell 782 t 6 3) (cell 782 t 5 4) (cell 782 t 9 1) (cell 782 t 8 2) (cell 782 t 7 3) (cell 782 t 6 4) (cell 782 t 5 5) (cell 782 t 10 1) (cell 782 t 9 2) (cell 782 t 8 3) (cell 782 t 7 4) (cell 782 t 6 5)
    simp only [← hb91, ← hb82, ← hb73, ← hb64, ← hb55] at hl
    exact hl
  have block (t : ℕ) (ht : 29 ≤ t) (ho : t%2 = 1) (hg : good t) :
      cell 782 (t+2) 2 1 = true ∧ cell 782 (t+4) 2 1 = true ∧
      (cell 782 (t+6) 2 1 = true ↔ test t) ∧ (test t → good (t+4)) := by
    obtain ⟨g0,h10,h21,h32,h41,hp⟩ := hg
    obtain ⟨g1,g2,hb22,hb31,hc10,hc21⟩ := advance t ht ho g0 h21
    rw [h32] at hb22
    rw [h41, h32] at hb31
    change cell 782 (t+1) 3 1 = false at hb31
    rw [h10] at hc10
    change cell 782 (t+2) 1 0 = false at hc10
    have pc := hc21.mpr (.inr ⟨h32,h41⟩)
    obtain ⟨g3,g4,hd22,hd31,he10,he21⟩ := advance (t+2) (by omega) (by omega) g2 pc
    rw [hc10] at he10
    change cell 782 (t+4) 1 0 = true at he10
    have pe := he21.mpr (.inl hc10)
    have pf := (advance (t+4) (by omega) (by omega) g4 pe).2.2.2.2.2
    rw [he10, Bool.true_eq_false, false_or] at pf
    -- The first part reads the inner cells only. It detects failure two ticks in advance.
    have hb33 : cell 782 (t+1) 3 3 =
        U (cell 782 t 3 3) (cell 782 t 4 3) false (cell 782 t 4 3) false :=
      stencil t 3 3 rfl rfl ((cell_swap t 3 2).trans h32) (cell_swap t 4 3) h32
    have hb42 : cell 782 (t+1) 4 2 =
        U false (cell 782 t 5 2) false (cell 782 t 4 3) true := by
      calc
        _ = U (cell 782 t 4 2) (cell 782 t 5 2) false (cell 782 t 4 3) true :=
          stencil t 4 2 rfl rfl h32 rfl h41
        _ = _ := omit42 _ _ _
    have hb51 : cell 782 (t+1) 5 1 =
        U false (cell 782 t 6 1) true (cell 782 t 5 2) false := by
      calc
        _ = U (cell 782 t 5 1) (cell 782 t 6 1) true (cell 782 t 5 2) false :=
          stencil t 5 1 rfl rfl h41 rfl (g0 5 (by decide) (by omega))
        _ = _ := omit51 _ _ _
    have hc32 : cell 782 (t+2) 3 2 =
        U false (cell 782 (t+1) 4 2) false (cell 782 (t+1) 3 3) false :=
      stencil (t+1) 3 2 ((paired t 3 2 (by omega)).trans h32) rfl hb22 rfl hb31
    have hc41 : cell 782 (t+2) 4 1 =
        U true (cell 782 (t+1) 5 1) false (cell 782 (t+1) 4 2) false :=
      stencil (t+1) 4 1 ((paired t 4 1 (by omega)).trans h41) rfl hb31 rfl (g1 4 (by decide) (by omega))
    have hb71 : cell 782 (t+1) 7 1 =
        U (cell 782 t 7 1) (cell 782 t 8 1) (cell 782 t 6 1) (cell 782 t 7 2) false :=
      stencil t 7 1 rfl rfl rfl rfl (g0 7 (by decide) (by omega))
    have hb62 : cell 782 (t+1) 6 2 =
        U (cell 782 t 6 2) (cell 782 t 7 2) (cell 782 t 5 2) (cell 782 t 6 3) (cell 782 t 6 1) :=
      stencil t 6 2 rfl rfl rfl rfl rfl
    have hb53 : cell 782 (t+1) 5 3 =
        U (cell 782 t 5 3) (cell 782 t 6 3) (cell 782 t 4 3) (cell 782 t 5 4) (cell 782 t 5 2) :=
      stencil t 5 3 rfl rfl rfl rfl rfl
    have hb44 : cell 782 (t+1) 4 4 =
        U (cell 782 t 4 4) (cell 782 t 5 4) (cell 782 t 4 3) (cell 782 t 5 4) (cell 782 t 4 3) :=
      stencil t 4 4 rfl rfl (cell_swap t 4 3) (cell_swap t 5 4) rfl
    have hc61 : cell 782 (t+2) 6 1 =
        U (cell 782 t 6 1) (cell 782 (t+1) 7 1) (cell 782 (t+1) 5 1) (cell 782 (t+1) 6 2) false :=
      stencil (t+1) 6 1 (paired t 6 1 (by omega)) rfl rfl rfl (g1 6 (by decide) (by omega))
    have hc52 : cell 782 (t+2) 5 2 =
        U (cell 782 t 5 2) (cell 782 (t+1) 6 2) (cell 782 (t+1) 4 2) (cell 782 (t+1) 5 3) (cell 782 (t+1) 5 1) :=
      stencil (t+1) 5 2 (paired t 5 2 (by omega)) rfl rfl rfl rfl
    have hc43 : cell 782 (t+2) 4 3 =
        U (cell 782 t 4 3) (cell 782 (t+1) 5 3) (cell 782 (t+1) 3 3) (cell 782 (t+1) 4 4) (cell 782 (t+1) 4 2) :=
      stencil (t+1) 4 3 (paired t 4 3 (by omega)) rfl rfl rfl rfl
    have hd33 : cell 782 (t+3) 3 3 =
        U (cell 782 (t+1) 3 3) (cell 782 (t+2) 4 3) (cell 782 (t+2) 3 2) (cell 782 (t+2) 4 3) (cell 782 (t+2) 3 2) :=
      stencil (t+2) 3 3 (paired (t+1) 3 3 (by omega)) rfl (cell_swap (t+2) 3 2) (cell_swap (t+2) 4 3) rfl
    have hd42 : cell 782 (t+3) 4 2 =
        U (cell 782 (t+1) 4 2) (cell 782 (t+2) 5 2) (cell 782 (t+2) 3 2) (cell 782 (t+2) 4 3) (cell 782 (t+2) 4 1) :=
      stencil (t+2) 4 2 (paired (t+1) 4 2 (by omega)) rfl rfl rfl rfl
    have hd51 : cell 782 (t+3) 5 1 =
        U (cell 782 (t+1) 5 1) (cell 782 (t+2) 6 1) (cell 782 (t+2) 4 1) (cell 782 (t+2) 5 2) false :=
      stencil (t+2) 5 1 (paired (t+1) 5 1 (by omega)) rfl rfl rfl (g2 5 (by decide) (by omega))
    have he32 : cell 782 (t+4) 3 2 =
        U (cell 782 (t+2) 3 2) (cell 782 (t+3) 4 2) (cell 782 (t+2) 3 2) (cell 782 (t+3) 3 3) (!(cell 782 (t+2) 4 1 || cell 782 (t+2) 3 2)) :=
      stencil (t+3) 3 2 (paired (t+2) 3 2 (by omega)) rfl hd22 rfl hd31
    have he41 : cell 782 (t+4) 4 1 =
        U (cell 782 (t+2) 4 1) (cell 782 (t+3) 5 1) (!(cell 782 (t+2) 4 1 || cell 782 (t+2) 3 2)) (cell 782 (t+3) 4 2) false :=
      stencil (t+3) 4 1 (paired (t+2) 4 1 (by omega)) rfl hd31 rfl (g3 4 (by decide) (by omega))
    have run := step (cell 782 t 3 3) (cell 782 t 6 1) (cell 782 t 5 2) (cell 782 t 4 3) (cell 782 t 7 1) (cell 782 t 6 2) (cell 782 t 5 3) (cell 782 t 4 4) (cell 782 t 8 1) (cell 782 t 7 2) (cell 782 t 6 3) (cell 782 t 5 4) (cell 782 t 5 5) hp
    simp only [← hb33, ← hb42, ← hb51, ← hc32, ← hc41, ← hb71, ← hb62, ← hb53, ← hb44,
      ← hc61, ← hc52, ← hc43, ← hd33, ← hd42, ← hd51, ← he32, ← he41] at run
    refine ⟨pc, pe, pf.trans run.1, ?_⟩
    intro pass
    obtain ⟨ex,ey⟩ := run.1.mpr pass
    refine ⟨g4,he10,pe,ex,ey,?_⟩
    -- Two uses of L carry every admissible pair of exterior updates through the block.
    have middle := run.2 ex ey (cell 782 (t+1) 9 1) (cell 782 (t+1) 8 2) (cell 782 (t+1) 7 3) (cell 782 (t+1) 6 4) (cell 782 (t+1) 5 5) (allowed t ht g0)
    have hc81 : cell 782 (t+2) 8 1 =
        U (cell 782 t 8 1) (cell 782 (t+1) 9 1) (cell 782 (t+1) 7 1) (cell 782 (t+1) 8 2) false :=
      stencil (t+1) 8 1 (paired t 8 1 (by omega)) rfl rfl rfl (g1 8 (by decide) (by omega))
    have hc72 : cell 782 (t+2) 7 2 =
        U (cell 782 t 7 2) (cell 782 (t+1) 8 2) (cell 782 (t+1) 6 2) (cell 782 (t+1) 7 3) (cell 782 (t+1) 7 1) :=
      stencil (t+1) 7 2 (paired t 7 2 (by omega)) rfl rfl rfl rfl
    have hc63 : cell 782 (t+2) 6 3 =
        U (cell 782 t 6 3) (cell 782 (t+1) 7 3) (cell 782 (t+1) 5 3) (cell 782 (t+1) 6 4) (cell 782 (t+1) 6 2) :=
      stencil (t+1) 6 3 (paired t 6 3 (by omega)) rfl rfl rfl rfl
    have hc54 : cell 782 (t+2) 5 4 =
        U (cell 782 t 5 4) (cell 782 (t+1) 6 4) (cell 782 (t+1) 4 4) (cell 782 (t+1) 5 5) (cell 782 (t+1) 5 3) :=
      stencil (t+1) 5 4 (paired t 5 4 (by omega)) rfl rfl rfl rfl
    have hd71 : cell 782 (t+3) 7 1 =
        U (cell 782 (t+1) 7 1) (cell 782 (t+2) 8 1) (cell 782 (t+2) 6 1) (cell 782 (t+2) 7 2) false :=
      stencil (t+2) 7 1 (paired (t+1) 7 1 (by omega)) rfl rfl rfl (g2 7 (by decide) (by omega))
    have hd62 : cell 782 (t+3) 6 2 =
        U (cell 782 (t+1) 6 2) (cell 782 (t+2) 7 2) (cell 782 (t+2) 5 2) (cell 782 (t+2) 6 3) (cell 782 (t+2) 6 1) :=
      stencil (t+2) 6 2 (paired (t+1) 6 2 (by omega)) rfl rfl rfl rfl
    have hd53 : cell 782 (t+3) 5 3 =
        U (cell 782 (t+1) 5 3) (cell 782 (t+2) 6 3) (cell 782 (t+2) 4 3) (cell 782 (t+2) 5 4) (cell 782 (t+2) 5 2) :=
      stencil (t+2) 5 3 (paired (t+1) 5 3 (by omega)) rfl rfl rfl rfl
    have hd44 : cell 782 (t+3) 4 4 =
        U (cell 782 (t+1) 4 4) (cell 782 (t+2) 5 4) (cell 782 (t+2) 4 3) (cell 782 (t+2) 5 4) (cell 782 (t+2) 4 3) :=
      stencil (t+2) 4 4 (paired (t+1) 4 4 (by omega)) rfl (cell_swap (t+2) 4 3) (cell_swap (t+2) 5 4) rfl
    have he61 : cell 782 (t+4) 6 1 =
        U (cell 782 (t+2) 6 1) (cell 782 (t+3) 7 1) (cell 782 (t+3) 5 1) (cell 782 (t+3) 6 2) false :=
      stencil (t+3) 6 1 (paired (t+2) 6 1 (by omega)) rfl rfl rfl (g3 6 (by decide) (by omega))
    have he52 : cell 782 (t+4) 5 2 =
        U (cell 782 (t+2) 5 2) (cell 782 (t+3) 6 2) (cell 782 (t+3) 4 2) (cell 782 (t+3) 5 3) (cell 782 (t+3) 5 1) :=
      stencil (t+3) 5 2 (paired (t+2) 5 2 (by omega)) rfl rfl rfl rfl
    have he43 : cell 782 (t+4) 4 3 =
        U (cell 782 (t+2) 4 3) (cell 782 (t+3) 5 3) (cell 782 (t+3) 3 3) (cell 782 (t+3) 4 4) (cell 782 (t+3) 4 2) :=
      stencil (t+3) 4 3 (paired (t+2) 4 3 (by omega)) rfl rfl rfl rfl
    simp only [← hc81, ← hc72, ← hc63, ← hc54, ← hd71, ← hd62, ← hd53, ← hd44, ← he61, ← he52, ← he43] at middle
    have hl := allowed (t+2) (by omega) g2
    rw [paired (t+1) 5 5 (by omega)] at hl
    have finish := last (cell 782 (t+3) 3 3) (cell 782 (t+4) 6 1) (cell 782 (t+4) 5 2) (cell 782 (t+4) 4 3) (cell 782 (t+3) 7 1) (cell 782 (t+3) 6 2) (cell 782 (t+3) 5 3) (cell 782 (t+3) 4 4) (cell 782 (t+2) 8 1) (cell 782 (t+2) 7 2) (cell 782 (t+2) 6 3) (cell 782 (t+2) 5 4) (cell 782 (t+1) 5 5) middle (cell 782 (t+3) 9 1) (cell 782 (t+3) 8 2) (cell 782 (t+3) 7 3) (cell 782 (t+3) 6 4) (cell 782 (t+3) 5 5) hl
    have he81 : cell 782 (t+4) 8 1 =
        U (cell 782 (t+2) 8 1) (cell 782 (t+3) 9 1) (cell 782 (t+3) 7 1) (cell 782 (t+3) 8 2) false :=
      stencil (t+3) 8 1 (paired (t+2) 8 1 (by omega)) rfl rfl rfl (g3 8 (by decide) (by omega))
    have he72 : cell 782 (t+4) 7 2 =
        U (cell 782 (t+2) 7 2) (cell 782 (t+3) 8 2) (cell 782 (t+3) 6 2) (cell 782 (t+3) 7 3) (cell 782 (t+3) 7 1) :=
      stencil (t+3) 7 2 (paired (t+2) 7 2 (by omega)) rfl rfl rfl rfl
    have he63 : cell 782 (t+4) 6 3 =
        U (cell 782 (t+2) 6 3) (cell 782 (t+3) 7 3) (cell 782 (t+3) 5 3) (cell 782 (t+3) 6 4) (cell 782 (t+3) 6 2) :=
      stencil (t+3) 6 3 (paired (t+2) 6 3 (by omega)) rfl rfl rfl rfl
    have he54 : cell 782 (t+4) 5 4 =
        U (cell 782 (t+2) 5 4) (cell 782 (t+3) 6 4) (cell 782 (t+3) 4 4) (cell 782 (t+3) 5 5) (cell 782 (t+3) 5 3) :=
      stencil (t+3) 5 4 (paired (t+2) 5 4 (by omega)) rfl rfl rfl rfl
    simp only [← he81, ← he72, ← he63, ← he54] at finish
    rw [paired (t+3) 3 3 (by omega), paired (t+3) 7 1 (by omega),
      paired (t+3) 6 2 (by omega), paired (t+3) 5 3 (by omega),
      paired (t+3) 4 4 (by omega), paired (t+3) 5 5 (by omega)]
    exact finish
  have reach (h : ∀ k : ℕ, test (29+4*k) ∨ cell 782 (29+4*k+6) 2 1 = true) :
      ∀ k : ℕ, good (29+4*k) := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih =>
      have b := block (29+4*k) (by omega) (by omega) ih
      rw [show 29+4*(k+1) = 29+4*k+4 by omega]
      exact b.2.2.2 ((h k).elim id b.2.2.1.mp)
  constructor
  · intro pulse k
    have g := reach (fun i => .inr (pulse _ (by omega) (by omega))) k
    exact (block _ (by omega) (by omega) g).2.2.1.mp (pulse _ (by omega) (by omega))
  · intro h T ht ho
    by_cases small : T < 29
    · exact initial.2.2.2.1 T ht small ho
    let k := (T-29)/4
    have g := reach (fun i => .inl (h i)) k
    have casesT : T = 29+4*k ∨ T = 29+4*k+2 := by unfold k; omega
    rcases casesT with hT | hT
    · rw [hT]
      exact g.2.2.1
    · rw [hT]
      exact (block _ (by omega) (by omega) g).1

end FourSamples

/-- Transfer along the sixth diagonal. -/
def H1 : Prop :=
  ∀ k : ℕ, cell 782 (32+4*k) 4 2 =
    (cell 782 (30+4*k) 4 2 || cell 782 (30+4*k) 3 3)

/-- Adjacent black cells at the right end are excluded at these times. -/
def H2 : Prop :=
  ∀ k : ℕ, cell 782 (32+4*k) 5 1 = true → cell 782 (32+4*k) 4 2 = false

theorem tests_iff : OMA.R_oeis_a284026_R2_H2_R1.H3 ↔ H1 ∧ H2 := by
  rw [BoundaryPulse.iff_signal, FourSamples.exact_test]
  have r (k : ℕ) : 29+4*k+3 = 32+4*k := by omega
  have s (k : ℕ) : 29+4*k+1 = 30+4*k := by omega
  simp only [r, s, H1, H2, forall_and]

theorem main : H1 → H2 → OMA.R_oeis_a284026_R2_H2_R1.H3 := by
  exact fun a b => tests_iff.mpr ⟨a,b⟩

end OMA.R_oeis_a284026_R2_H2_R1_H3_R1
