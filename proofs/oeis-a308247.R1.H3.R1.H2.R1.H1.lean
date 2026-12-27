import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1

-- Step oeis-a308247.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a308247.R1.H3.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ A B : Finset ℕ, A ⊆ (24 : ℕ).primesBelow → B ⊆ (24 : ℕ).primesBelow →     A.Nonempty → Disjoint A B →     ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧       (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧       (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧       (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧       ∀ r ∈ Y, (r + 2516509) % m ∉ X

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Source: my 19-smooth argument at https://lefttosolve.com/r/147575
-- Credit: @Dugongue for the statement, @jeremymccartycollective-ai for this reduction
-- Credit: @evelyn-pearce3 for the original computational solution, the residue
-- sieve and the formal reduction from the smooth-number problem
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in the seventh case
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean (via LTS Wiki)

/-!
# A single modular obstruction for all differences of 23-smooth numbers

For D = 2516509, the residues of the positive 23-smooth numbers are
disjoint from their translate by D modulo TwentyThree.data.base. Thus in
the requested statement we can use the same modulus and the same set
on both sides, independently of the supports. The nonexistence result
does not require an upper bound on either operand.

* A common support prime would divide D. The ternary tree covers all
  19683 assignments of the nine primes, including empty supports.
* At period k a representative a on one side describes actual values
  a*z^k. Each support prime already divides a. Passing from k to k*m
  takes each exponent of z modulo m and absorbs that part into a.
* If p^(k*h+1) is congruent to p modulo q for each support prime p,
  the h-th power of the actual value agrees with a^h modulo q. This
  also works for p dividing q. Tables of allowed pairs of powers are
  checked at all residues, so a missing bit excludes the pair.
* A prime power test allows a second outcome, zero, for an operand
  containing the distinguished prime. This handles small exponents
  as well as all larger ones.
* Here D = 503 * 5003. At period 2 the powers on either side must
  agree modulo each of these factors. The corresponding tables
  eliminate inconsistent pairs before the lift to period 6.
* For a prime power q with distinguished prime t, suppose t divides
  the old representative b. If multiplying t by any p^k gives t or
  zero modulo q, the operand b*z^k is b or zero modulo q. This lets
  us discard some individual lifts before taking the product of lists.
* At periods 2, 6, 12, 24 and 48 the search exhausts the possibilities.
  The computation uses ordinary reduction in the kernel. All bounds,
  tables and branching rules needed for soundness are checked below.
-/

namespace SmoothGap

/-- All data, including the common modulus, are explicit. -/
structure Data where
  ps : List ℕ
  gap : ℕ
  base : ℕ

/-- A product with arbitrary nonnegative exponents on its support. -/
def pv (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ f p * pv f ps

/-- At period k, a retains all mandatory prime factors. -/
def Fits (d : Data) (us : List ℕ) (a k x : ℕ) : Prop :=
  (∀ p ∈ us, p ∈ d.ps ∧ p ∣ a) ∧ ∃ f, x = a * (pv f us) ^ k

/-- Products giving all lifts from k to k*m, m = 2 or 3. -/
def factors (k m : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let s := factors k m ps
    let w := Nat.pow p k
    if m = 3 then s ++ (s.map (Nat.mul w) ++ s.map (Nat.mul (Nat.mul w w))) else s ++ s.map (Nat.mul w)

theorem factors_mem (k m : ℕ) (hm : m = 2 ∨ m = 3) (f : ℕ → ℕ) (us : List ℕ) :
    (pv (fun p => f p % m) us) ^ k ∈ factors k m us := by
  induction us with
  | nil => simp [pv, factors]
  | cons p ps ih =>
    rw [pv, mul_pow, ← pow_mul, Nat.mul_comm (f p % m) k, pow_mul]
    have hr := Nat.mod_lt (f p) (show 0 < m by omega)
    simp only [factors]
    split <;> simp only [List.mem_append, List.mem_map]
    · rename_i h
      rcases (show f p % m = 0 ∨ f p % m = 1 ∨ f p % m = 2 by omega) with e | e | e
      · exact Or.inl (by simpa only [e, pow_zero, one_mul] using ih)
      · exact Or.inr (Or.inl ⟨_, ih, by rw [e, pow_one]; rfl⟩)
      · exact Or.inr (Or.inr ⟨_, ih, by rw [e, pow_two]; rfl⟩)
    · rcases (show f p % m = 0 ∨ f p % m = 1 by omega) with e | e
      · exact Or.inl (by simpa only [e, pow_zero, one_mul] using ih)
      · exact Or.inr ⟨_, ih, by rw [e, pow_one]; rfl⟩

theorem split_pv (m : ℕ) (f : ℕ → ℕ) (us : List ℕ) :
    pv f us = pv (fun p => f p % m) us * (pv (fun p => f p / m) us) ^ m := by
  induction us with
  | nil => simp [pv]
  | cons p ps ih =>
    simp only [pv, ih, mul_pow]
    have hpow : p ^ (f p % m) * (p ^ (f p / m)) ^ m = p ^ f p := by
      rw [← pow_mul, Nat.mul_comm (f p / m) m, ← pow_add, Nat.mod_add_div]
    rw [← hpow]
    ac_rfl

variable {d : Data} {us : List ℕ} {a k x q t : ℕ}

theorem Fits.lift (hx : Fits d us a k x) {m : ℕ} (hm : m = 2 ∨ m = 3) :
    ∃ v ∈ factors k m us, Fits d us (a*v) (k*m) x := by
  obtain ⟨hd, f, e⟩ := hx
  refine ⟨_, factors_mem k m hm f us, fun p hp => ⟨(hd p hp).1,
    dvd_mul_of_dvd_left (hd p hp).2 _⟩, fun p => f p / m, ?_⟩
  rw [e, split_pv m f us, mul_pow, ← pow_mul, Nat.mul_comm m k, mul_assoc]

end SmoothGap

namespace SmoothGap

/-- Multiplying c by z leaves c unchanged modulo q, except that the result
may be zero if E holds. This property is closed under multiplication in z. -/
def Keeps (q c : ℕ) (E : Prop) (z : ℕ) : Prop :=
  c * z ≡ c [MOD q] ∨ (E ∧ c * z ≡ 0 [MOD q])

variable {q a z w : ℕ} {E : Prop}

theorem Keeps.mul (hz : Keeps q a E z) (hw : Keeps q a E w) :
    Keeps q a E (z*w) := by
  unfold Keeps
  rw [← mul_assoc]
  rcases hz with hz | ⟨he, hz⟩
  · rcases hw with hw | ⟨he, hw⟩
    · exact .inl ((hz.mul_right w).trans hw)
    · exact .inr ⟨he, (hz.mul_right w).trans hw⟩
  · exact .inr ⟨he, by simpa only [zero_mul] using hz.mul_right w⟩

theorem Keeps.pow (hz : Keeps q a E z) (n : ℕ) : Keeps q a E (z^n) := by
  induction n with
  | zero => exact .inl (by rw [pow_zero, mul_one])
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem keeps_pv {us : List ℕ} {k : ℕ} (f : ℕ → ℕ)
    (hs : ∀ p ∈ us, Keeps q a E (p^k)) : Keeps q a E ((pv f us)^k) := by
  induction us with
  | nil => exact .inl (by rw [pv, one_pow, mul_one])
  | cons p ps ih =>
    rw [pv, mul_pow, ← pow_mul, Nat.mul_comm (f p) k, pow_mul]
    exact ((hs p (.head _)).pow _).mul (ih fun t ht => hs t (.tail _ ht))

variable {d : Data} {us : List ℕ} {k x t : ℕ}

/-- A period test on the primes suffices, including primes dividing q. -/
def Stable (d : Data) (q k : ℕ) : Prop :=
  ∀ p ∈ d.ps, p^(k+1) ≡ p [MOD q]

theorem Fits.fixed (hx : Fits d us a k x) {j : ℕ} (hj : 0 < j)
    (hs : Stable d q (k*j)) : x^j ≡ a^j [MOD q] := by
  obtain ⟨h, f, rfl⟩ := hx
  rw [mul_pow, ← pow_mul]
  have h1 : ∀ p ∈ us, Keeps q (a^j) False (p^(k*j)) := by
    intro p hp
    obtain ⟨hi, hd⟩ := h p hp
    obtain ⟨b, hb⟩ := dvd_pow hd hj.ne'
    left
    rw [hb, mul_comm p b, mul_assoc, mul_comm p, ← pow_succ]
    exact (hs p hi).mul_left _
  exact (keeps_pv f h1).resolve_right fun h => h.1

theorem Fits.residue (hx : Fits d us a k x) (hs : Stable d q k) :
    x ≡ a [MOD q] := by
  simpa only [pow_one] using hx.fixed (q := q) (show (0 : ℕ) < 1 by decide) (by simpa only [mul_one] using hs)

/-- A prime power may distinguish a low exponent of t from a large one. -/
def Special (d : Data) (q k t : ℕ) : Prop :=
  ∀ p ∈ d.ps, p^(k+1) ≡ p [MOD q] ∨ (p = t ∧ p^(k+1) ≡ 0 [MOD q])

theorem Fits.special (hx : Fits d us a k x) (hs : Special d q k t) :
    x ≡ a [MOD q] ∨ (t ∣ a ∧ x ≡ 0 [MOD q]) := by
  obtain ⟨h, f, rfl⟩ := hx
  apply keeps_pv
  intro p hp
  obtain ⟨hi, hd⟩ := h p hp
  obtain ⟨b, hb⟩ := hd
  unfold Keeps
  rw [hb, mul_comm p b, mul_assoc, mul_comm p, ← pow_succ]
  rcases hs p hi with h1 | ⟨rfl, h1⟩
  · exact .inl (h1.mul_left _)
  · exact .inr ⟨dvd_mul_left _ _, by simpa only [mul_zero] using h1.mul_left b⟩

end SmoothGap

namespace SmoothGap

/-- A rule indexes a bit table by the powers of two residues. Different
residues may share a slot. For soundness it suffices that every actual
pair sets a bit, which we check directly for all residues modulo q. -/
structure Rule where
  q : ℕ
  h : ℕ
  s : ℕ
  bits : ℕ

def Rule.key (r : Rule) (u : ℕ) : ℕ := Nat.mod (Nat.mod (Nat.pow (Nat.mod u r.q) r.h) r.q) r.s

def Rule.hit (r : Rule) (u v : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight r.bits (Nat.add (Nat.mul (r.key u) r.s) (r.key v))) 2) 1

def Rule.OK (d : Data) (k : ℕ) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ Stable d r.q (k*r.h) ∧
    (List.range r.q).all (fun z => r.hit (z+d.gap) z) = true

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {r : Rule}

theorem Rule.key_eq {u v : ℕ} (h : u ^ r.h ≡ v ^ r.h [MOD r.q]) :
    r.key u = r.key v := by
  change (u % r.q) ^ r.h % r.q % r.s = (v % r.q) ^ r.h % r.q % r.s
  rw [← Nat.pow_mod, ← Nat.pow_mod, show u ^ r.h % r.q = v ^ r.h % r.q from h]

theorem Rule.OK.actual (hf : Rule.OK d k r) (hc : x ≡ y + d.gap [MOD d.base]) :
    r.hit x y = true := by
  obtain ⟨hq, _, hd, _, ht⟩ := hf
  have hy : y ≡ y % r.q [MOD r.q] := (Nat.mod_mod y r.q).symm
  have hx := (hc.of_dvd hd).trans (hy.add_right d.gap)
  have hz := List.all_eq_true.mp ht _ (List.mem_range.mpr (Nat.mod_lt y hq))
  unfold hit at hz ⊢
  rwa [key_eq (hx.pow r.h), key_eq (hy.pow r.h)]

theorem Rule.OK.joint (hf : Rule.OK d k r) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a k x) (hy : Fits d vs b k y) : r.hit a b = true := by
  have hh := hf.actual hc
  unfold hit at hh ⊢
  rwa [key_eq (hx.fixed hf.2.1 hf.2.2.2.1), key_eq (hy.fixed hf.2.1 hf.2.2.2.1)] at hh

theorem Fits.inherits (h : Fits d us a k x) : a ∣ x := by
  obtain ⟨_, f, rfl⟩ := h
  exact dvd_mul_right _ _

/-- One-sided eliminations apply before forming any pairs. -/
def needed (b : ℕ) (tests : List Rule) : List Rule :=
  tests.filter (fun r => Nat.beq (Nat.mod b r.q) 0)

def testOne (left : Bool) (b a : ℕ) (tests : List Rule) : Bool :=
  (needed b tests).all (fun r => if left then r.hit a 0 else r.hit 0 a)

theorem passOne {tests : List Rule} (hf : ∀ r ∈ tests, Rule.OK d k r)
    (hc : x ≡ y + d.gap [MOD d.base]) (hx : Fits d us a k x) (hy : Fits d vs b k y)
    {a₀ b₀ : ℕ} (hax : a₀ ∣ x) (hby : b₀ ∣ y) :
    testOne true b₀ a tests = true ∧ testOne false a₀ b tests = true := by
  constructor <;> apply List.all_eq_true.mpr <;> intro r hr <;>
    obtain ⟨hin, e⟩ := List.mem_filter.mp hr <;> rw [Nat.beq_eq] at e
  · change r.hit a 0 = true
    have hz : y ≡ 0 [MOD r.q] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (Nat.dvd_of_mod_eq_zero e) hby)
    have ht := (hf r hin).actual hc
    unfold Rule.hit at ht ⊢
    rwa [Rule.key_eq (hx.fixed (hf r hin).2.1 (hf r hin).2.2.2.1),
      Rule.key_eq (hz.pow r.h)] at ht
  · change r.hit 0 b = true
    have hz : x ≡ 0 [MOD r.q] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (Nat.dvd_of_mod_eq_zero e) hax)
    have ht := (hf r hin).actual hc
    unfold Rule.hit at ht ⊢
    rwa [Rule.key_eq (hz.pow r.h),
      Rule.key_eq (hy.fixed (hf r hin).2.1 (hf r hin).2.2.2.1)] at ht

end SmoothGap

namespace SmoothGap

structure Stage where
  m : ℕ
  main : ℕ
  special : ℕ
  prime : ℕ
  single : List Rule
  pair : List Rule

/-- A new prime power can already constrain the opposite side before
the lifts are paired. If t divides b, remove that single factor for
the check on the previous period k. -/
def Early (d : Data) (q k t : ℕ) : Prop :=
  k = 1 ∨ ∀ p ∈ d.ps, t * p ^ k ≡ t [MOD q] ∨ t * p ^ k ≡ 0 [MOD q]

def Stage.OK (d : Data) (k : ℕ) (s : Stage) : Prop :=
  (s.m = 2 ∨ s.m = 3) ∧ s.main ∣ d.base ∧ s.special ∣ d.base ∧
  d.gap % s.special ≠ 0 ∧ Stable d s.main (k*s.m) ∧
  Special d s.special (k*s.m) s.prime ∧
  (∀ r ∈ s.single, Rule.OK d (k*s.m) r) ∧ (∀ r ∈ s.pair, Rule.OK d (k*s.m) r) ∧ Early d s.special k s.prime

def valid (d : Data) : ℕ → List Stage → Prop
  | _, [] => True
  | k, s::ss => Stage.OK d k s ∧ valid d (k*s.m) ss

def compatible (d : Data) (s : Stage) (a b : ℕ) : Bool :=
  Nat.beq (Nat.mod a s.main) (Nat.mod (Nat.add b d.gap) s.main) &&
  (Nat.beq (Nat.mod a s.special) (Nat.mod (Nat.add b d.gap) s.special) ||
    (Nat.beq (Nat.mod a s.prime) 0 && Nat.beq (Nat.mod (Nat.add b d.gap) s.special) 0) ||
    (Nat.beq (Nat.mod b s.prime) 0 && Nat.beq (Nat.mod a s.special) (Nat.mod d.gap s.special))) &&
  s.pair.all (fun r => r.hit a b)

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {s : Stage}

theorem Fits.early (hx : Fits d us a k x) {t q : ℕ} (ht : Early d q k t)
    (hk : k ≠ 1) (ha : t ∣ a) : x ≡ a [MOD q] ∨ x ≡ 0 [MOD q] := by
  obtain ⟨hs, f, rfl⟩ := hx
  have hkeep : ∀ p ∈ us, Keeps q t True (p^k) := by
    intro p hp
    rcases ht.resolve_left hk p (hs p hp).1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨trivial, h⟩
  obtain ⟨b, rfl⟩ := ha
  rw [mul_comm t b, mul_assoc]
  rcases keeps_pv f hkeep with h | ⟨_,h⟩
  · exact Or.inl (h.mul_left _)
  · exact Or.inr (by simpa only [mul_zero] using h.mul_left b)

def ahead (d : Data) (s : Stage) (left : Bool) (k b a : ℕ) : Bool :=
  if k = 1 then true else if b % s.prime = 0 then
  (if left then
    Nat.beq (Nat.mod a s.special) (Nat.mod (Nat.add b d.gap) s.special) ||
    Nat.beq (Nat.mod a s.special) (Nat.mod d.gap s.special)
   else
    Nat.beq (Nat.mod (Nat.add a d.gap) s.special) (Nat.mod b s.special) ||
    Nat.beq (Nat.mod (Nat.add a d.gap) s.special) 0) ||
  Nat.beq (Nat.mod a s.prime) 0 else true

theorem ahead_sound (hs : Stage.OK d k s) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a k x) (hy : Fits d vs b k y) {u v : ℕ}
    (hx' : Fits d us u (k*s.m) x) (hy' : Fits d vs v (k*s.m) y) :
    ahead d s true k b u = true ∧ ahead d s false k a v = true := by
  obtain ⟨_, _, hp, _, _, ht, _, _, he⟩ := hs
  have hw := hc.of_dvd hp
  by_cases hk : k = 1
  · simp [ahead, hk]
  constructor
  · simp only [ahead, if_neg hk, if_true]
    split
    · rename_i hb
      simp only [Bool.or_eq_true, Nat.beq_eq]
      rcases hx'.special ht with hu | ⟨hu,_⟩
      · have e := hu.symm.trans hw
        rcases hy.early he hk (Nat.dvd_of_mod_eq_zero hb) with g | g
        · exact Or.inl (Or.inl (e.trans (g.add_right d.gap)))
        · have t := e.trans (g.add_right d.gap)
          rw [zero_add] at t
          exact Or.inl (Or.inr t)
      · exact Or.inr (Nat.mod_eq_zero_of_dvd hu)
    · rfl
  · simp only [ahead, if_neg hk, Bool.false_eq_true, if_false]
    split
    · rename_i ha
      simp only [Bool.or_eq_true, Nat.beq_eq]
      rcases hy'.special ht with gv | ⟨gv,_⟩
      · have e := (hw.trans (gv.add_right d.gap)).symm
        rcases hx.early he hk (Nat.dvd_of_mod_eq_zero ha) with h | h
        · exact Or.inl (Or.inl (e.trans h))
        · have t : (v+d.gap)%s.special = 0%s.special := e.trans h
          exact Or.inl (Or.inr (t.trans (Nat.zero_mod _)))
      · exact Or.inr (Nat.mod_eq_zero_of_dvd gv)
    · rfl


theorem compatible_of (hs : Stage.OK d k s) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a (k*s.m) x) (hy : Fits d vs b (k*s.m) y) :
    compatible d s a b = true := by
  obtain ⟨_, hm, hp, hn, hr, ht, _, hpair, _⟩ := hs
  have hmain := (hx.residue hr).symm.trans ((hc.of_dvd hm).trans
    ((hy.residue hr).add_right d.gap))
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true]
  refine ⟨⟨hmain, ?_⟩, fun r h => (hpair r h).joint hc hx hy⟩
  have hw := hc.of_dvd hp
  rcases hx.special ht with h | ⟨ha, h⟩ <;>
    rcases hy.special ht with g | ⟨hb, g⟩ <;>
    have v := h.symm.trans (hw.trans (g.add_right d.gap))
  · exact Or.inl (Or.inl v)
  · rw [zero_add] at v
    exact Or.inr ⟨Nat.mod_eq_zero_of_dvd hb, v⟩
  · have he : (b+d.gap) % s.special = 0 % s.special := v.symm
    exact Or.inl (Or.inr ⟨Nat.mod_eq_zero_of_dvd ha, he.trans (Nat.zero_mod _)⟩)
  · rw [zero_add] at v
    exact (hn (Eq.trans (show d.gap % s.special = 0 % s.special from v.symm)
      (Nat.zero_mod _))).elim

/-- Try the shorter support first so that an empty list can stop the test. -/
def checkAll (front : Bool) (xs ys : List ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  if front then xs.all fun x => ys.all (f x)
  else ys.all fun y => xs.all fun x => f x y

theorem checkAll_of {xs ys : List ℕ} {f : ℕ → ℕ → Bool} {front : Bool}
    (hc : checkAll front xs ys f = true) (ha : a ∈ xs) (hb : b ∈ ys) :
    f a b = true := by
  unfold checkAll at hc
  split at hc
  · exact List.all_eq_true.mp (List.all_eq_true.mp hc _ ha) _ hb
  · exact List.all_eq_true.mp (List.all_eq_true.mp hc _ hb) _ ha

def lifts (d : Data) (s : Stage) (left : Bool) (us : List ℕ) (a b k : ℕ) : List ℕ :=
  ((factors k s.m us).map (Nat.mul a)).filter fun z =>
    ahead d s left k b z && testOne left b z s.single

/-- True means every lift was eliminated at some stage. -/
def search (d : Data) (us vs : List ℕ) : List Stage → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | s::ss, k, a, b =>
    checkAll (Nat.ble us.length vs.length) (lifts d s true us a b k) (lifts d s false vs b a k)
      (fun u v => !(compatible d s u v) || search d us vs ss (Nat.mul k s.m) u v)

theorem search_sound {ss : List Stage} (hv : valid d k ss)
    (hc : x ≡ y + d.gap [MOD d.base]) (hx : Fits d us a k x) (hy : Fits d vs b k y)
    (he : search d us vs ss k a b = true) : False := by
  induction ss generalizing k a b with
  | nil => simp [search] at he
  | cons s ss ih =>
    obtain ⟨hs, hv'⟩ := hv
    obtain ⟨z, hz, hx'⟩ := hx.lift hs.1
    obtain ⟨w, hw, hy'⟩ := hy.lift hs.1
    obtain ⟨hsx, hsy⟩ := passOne hs.2.2.2.2.2.2.1 hc hx' hy' hx.inherits hy.inherits
    obtain ⟨hu, hvv⟩ := ahead_sound hs hc hx hy hx' hy'
    have hl : a*z ∈ lifts d s true us a b k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hz, rfl⟩, by rw [Bool.and_eq_true]; exact ⟨hu, hsx⟩⟩
    have hr : b*w ∈ lifts d s false vs b a k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hw, rfl⟩, by rw [Bool.and_eq_true]; exact ⟨hvv, hsy⟩⟩
    rw [search] at he
    have he' := checkAll_of he hl hr
    simp only [compatible_of hs hc hx' hy', Bool.not_true, Bool.false_or] at he'
    exact ih hv' hx' hy' he'

end SmoothGap

namespace SmoothGap

/-- Each prime is absent, on the left, or on the right. Both empty
supports are allowed. The support product accounts for the first copy. -/
def tree (d : Data) (ss : List Stage) :
    List ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], us, vs, a, b => search d us vs ss 1 a b
  | p::ps, us, vs, a, b =>
    tree d ss ps us vs a b &&
    (tree d ss ps (p::us) vs (Nat.mul a p) b && tree d ss ps us (p::vs) a (Nat.mul b p))

def Part (d : Data) (f : ℕ → ℕ) (ps us : List ℕ) (a x : ℕ) : Prop :=
  (∀ p ∈ us, p ∈ d.ps ∧ p ∣ a) ∧
  x = a * pv (fun i => f i - 1) us * pv f ps

variable {d : Data} {ss : List Stage} {us vs ps : List ℕ}
  {p a b x y : ℕ} {f g : ℕ → ℕ}

theorem Part.skip (h : Part d f (p::ps) us a x) (hf : f p = 0) :
    Part d f ps us a x := by
  exact ⟨h.1, by simpa only [pv, hf, pow_zero, one_mul] using h.2⟩

theorem Part.take (h : Part d f (p::ps) us a x) (hp : p ∈ d.ps) (hf : f p ≠ 0) :
    Part d f ps (p::us) (a*p) x := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact ⟨hp, dvd_mul_left _ _⟩
    · exact ⟨(h.1 q ht).1, dvd_mul_of_dvd_left (h.1 q ht).2 _⟩
  · have hpow : p ^ f p = p ^ (f p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)]
    rw [h.2]
    simp only [pv, hpow]
    ac_rfl

theorem Part.done (h : Part d f [] us a x) : Fits d us a 1 x :=
  ⟨h.1, (fun i => f i - 1), by simpa only [pv, mul_one, pow_one] using h.2⟩

theorem tree_sound (hv : valid d 1 ss) (hc : x ≡ y + d.gap [MOD d.base])
    (hp : ∀ p ∈ ps, p ∈ d.ps ∧ (f p = 0 ∨ g p = 0))
    (hx : Part d f ps us a x) (hy : Part d g ps vs b y)
    (he : tree d ss ps us vs a b = true) : False := by
  induction ps generalizing us vs a b with
  | nil => exact search_sound hv hc hx.done hy.done he
  | cons p ps ih =>
    have h := hp p (.head _)
    have ht := fun q (h : q ∈ ps) => hp q (.tail _ h)
    rw [tree, Bool.and_eq_true, Bool.and_eq_true] at he
    by_cases hf : f p = 0
    · by_cases hg : g p = 0
      · exact ih ht (hx.skip hf) (hy.skip hg) he.1
      · exact ih ht (hx.skip hf) (hy.take h.1 hg) he.2.2
    · exact ih ht (hx.take h.1 hf) (hy.skip (h.2.resolve_left hf)) he.2.1

theorem excludes (hv : valid d 1 ss) (he : tree d ss d.ps [] [] 1 1 = true)
    (hp : ∀ p ∈ d.ps, f p = 0 ∨ g p = 0) :
    ¬ pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base] := by
  intro hc
  exact tree_sound (f := f) (g := g) hv hc (fun p h => ⟨h, hp p h⟩) (by simp [Part, pv]) (by simp [Part, pv]) he

theorem branch {d : Data} {ss : List Stage} {p : ℕ} {ps us vs : List ℕ} {a b : ℕ}
    (skip : tree d ss ps us vs a b = true)
    (left : tree d ss ps (p::us) vs (a*p) b = true)
    (right : tree d ss ps us (p::vs) a (b*p) = true) :
    tree d ss (p::ps) us vs a b = true := by
  rw [tree, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨skip, left, right⟩

end SmoothGap

namespace SmoothGap

def operand (A : Finset ℕ) (f : ℕ → ℕ) : ℕ := ∏ p ∈ A, p ^ (f p + 1)

noncomputable def states (m : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun r => ∃ f, operand A f % m = r)

theorem mem_states {m r : ℕ} {A : Finset ℕ} (hm : 0 < m) :
    r ∈ states m A ↔ ∃ f, operand A f % m = r := by
  classical
  rw [states, Finset.mem_filter]
  exact ⟨And.right, fun ⟨f, h⟩ =>
    ⟨Finset.mem_range.mpr (h ▸ Nat.mod_lt _ hm), f, h⟩⟩

theorem initial {m : ℕ} (hm : 0 < m) (A : Finset ℕ) :
    (∏ p ∈ A, p) % m ∈ states m A := by
  exact (mem_states hm).mpr ⟨fun _ => 0, by simp [operand]⟩

theorem closed {m : ℕ} (hm : 0 < m) (A : Finset ℕ) :
    ∀ r ∈ states m A, ∀ p ∈ A, r * p % m ∈ states m A := by
  intro r hr p hp
  obtain ⟨f, rfl⟩ := (mem_states hm).mp hr
  refine (mem_states hm).mpr ⟨fun i => f i + if i = p then 1 else 0, ?_⟩
  have hh (i : ℕ) : i ^ (f i + (if i = p then 1 else 0) + 1) =
      i ^ (f i + 1) * (if i = p then i else 1) := by
    split
    · rw [pow_succ]
    · simp
  simp only [operand, hh, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hp]
  rw [Nat.mod_mul_mod]

def extend (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) := if i ∈ A then f i + 1 else 0

theorem operand_eq {ps : List ℕ} {A : Finset ℕ} (hd : ps.Nodup)
    (ha : A ⊆ ps.toFinset) (f : ℕ → ℕ) : operand A f = pv (extend A f) ps := by
  have e : A = ps.toFinset.filter (· ∈ A) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨ha h, h⟩, And.right⟩
  have eq (p : ℕ) : (if p ∈ A then p ^ (f p + 1) else 1) = p ^ extend A f p := by
    unfold extend
    split <;> simp
  unfold operand
  conv_lhs => rw [e, Finset.prod_filter]
  simp only [eq, List.prod_toFinset _ hd]
  generalize extend A f = g
  clear e ha hd
  induction ps with
  | nil => simp [pv]
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, pv, ih]

theorem separation {d : Data} {ss : List Stage}
    (hm : 1 < d.base) (hd : d.ps.Nodup) (hv : valid d 1 ss)
    (he : tree d ss d.ps [] [] 1 1 = true) {A B : Finset ℕ}
    (ha : A ⊆ d.ps.toFinset) (hb : B ⊆ d.ps.toFinset) (hab : Disjoint A B) :
    ∀ r ∈ states d.base B, (r + d.gap) % d.base ∉ states d.base A := by
  have hm' := Nat.zero_lt_of_lt hm
  intro r hr h
  obtain ⟨g, rfl⟩ := (mem_states hm').mp hr
  obtain ⟨f, hf⟩ := (mem_states hm').mp h
  rw [operand_eq hd ha f, operand_eq hd hb g, Nat.mod_add_mod] at hf
  apply excludes (f := extend A f) (g := extend B g) hv he _ hf
  intro p _
  by_cases hp : p ∈ A
  · exact Or.inr (if_neg (Finset.disjoint_left.mp hab hp))
  · exact Or.inl (if_neg hp)

end SmoothGap

namespace SmoothGap

/-- The same modulus separates *all* smooth residues from their translates.
A common support prime would divide both the modulus and the gap. -/
theorem universal {d : Data} {ss : List Stage} {n : ℕ}
    (hm : 1 < d.base) (hd : d.ps.Nodup) (hs : d.ps.toFinset = n.primesBelow)
    (hr : ∀ p ∈ d.ps, p ∣ d.base ∧ ¬p ∣ d.gap)
    (hv : valid d 1 ss) (he : tree d ss d.ps [] [] 1 1 = true)
    {x y : ℕ} (hx : x ∈ n.smoothNumbers) (hy : y ∈ n.smoothNumbers) :
    ¬ x ≡ y + d.gap [MOD d.base] := by
  intro hc
  have ax : x.primeFactors ⊆ d.ps.toFinset := by
    rw [hs]; exact Nat.primeFactors_subset_of_mem_smoothNumbers hx
  have ay : y.primeFactors ⊆ d.ps.toFinset := by
    rw [hs]; exact Nat.primeFactors_subset_of_mem_smoothNumbers hy
  have hne : Disjoint x.primeFactors y.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hpx hpy
    obtain ⟨hp, hg⟩ := hr p (List.mem_toFinset.mp (ax hpx))
    exact hg ((Nat.dvd_add_right (Nat.mem_primeFactors.mp hpy).2.1).mp
      ((hc.dvd_iff hp).mp (Nat.mem_primeFactors.mp hpx).2.1))
  have hm' := Nat.zero_lt_of_lt hm
  have mx := OMA.R_oeis_a308247_R1.actual_residue (Nat.mem_smoothNumbers.mp hx).1
    (initial hm' _) (closed hm' _)
  have my := OMA.R_oeis_a308247_R1.actual_residue (Nat.mem_smoothNumbers.mp hy).1
    (initial hm' _) (closed hm' _)
  apply separation hm hd hv he ax ay hne _ my
  rw [Nat.mod_add_mod, ← show x % d.base = (y+d.gap) % d.base from hc]
  exact mx

/-- The residue set, independent of either support. -/
noncomputable def allStates (m n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun r => ∃ x ∈ n.smoothNumbers, x % m = r)

theorem allStates_mem {m n r : ℕ} (hm : 0 < m) :
    r ∈ allStates m n ↔ ∃ x ∈ n.smoothNumbers, x % m = r := by
  classical
  rw [allStates, Finset.mem_filter]
  exact ⟨And.right, fun ⟨x, hx, e⟩ =>
    ⟨Finset.mem_range.mpr (e ▸ Nat.mod_lt x hm), x, hx, e⟩⟩

theorem witness {m n gap : ℕ} (hm : 1 < m) (hn : 1 < n)
    (he : ∀ {x y : ℕ}, x ∈ n.smoothNumbers → y ∈ n.smoothNumbers →
      ¬ x ≡ y + gap [MOD m]) :
    (∀ A : Finset ℕ, A ⊆ n.primesBelow → (∏ p ∈ A, p) % m ∈ allStates m n) ∧
    (∀ r ∈ allStates m n, ∀ p ∈ n.primesBelow, r*p % m ∈ allStates m n) ∧
    ∀ r ∈ allStates m n, (r+gap) % m ∉ allStates m n := by
  have hm' := Nat.zero_lt_of_lt hm
  have hp : ∀ p ∈ n.primesBelow, p ∈ n.smoothNumbers := fun p h =>
    Nat.mem_smoothNumbers_of_lt (Nat.mem_primesBelow.mp h).2.pos (Nat.mem_primesBelow.mp h).1
  refine ⟨?_, ?_, ?_⟩
  · intro A ha
    exact (allStates_mem hm').mpr ⟨_, Finset.prod_induction (s := A) (fun p => p)
      (fun x => x ∈ n.smoothNumbers) (fun _ _ => Nat.mul_mem_smoothNumbers)
      (Nat.mem_smoothNumbers_of_lt Nat.one_pos hn) (fun p h => hp p (ha h)), rfl⟩
  · intro r hr p h
    obtain ⟨x, hx, rfl⟩ := (allStates_mem hm').mp hr
    exact (allStates_mem hm').mpr ⟨_, Nat.mul_mem_smoothNumbers hx (hp _ h),
      (Nat.mod_mul_mod x p m).symm⟩
  · intro r hr hh
    obtain ⟨y, hy, rfl⟩ := (allStates_mem hm').mp hr
    obtain ⟨x, hx, h⟩ := (allStates_mem hm').mp hh
    rw [Nat.mod_add_mod] at h
    exact he hx hy h

end SmoothGap

namespace TwentyThree
open SmoothGap

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23], 2516509,
  65555749279031332485401754637420423788484995292220618291978104056994207817031925006023360⟩

def test2 : Stage := ⟨2, 6, 8, 2,
  [⟨3, 1, 3, 0x8c⟩,
   ⟨5, 2, 5, 0x1200222⟩,
   ⟨7, 3, 4, 0x674⟩,
   ⟨11, 5, 4, 0x762⟩,
   ⟨13, 6, 5, 0x1cc4⟩,
   ⟨17, 8, 6, 0x120004c2⟩,
   ⟨19, 9, 4, 0x674⟩,
   ⟨23, 11, 4, 0x762⟩],
  [⟨503, 251, 4, 0x421⟩,
   ⟨5003, 2501, 4, 0x421⟩,
   ⟨5, 2, 5, 0x1200222⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test2_ok : Stage.OK data 1 test2 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test6 : Stage := ⟨3, 7, 9, 3,
  [⟨7, 1, 7, 0x404040406020⟩,
   ⟨13, 2, 13, 0x201000004a02000000000000006000050000811000⟩,
   ⟨19, 3, 13, 0x1820011800000088005100022040000000002300100⟩],
  [⟨13, 2, 13, 0x201000004a02000000000000006000050000811000⟩,
   ⟨19, 3, 13, 0x1820011800000088005100022040000000002300100⟩,
   ⟨31, 5, 9, 0x14a5432e5400d1003c080⟩,
   ⟨37, 6, 14, 0x640ad00d409c010003902000000000000000000000a408400⟩,
   ⟨43, 7, 8, 0xd6a2977600f4d640⟩,
   ⟨73, 12, 10, 0xccb3600000c9f1600136cd020⟩,
   ⟨61, 10, 9, 0x1f8fc6b3f1b8f810⟩,
   ⟨109, 18, 10, 0x7a0015a4ed7a5e8005e820⟩,
   ⟨67, 11, 16, 0x604660660000000000000000000000006066606700000000606660664000⟩,
   ⟨79, 13, 10, 0x17a0017a5a97b5e8005e820⟩,
   ⟨97, 16, 11, 0x1ce39c7380000038e738e7008⟩,
   ⟨139, 23, 10, 0x1ce739c60000073dce73840⟩,
   ⟨157, 26, 10, 0x7e1f86f1f87e1f810⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test6_ok : Stage.OK data 2 test6 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test12 : Stage := ⟨2, 65, 16, 2,
  [⟨13, 1, 13, 0x10004001000400180020008002000800200080020⟩,
   ⟨5, 1, 5, 0x182082⟩,
   ⟨17, 4, 7, 0x58054015a282⟩],
  [⟨37, 3, 24, 0x140800000000000000000000000000000000000000000000000000086000000000118000040900408400000080104080012000008a000442000000004104800800004022000004⟩,
   ⟨61, 5, 22, 0x10680000000000200818000000468100000024004094800800000008320164400000000000015220200c02000000100d204120c0000001924004000⟩,
   ⟨73, 6, 17, 0xa0f09458ca00951000003c408011c74100144800000000d1044143308698c180080⟩,
   ⟨97, 8, 33, 0x1020928248100882040004e000000000000000004002040600000000000000001c00601200000000000000000000000000000000000000000002418204302081050000000000000000000000000000000000000000008403048000000000000000001c10008380000000000000000282040240c0040118a401008802000000⟩,
   ⟨109, 9, 24, 0x208110621232111330000000000000321112519320211213000000000000511312000000000000538022230230000000000000329002631022000000000000730302400000⟩,
   ⟨157, 13, 20, 0x7b6186b6000000b3861878700000127b61b6b20b5b61a7a6000001a3100b7900000013734195a400020⟩,
   ⟨181, 15, 32, 0x41200a4001340b30000000000000000000000000000000000000000081840b6041b009200000000081340b60c1b4012000000000c1b0016000000000000000000000000000000000000000000000000080b403200000000081b40b40c1940b400000000001b40a60c0b00b608000000⟩,
   ⟨193, 16, 29, 0xe944022d3a20115151008b5e80044000000093a20103a9000855a88045ea4002200000007bd10000000000000000000000000729100080000000000000000000000000000000000000000000000000000000003de000440000000000000000000003c6080440400000⟩,
   ⟨17, 4, 7, 0x58054015a282⟩,
   ⟨229, 19, 16, 0x5e9e5ed60000dcd6dad6dedc9ede00008edede160000d6d8decd5846ded20004⟩,
   ⟨241, 20, 26, 0x89e4568000000000000000000089c4168000000000000227901a896446a27805a81e4548000000000000226815a00000000000000000002029053000000221915a000000227914889c416800000089e4520000100⟩,
   ⟨277, 23, 37, 0x6801918313402c8c088000000000d00a230620000000000000000000000000000000000000000000000000000000000000000000000000068059182100000000012016460c4d00b030620000000000000000001a016460c00000000000000000000000000001801640084d0092306200000000000000000000000000000000000000000000003402c8c109a016420860000000000000000000000000000a016460c4000002000⟩,
   ⟨313, 26, 30, 0xc314c8800000000000000000000008c214cca30c51320000000000000000000000000000008c1144ca10c53220000000000000000000000230c13220000000230c533200000000000000088114cca30c53320000000000000008c314cc830813230000000000000008c314cc80000010⟩,
   ⟨349, 29, 31, 0x1a40202ab4804a5500000000c2012954000000000000000690096aa00000000000000000000000000000000000000000000000000000000000000d2012d54000000000000000690086aa00000001a4025aab4804b4180000000d2012d54000000014804b550000000052012d14000000034804b1540000000⟩,
   ⟨337, 28, 25, 0x69658d34b2c68000000c2490b0000000000001a5963400000061658d34a2c6800000000000069658d0000001859634d2ca1a0000000000000000000c2cb1a69658d0000001a59630100000⟩,
   ⟨29, 7, 10, 0x18761800000000018621802⟩,
   ⟨41, 10, 6, 0x1e5de788⟩,
   ⟨373, 31, 41, 0x2808600161340430809280000000000d010c202ca000000000000000000000000000000000000000000000000000000000000000000000000d010c2028a00000000000000000000000000000000000000000680841016534043080b2800000000000000000000000000000000000000001a021840594000000000000000000000000000000000000000000000000000000000000000000000001a0218405940000000000680861016514043080a2c00000000000000000000680861016500000000001a0218405148000000000⟩,
   ⟨397, 33, 27, 0x1409e9200000005127e4c000000000000000000005127e4000000000000002893f2400000000000001449f922093f245127e48a24fc914497922893f2400000000000001449f9200000000000000824fc91000000⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test12_ok : Stage.OK data 6 test12 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test24 : Stage := ⟨2, 1, 32, 2,
  [⟨17, 2, 10, 0x1404400300032020a12004402⟩],
  [⟨73, 3, 68, 0x108000000000002300020000000000002000000000800040040000000001000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000080000100000000000000000000000000000000000000000000000000004000000000000000c0800040000800000000000000000000000101000000000004000000000000000000000000000000000000000000000004202000000000000000000000000000000000000000100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000040002000000400000000000000000000000000000000000000000000400000000102000000000000000001000800000000008000000000040020010000000000000000000000000000000000000000000000000000000000000010000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000040001000008000001000100080000000000003000000040000020040000000000000000000000000000000000000000200000000008400000080000200002001000800002000000801000000002000000000080000000000⟩,
   ⟨97, 4, 68, 0x400000000000224000000000000000000100400002100000000000000100201000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000000402000000000000000000000000000000000000000000000000000000000440000004000200000000000000000000000000000000000000000000005000300000000000000000000000000000000000000000000000000000000000121000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000080800000010000000010000120400000000000000000004000080000400010000000000000000000000000000000000000000000000000000000000000000000000400008000000028000000000000000000000000000000000000200000000110001000000000002000003000000000008002800004480020000000000000000000000000000008000020100020000000000000000000000000000000000000000000000000000200000080010002000000000000000000000000000000000001004000080000002000000000000000000000000000000000000000000000000000010000000010800080000000000000000000000000001080024010000080800000080000048000000120000000080120200000000000000000000000000000000000000000200000000110000000000000001000000⟩,
   ⟨17, 2, 10, 0x1404400300032020a12004402⟩,
   ⟨193, 8, 52, 0x1112401000a00000000000000000000000000009010000030200000000000000000000000000040101020188000000000000000000000000000240040400108800000000000000000000000000000000000000020802400100a2000000000000000103020003200001602000088240046400000a00000000000000001122200222200014600013000800022011a0000000000000020101202101200000670000182000000000000000000000000000000000000000008005400101000000000000000000000000000000000000000000000000000002001004011030000000000000000000000000000000000000000009001021031000800000002310000000000000040044000188004004360010000091212000210000000000000000014740108000000020211880201030000000a0000000000000240114200000a0000000000800⟩,
   ⟨241, 10, 38, 0x8081824640800290360408922444000000000000000000000040100270000000000062200864a101034288000000000000000000010621520021108103900000000000000000002820408910c11801205800000000060000663180000000000000000001104090940a08120208802620103400000000028240842b00101a60cc0000000000401000625b8004108828088204d010420900864588036002800605a0000000000001422842400480a20d00100000000⟩,
   ⟨313, 13, 66, 0x404e008004c8040000000000000000000000000000000000000000000000000002000a00c8800004000000000000000008241400400440814000000000000000000000000000000000001412810210100420000000000000000020011802001000500000000000000000000000000000000000000000000000000001010001031300520000000000000000208002800200320520000000000000000000000000000000008851060408800010800003013210320408a4004008880080c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010420102013006200000000000000000000000000000000082010204c0800808a00051010000020230000000000000000000000000000000008841440480c008000000000000000000000000000000000000000000000000000082404c0440440008200412812001100500000000000000000000000000000000000000000000000000008402801200020720000000000000000000000000000000008010000008404008020443800021100600000000000000000000000000000000000240000400c4c80c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002844300222010012080142008044801c008450802230020220000000000000000000000000000000008a410c0000c4800000000000000020000⟩,
   ⟨337, 14, 89, 0x140884000080400020004000000000000000000000001100a0000800a0100820004000000000000000000000054081440000200082004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088112808000000d00008020000000000000000000000080048200000400410422280000000000000000000000a01408000004004040080a0000000000000000000000000000000000000000000001028001080090180000000000000000000000000000044088004000000602080450000000000000000000000000000000000000000000000000000000000000000000040200042080c00000804400000000000000000000000000000000000000000000000000000000000000000000008144400828068000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800082000404000100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000088400500d00108020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0048020040602010000280000000000000000000000200400884104800041000a4000104000028020008401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100814040082002800840000044a02004020300040028000000000000000000000008140008010000900008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a01420010014000004220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020040880010180c040008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a800420804048200004000000000000000000000000000000000000000000000000000000000000000000044020440000000082080410000000000000000000000000000000000000000000000000000000000000000000000284400002802000840500000000000000000000000402a1000020b00800001100000000040000000000000⟩,
   ⟨41, 5, 15, 0x114280005304000044321051006000000000000000a8071810b800100⟩,
   ⟨89, 11, 14, 0xdb0765200016d25b480009b490d200036820000000da40040⟩,
   ⟨113, 14, 12, 0xb5e000b5eb5c000b1e000b5eb5cb5aa55002⟩,
   ⟨137, 17, 22, 0x2a5048000002a44480000002144800000000000a9513000000a8512000000a851200000000000000000a9512000000000002a544808000⟩,
   ⟨257, 32, 13, 0xadad6d0003536000d6d6368001adad6d00035b4200⟩,
   ⟨233, 29, 14, 0xf4cbd32f4cbd320003d320000000f48bd330000000f4c8020⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test24_ok : Stage.OK data 12 test24 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test48 : Stage := ⟨2, 17, 64, 2,
  [⟨17, 1, 17, 0x180002000080002000080002000080002000080002000080002000080002000080002⟩],
  [⟨97, 2, 97, 0x4000000000000800000000000010000000020000000000000000200000100000000000000000000210000000000000000000000000000000000000000100000000000000200000000000000000000000000000000000001000000200000000000000020000000001000000000000000000000000000000000000080000000000004000000000004000000000008000000000000000000000000000000000000000000000000000000000000000000000000000001004000000000000000000000000000000000000000000000080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000000000000000000000000000000000000000000000000002000010000080000000080000000000000000000000000000000000000000100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040080004000000000000100000000000800000000000080000000000000000000000000000004000000000000000000000100100000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100040000000010080000000000000000000000000000000000000000000000000000000000000000000000000000000100000004000000024000000000000000000000000000400000000000000010200004000000000000000000000000000000000000000000000000000000000000000000000000000000000088000000001000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000040000000000000000000000000080000000008000000000000000000000000000000000000000020000200000000000000000020000020010000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000800080000002000004000000000000000000000000000000000000100000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000400000000000000000000000000000200000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200000000800000000000000000000001000000000000000000000000000000000400000020000000001000000000000000000000800000000000000000000000000000000100000000080000000000000000000000000000000000000000010008000000000000010000000000000000800208000000000000000000000000000080000000000001000004000000000000000000000⟩,
   ⟨193, 4, 152, 0x8400100000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000800100000000000000000000000000000000000000000000000000000000000000000000000000040810000000020000400000000000000000000200000010002000000400000000000000014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000200000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000001000000000400010000000008000000000000002000000800000020000000000000000000000000000480000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000020120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000100100100800000000000000000000000000110000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000004001040000000480000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001080000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000002000000000000020000000800000000000000000000000000300000020000800200000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000000000040000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042000000000000000000004000000000002000010000000100000000000000010000002000000800400000000000000000000200010000000000000000000000000000000000000000000000000008000000000000000000000041000000020000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000080020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000104002000000000000000000000000000000000000000000000000000000000000000000000400018010000000400000100000000000080000004000000004200000000100000000000800000000000000000000000000000000000000000000000000000000000000000000020000000000120002000000000000000000000000000000000000000000000000000001000001000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106020000008000020000000000000000040000000100000000000000000000000000008400000000a000000000000000000000000000000000000000000040000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010400100000010000000000000020000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000100000000000400000000800000000000000000000000000000000000000000002000000000020000000000000200010000000020000000000000000000408002000000000040000000000000000000800000000004080000000000000000000000000000000000000000000000000000000000000000000000000000040040000000000000000008000000000000080000000000000000000000000000000000000000000000000000000020000008000000000120000000000000000000000000000000000000000010000000000000000000000000800200000080000000000200000000000000000001000001000004000000000000000000000000008010020000000000000000000000000000000000000000200000000100000000000000040000800000000000000000000000000000000000002000000⟩,
   ⟨241, 5, 183, 0x10000000000000000001000000000004400000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000040040004001020010000000000100000000000000000240000000000002002000000000010000000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020100000000800000000000002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800002000000000008000000000000000000000000000000010000800004008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000000000000000002000140000000000000000000000000000000000000000000000000020000000000000000000000000000000000050000000060000000000000000000000000000000000000000000000000000000000000002000000000002000001004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000000000000001000000008000000100000000000000000000000000100100008000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000600000000800000000000000000000000000000000000000000000000000110000000000000000000000000000000040000000048000000000000000000000000000000000000000000000000000000000000002010000000020000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002000200004800000000000000000000000000000000002000010004000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000008000080020000200000001000001000000000000000200000000000080040800000000000002000000000000020000080000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400200000000000000000000000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000081000001000000000008000000000003000000000000000200000000000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040020000004000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000200000000040000000000200080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400041000080000400000000000004000000000000000000080020008000000000040000000800000000004002000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000200000800000000000000000080000020000000000080000000000002000000000000000010001000004000000000000000000000000000000000000000000000001000002000000400080000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000c01001000000000000000000000000000000000000000000000000000000000000000000020000000000008000000400022000000000000000000000000000000000000000000000000000002000000004000000000000100000040000000008000000000000000000000000000000000000000000000000000000000000000400000000000002000000001005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000080000000008000000000000000002004000000000000000000000000000000000000000000000000000000000001000000000a0000000000000100000000004000000000000000000001000000000000240100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000200000004108000000000000000000000000004000000220000000800000800000000000000000000000000000208020000000020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000002000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000040000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000084000000000000000000000000000000000000000000000000004000000000001000000000000000000002100100000000000001000000200000000000000000000a40000000000000000200000000000000000000000000000000000000⟩,
   ⟨337, 7, 131, 0x110000002000200050000000001200200000002040000004000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110200000002100021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000220100080210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000800004200000208000008200000000000000008480000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000010080000042020000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000108100000080000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000200010000000200000000400400000204000020000800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008010210008000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000100080000010000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a0000008001800000100400020000000010200100004000000000000000000000000000000000000000000000000000000000000000000400000000000084084000000009000000800060000000000000000002010100002000002000000000000000009402002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000200040000200060008000000000000000000000000000000000000000088000000400400000000002002400000000400020010002040400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000008000900022002000000000010000002000c806000000000040800000008000000010004000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000000000000000000008021220000000000100010000000020810000410000000000000000000000000000000000000000000000000000000000000000000000000000000100000800000018200180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002020020000080000004000000000000000000000000000000000000000000040000000040009080800010000000000000000000000000000000001000000000000000808100030000000020000000000000040014040001000004080000000000000000000000000000000000000100040000000020000910000002000000001000000200000000928020000000000000000000000000000000000000000000040300000000000000800007000080000000000008000201080800004000000000000000000000000000000000000100000020000020020800000000008400000000000000000000000000000000000408000006080000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000002000040001040000820000000000000000000000000000000000000000000000000000000000000000000040000000000800008000000140804000000000000010002090000000020018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110100200000004000000400000000000000010400040a200000800000040000000000220000000180000040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000004000180200000001008000000004000000006000000200000000000000000000000000000000000000000000180400000000020800008000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040000000004300000000000040400080000000801800000000000100020000000000000011000020002421000000000000000000000000000000000000200⟩,
   ⟨433, 9, 166, 0x100802400000040000000000000441000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000800000000011000001008020100004000000000000000001208002804000000000000091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100102200000050000080000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000800000910000100008000202000000000000000000000000000000000000000000000000010010000080004000008000000000010000204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000002001201100400000100000400000004000000000008040040001008000c0000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000404000000808080110000000000000000000000000000000000000000000000400010a020000000004848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000020000004040080800000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000020000002021200020400000404008022000000000004000008000008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081000100010000001120050000000000000000000000000000000000000000000000100000000000048201000000040000200200040000040000000000002240400800000000004080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020011880040004000000000000000000000000c00000000000000000000000000000000000000000800040000000000002000008040400000081000000000000000000000000000000000000000000000008000001000006000000006000000008000040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000200100000080020000000000101200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102010010000022100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002001000400800000000801000000000000200020020000000000000001202000004000008000c000040000000000000000000000000000000000000000000800000000000000000000004c400000000000890100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000018000200100a00000000000000001000000000800440800000000000200000000000006201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000080000010000408000010080000000800000000000000000010000003000100a0000002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900400000800100000002001008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019000400000001000000000000000030040040000000000000000000000000000000000000000000000000000080080000800001110000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002000040004200000000000400000008000000000000000000000000000000000000000008000400000002000000402000000000088000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010820000000000000080000200000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000080004000000000004000020000050800000000010000000000820010001000000200100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000800000510000000000040008000002000804000000000800000000000000801830000000002000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000100010000100000000000120022000000000000000000000000000000000000000000000000000002009000002000020001400000000004000000004080002000000000888000000000008010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200200020000000000100000400080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000020000012004000400040000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000800000100000020000000000106020040000000000000000000000000000000000000000000008000600010000000008020000000001000000200000000000000000000000000000000000000000200000000000000000800000000000800000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000010001001100020000000000040000200000000000200002020008000010080880000010000000000000000000000000000000000000000040⟩,
   ⟨577, 12, 116, 0x1024000100206000400080102020000000000000000000000000000000114000020400000040001000a20000000000000000000000000000000030040028080000002210108800000000000000000000000000000000000000000000000000000000000000100000000000010802240108012015012020020820000080000008020000000000000000000000000000000000200008101040000010001800a0000000000000000000000000000004102000001000200040108000808000000000000000000000000000000400402002042400204000000000010150000290000600000401000000000000000000000000000000000000000000000000000000000000000011000000080000281000008090102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400002001040304000800880800000000000000000000000000000000000000000000000000000000000000000000142010800000009a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010020000108002000215000000000000000000000000000000000000001042400080810000000508000002000000000000000000000000000000410402000040400808000100820810002000210000400001108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500040004302800c00000120000110000028001000008210800020a04004004021024002080000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101040040014140000400000808200004002008182000100240008000a000000000000000000000000000000000400002042018300000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010042020010000000040109010000100124002010000000804000003020020000400000400b0020000821000000040000100400b0c00000920080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000402000018208000000a12000000000000000000000000000000000040200004041880000000808200000042000001418000200001a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000021c0028800040000280814014020001020480000000000008012000002000000000234000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000081010102000000a3200000000021000000002100100020100000000000000000000000000000002020002800102000a0001080900000000000000000000000000000000105000029080040000000900000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010420090800400000100010a00000000000000000000000000000000000000000000000000000000000005202000020000400001500000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120040400003018200040000000000000000000000000000000000000000000000000000000000000000001004040400100048100000800800001140024020000009002000012008000000000000000000000000000000000000400140418908200000802000000000000000000000000000000040100240004200020804080001200000000000000000000000000000014000000020c0020000300900010000200404000000309022400000a0000000000000000000000000000000000000000000000000000000000000430000000002400a00200000280000000000000000000000000000000000500200208100800c0100008002000000000000000000000000000001004040008081020000010000000a00000000000000000001000000000⟩,
   ⟨113, 7, 45, 0x50a0000012000000000000002050400408000000000014000444000200000000000000000000000000000000000000000000008400a040100000000000020040a2000100000000000000000000000000000000000000000000004020100010a000000000000400441000880000000000100810140100000000000001400500204040000000000010800140028000000000001008044200200000000000000000000000880028040810000000000000000000000000000000000000000000000000000000000000000000000200540122000000000000000000000028002081001000000000000804020040140000000000000042009000000000000002⟩,
   ⟨257, 16, 22, 0xcd264a665360d065966532f932c290885000003e2da2519488000008d16d9669b6000003c6c36ad30d80000059b693e0d8600000190db2f1b65010000⟩,
   ⟨353, 22, 43, 0x1160280c1528000000000000000000000000000000011202809152800000000004004a42454a89084068a840000000000000000000000000000000000000000000061290511280000000000000000000008a084828a94000000000022c2421a2240000000000000000000000041280c142800000000000000000000000000000000000000000022c0120a2a44084a430542000000000001612808002c00000000000000000000000000000001161290c140800000000004580843040800000000001161280c01280000000000000000000008a094848290000000000022c2420a22100000004000⟩,
   ⟨401, 25, 36, 0x14679801e00000000014661800c000000000000000000000000000046790a1e106798a1800000000000000000014679820614669821e142398a1e144198a1e000000000000000000106398a1e142598a1e000000000000000000000000000144788a1f000000000146790a1600000000000000000000000000000000000014678821e146788a16046718a1a14671821e040000000⟩,
   ⟨449, 28, 36, 0x8255100b000000000292552032000000000a9255703a000000000000000000292157038000000000000000000a9014703a000000000000000000a80157032000000000a9255703a000000000a9255703a000000000a9054703a00000000009255703a29255703889255603a00000000000000000000000000000000000000000000000000000029255701a29255702a89215703a000000000a8255503a800000000⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test48_ok : Stage.OK data 24 test48 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def stages : List Stage := [test2, test6, test12, test24, test48]

theorem certified : valid data 1 stages :=
  ⟨test2_ok, test6_ok, test12_ok, test24_ok, test48_ok, trivial⟩

theorem full : data.ps.toFinset = Nat.primesBelow 24 := by decide +kernel

theorem allowed : ∀ p ∈ data.ps, p ∣ data.base ∧ ¬p ∣ data.gap := by decide +kernel

end TwentyThree

namespace TwentyThree
open SmoothGap

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case0 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23] [] [] 1 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case10 : tree data stages [5, 7, 11, 13, 17, 19, 23] [2] [] 2 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case110 : tree data stages [7, 11, 13, 17, 19, 23] [3, 2] [] 6 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1110 : tree data stages [11, 13, 17, 19, 23] [5, 3, 2] [] 30 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1111 : tree data stages [11, 13, 17, 19, 23] [7, 5, 3, 2] [] 210 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11120 : tree data stages [13, 17, 19, 23] [5, 3, 2] [7] 30 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11121 : tree data stages [13, 17, 19, 23] [11, 5, 3, 2] [7] 330 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11122 : tree data stages [13, 17, 19, 23] [5, 3, 2] [11, 7] 30 77 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1120 : tree data stages [11, 13, 17, 19, 23] [3, 2] [5] 6 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11210 : tree data stages [13, 17, 19, 23] [7, 3, 2] [5] 42 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11211 : tree data stages [13, 17, 19, 23] [11, 7, 3, 2] [5] 462 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112120 : tree data stages [17, 19, 23] [7, 3, 2] [11, 5] 42 55 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112121 : tree data stages [17, 19, 23] [13, 7, 3, 2] [11, 5] 546 55 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1121220 : tree data stages [19, 23] [7, 3, 2] [13, 11, 5] 42 715 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1121221 : tree data stages [19, 23] [17, 7, 3, 2] [13, 11, 5] 714 715 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11212220 : tree data stages [23] [7, 3, 2] [17, 13, 11, 5] 42 12155 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11212221 : tree data stages [23] [19, 7, 3, 2] [17, 13, 11, 5] 798 12155 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11212222 : tree data stages [23] [7, 3, 2] [19, 17, 13, 11, 5] 42 230945 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11220 : tree data stages [13, 17, 19, 23] [3, 2] [7, 5] 6 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112210 : tree data stages [17, 19, 23] [11, 3, 2] [7, 5] 66 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112211 : tree data stages [17, 19, 23] [13, 11, 3, 2] [7, 5] 858 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112212 : tree data stages [17, 19, 23] [11, 3, 2] [13, 7, 5] 66 455 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11222 : tree data stages [13, 17, 19, 23] [3, 2] [11, 7, 5] 6 385 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1200 : tree data stages [11, 13, 17, 19, 23] [2] [3] 2 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1201 : tree data stages [11, 13, 17, 19, 23] [7, 2] [3] 14 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1202 : tree data stages [11, 13, 17, 19, 23] [2] [7, 3] 2 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1210 : tree data stages [11, 13, 17, 19, 23] [5, 2] [3] 10 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1211 : tree data stages [11, 13, 17, 19, 23] [7, 5, 2] [3] 70 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12120 : tree data stages [13, 17, 19, 23] [5, 2] [7, 3] 10 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12121 : tree data stages [13, 17, 19, 23] [11, 5, 2] [7, 3] 110 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12122 : tree data stages [13, 17, 19, 23] [5, 2] [11, 7, 3] 10 231 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12200 : tree data stages [13, 17, 19, 23] [2] [5, 3] 2 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12201 : tree data stages [13, 17, 19, 23] [11, 2] [5, 3] 22 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12202 : tree data stages [13, 17, 19, 23] [2] [11, 5, 3] 2 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12210 : tree data stages [13, 17, 19, 23] [7, 2] [5, 3] 14 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12211 : tree data stages [13, 17, 19, 23] [11, 7, 2] [5, 3] 154 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12212 : tree data stages [13, 17, 19, 23] [7, 2] [11, 5, 3] 14 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1222 : tree data stages [11, 13, 17, 19, 23] [2] [7, 5, 3] 2 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case200 : tree data stages [7, 11, 13, 17, 19, 23] [] [2] 1 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case201 : tree data stages [7, 11, 13, 17, 19, 23] [5] [2] 5 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case202 : tree data stages [7, 11, 13, 17, 19, 23] [] [5, 2] 1 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2100 : tree data stages [11, 13, 17, 19, 23] [3] [2] 3 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2101 : tree data stages [11, 13, 17, 19, 23] [7, 3] [2] 21 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2102 : tree data stages [11, 13, 17, 19, 23] [3] [7, 2] 3 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2110 : tree data stages [11, 13, 17, 19, 23] [5, 3] [2] 15 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21110 : tree data stages [13, 17, 19, 23] [7, 5, 3] [2] 105 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21111 : tree data stages [13, 17, 19, 23] [11, 7, 5, 3] [2] 1155 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211120 : tree data stages [17, 19, 23] [7, 5, 3] [11, 2] 105 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211121 : tree data stages [17, 19, 23] [13, 7, 5, 3] [11, 2] 1365 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2111220 : tree data stages [19, 23] [7, 5, 3] [13, 11, 2] 105 286 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2111221 : tree data stages [19, 23] [17, 7, 5, 3] [13, 11, 2] 1785 286 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2111222 : tree data stages [19, 23] [7, 5, 3] [17, 13, 11, 2] 105 4862 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21120 : tree data stages [13, 17, 19, 23] [5, 3] [7, 2] 15 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211210 : tree data stages [17, 19, 23] [11, 5, 3] [7, 2] 165 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211211 : tree data stages [17, 19, 23] [13, 11, 5, 3] [7, 2] 2145 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211212 : tree data stages [17, 19, 23] [11, 5, 3] [13, 7, 2] 165 182 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21122 : tree data stages [13, 17, 19, 23] [5, 3] [11, 7, 2] 15 154 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2120 : tree data stages [11, 13, 17, 19, 23] [3] [5, 2] 3 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21210 : tree data stages [13, 17, 19, 23] [7, 3] [5, 2] 21 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21211 : tree data stages [13, 17, 19, 23] [11, 7, 3] [5, 2] 231 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212120 : tree data stages [17, 19, 23] [7, 3] [11, 5, 2] 21 110 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212121 : tree data stages [17, 19, 23] [13, 7, 3] [11, 5, 2] 273 110 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2121220 : tree data stages [19, 23] [7, 3] [13, 11, 5, 2] 21 1430 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2121221 : tree data stages [19, 23] [17, 7, 3] [13, 11, 5, 2] 357 1430 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2121222 : tree data stages [19, 23] [7, 3] [17, 13, 11, 5, 2] 21 24310 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21220 : tree data stages [13, 17, 19, 23] [3] [7, 5, 2] 3 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212210 : tree data stages [17, 19, 23] [11, 3] [7, 5, 2] 33 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2122110 : tree data stages [19, 23] [13, 11, 3] [7, 5, 2] 429 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2122111 : tree data stages [19, 23] [17, 13, 11, 3] [7, 5, 2] 7293 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21221120 : tree data stages [23] [13, 11, 3] [17, 7, 5, 2] 429 1190 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21221121 : tree data stages [23] [19, 13, 11, 3] [17, 7, 5, 2] 8151 1190 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212211220 : tree data stages [] [13, 11, 3] [19, 17, 7, 5, 2] 429 22610 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212211221 : tree data stages [] [23, 13, 11, 3] [19, 17, 7, 5, 2] 9867 22610 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212211222 : tree data stages [] [13, 11, 3] [23, 19, 17, 7, 5, 2] 429 520030 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212212 : tree data stages [17, 19, 23] [11, 3] [13, 7, 5, 2] 33 910 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21222 : tree data stages [13, 17, 19, 23] [3] [11, 7, 5, 2] 3 770 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2200 : tree data stages [11, 13, 17, 19, 23] [] [3, 2] 1 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22010 : tree data stages [13, 17, 19, 23] [7] [3, 2] 7 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22011 : tree data stages [13, 17, 19, 23] [11, 7] [3, 2] 77 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22012 : tree data stages [13, 17, 19, 23] [7] [11, 3, 2] 7 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2202 : tree data stages [11, 13, 17, 19, 23] [] [7, 3, 2] 1 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2210 : tree data stages [11, 13, 17, 19, 23] [5] [3, 2] 5 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22110 : tree data stages [13, 17, 19, 23] [7, 5] [3, 2] 35 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221110 : tree data stages [17, 19, 23] [11, 7, 5] [3, 2] 385 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221111 : tree data stages [17, 19, 23] [13, 11, 7, 5] [3, 2] 5005 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211120 : tree data stages [19, 23] [11, 7, 5] [13, 3, 2] 385 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211121 : tree data stages [19, 23] [17, 11, 7, 5] [13, 3, 2] 6545 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211122 : tree data stages [19, 23] [11, 7, 5] [17, 13, 3, 2] 385 1326 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221120 : tree data stages [17, 19, 23] [7, 5] [11, 3, 2] 35 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221121 : tree data stages [17, 19, 23] [13, 7, 5] [11, 3, 2] 455 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211220 : tree data stages [19, 23] [7, 5] [13, 11, 3, 2] 35 858 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211221 : tree data stages [19, 23] [17, 7, 5] [13, 11, 3, 2] 595 858 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211222 : tree data stages [19, 23] [7, 5] [17, 13, 11, 3, 2] 35 14586 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22120 : tree data stages [13, 17, 19, 23] [5] [7, 3, 2] 5 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221210 : tree data stages [17, 19, 23] [11, 5] [7, 3, 2] 55 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221211 : tree data stages [17, 19, 23] [13, 11, 5] [7, 3, 2] 715 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212120 : tree data stages [19, 23] [11, 5] [13, 7, 3, 2] 55 546 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22121210 : tree data stages [23] [17, 11, 5] [13, 7, 3, 2] 935 546 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22121211 : tree data stages [23] [19, 17, 11, 5] [13, 7, 3, 2] 17765 546 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22121212 : tree data stages [23] [17, 11, 5] [19, 13, 7, 3, 2] 935 10374 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212122 : tree data stages [19, 23] [11, 5] [17, 13, 7, 3, 2] 55 9282 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221220 : tree data stages [17, 19, 23] [5] [11, 7, 3, 2] 5 462 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221221 : tree data stages [17, 19, 23] [13, 5] [11, 7, 3, 2] 65 462 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212220 : tree data stages [19, 23] [5] [13, 11, 7, 3, 2] 5 6006 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22122210 : tree data stages [23] [17, 5] [13, 11, 7, 3, 2] 85 6006 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22122211 : tree data stages [23] [19, 17, 5] [13, 11, 7, 3, 2] 1615 6006 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221222120 : tree data stages [] [17, 5] [19, 13, 11, 7, 3, 2] 85 114114 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221222121 : tree data stages [] [23, 17, 5] [19, 13, 11, 7, 3, 2] 1955 114114 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221222122 : tree data stages [] [17, 5] [23, 19, 13, 11, 7, 3, 2] 85 2624622 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212222 : tree data stages [19, 23] [5] [17, 13, 11, 7, 3, 2] 5 102102 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22200 : tree data stages [13, 17, 19, 23] [] [5, 3, 2] 1 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22201 : tree data stages [13, 17, 19, 23] [11] [5, 3, 2] 11 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22202 : tree data stages [13, 17, 19, 23] [] [11, 5, 3, 2] 1 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22210 : tree data stages [13, 17, 19, 23] [7] [5, 3, 2] 7 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222110 : tree data stages [17, 19, 23] [11, 7] [5, 3, 2] 77 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222111 : tree data stages [17, 19, 23] [13, 11, 7] [5, 3, 2] 1001 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222112 : tree data stages [17, 19, 23] [11, 7] [13, 5, 3, 2] 77 390 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222120 : tree data stages [17, 19, 23] [7] [11, 5, 3, 2] 7 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222121 : tree data stages [17, 19, 23] [13, 7] [11, 5, 3, 2] 91 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221220 : tree data stages [19, 23] [7] [13, 11, 5, 3, 2] 7 4290 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221221 : tree data stages [19, 23] [17, 7] [13, 11, 5, 3, 2] 119 4290 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221222 : tree data stages [19, 23] [7] [17, 13, 11, 5, 3, 2] 7 72930 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22220 : tree data stages [13, 17, 19, 23] [] [7, 5, 3, 2] 1 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22221 : tree data stages [13, 17, 19, 23] [11] [7, 5, 3, 2] 11 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22222 : tree data stages [13, 17, 19, 23] [] [11, 7, 5, 3, 2] 1 2310 = true := by decide +kernel

theorem case1112 : tree data stages [11, 13, 17, 19, 23] [5, 3, 2] [7] 30 7 = true := 
  branch case11120 case11121 case11122

theorem case111 : tree data stages [7, 11, 13, 17, 19, 23] [5, 3, 2] [] 30 1 = true := 
  branch case1110 case1111 case1112

theorem case1121222 : tree data stages [19, 23] [7, 3, 2] [17, 13, 11, 5] 42 12155 = true := 
  branch case11212220 case11212221 case11212222

theorem case112122 : tree data stages [17, 19, 23] [7, 3, 2] [13, 11, 5] 42 715 = true := 
  branch case1121220 case1121221 case1121222

theorem case11212 : tree data stages [13, 17, 19, 23] [7, 3, 2] [11, 5] 42 55 = true := 
  branch case112120 case112121 case112122

theorem case1121 : tree data stages [11, 13, 17, 19, 23] [7, 3, 2] [5] 42 5 = true := 
  branch case11210 case11211 case11212

theorem case11221 : tree data stages [13, 17, 19, 23] [11, 3, 2] [7, 5] 66 35 = true := 
  branch case112210 case112211 case112212

theorem case1122 : tree data stages [11, 13, 17, 19, 23] [3, 2] [7, 5] 6 35 = true := 
  branch case11220 case11221 case11222

theorem case112 : tree data stages [7, 11, 13, 17, 19, 23] [3, 2] [5] 6 5 = true := 
  branch case1120 case1121 case1122

theorem case11 : tree data stages [5, 7, 11, 13, 17, 19, 23] [3, 2] [] 6 1 = true := 
  branch case110 case111 case112

theorem case120 : tree data stages [7, 11, 13, 17, 19, 23] [2] [3] 2 3 = true := 
  branch case1200 case1201 case1202

theorem case1212 : tree data stages [11, 13, 17, 19, 23] [5, 2] [7, 3] 10 21 = true := 
  branch case12120 case12121 case12122

theorem case121 : tree data stages [7, 11, 13, 17, 19, 23] [5, 2] [3] 10 3 = true := 
  branch case1210 case1211 case1212

theorem case1220 : tree data stages [11, 13, 17, 19, 23] [2] [5, 3] 2 15 = true := 
  branch case12200 case12201 case12202

theorem case1221 : tree data stages [11, 13, 17, 19, 23] [7, 2] [5, 3] 14 15 = true := 
  branch case12210 case12211 case12212

theorem case122 : tree data stages [7, 11, 13, 17, 19, 23] [2] [5, 3] 2 15 = true := 
  branch case1220 case1221 case1222

theorem case12 : tree data stages [5, 7, 11, 13, 17, 19, 23] [2] [3] 2 3 = true := 
  branch case120 case121 case122

theorem case1 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23] [2] [] 2 1 = true := 
  branch case10 case11 case12

theorem case20 : tree data stages [5, 7, 11, 13, 17, 19, 23] [] [2] 1 2 = true := 
  branch case200 case201 case202

theorem case210 : tree data stages [7, 11, 13, 17, 19, 23] [3] [2] 3 2 = true := 
  branch case2100 case2101 case2102

theorem case211122 : tree data stages [17, 19, 23] [7, 5, 3] [13, 11, 2] 105 286 = true := 
  branch case2111220 case2111221 case2111222

theorem case21112 : tree data stages [13, 17, 19, 23] [7, 5, 3] [11, 2] 105 22 = true := 
  branch case211120 case211121 case211122

theorem case2111 : tree data stages [11, 13, 17, 19, 23] [7, 5, 3] [2] 105 2 = true := 
  branch case21110 case21111 case21112

theorem case21121 : tree data stages [13, 17, 19, 23] [11, 5, 3] [7, 2] 165 14 = true := 
  branch case211210 case211211 case211212

theorem case2112 : tree data stages [11, 13, 17, 19, 23] [5, 3] [7, 2] 15 14 = true := 
  branch case21120 case21121 case21122

theorem case211 : tree data stages [7, 11, 13, 17, 19, 23] [5, 3] [2] 15 2 = true := 
  branch case2110 case2111 case2112

theorem case212122 : tree data stages [17, 19, 23] [7, 3] [13, 11, 5, 2] 21 1430 = true := 
  branch case2121220 case2121221 case2121222

theorem case21212 : tree data stages [13, 17, 19, 23] [7, 3] [11, 5, 2] 21 110 = true := 
  branch case212120 case212121 case212122

theorem case2121 : tree data stages [11, 13, 17, 19, 23] [7, 3] [5, 2] 21 10 = true := 
  branch case21210 case21211 case21212

theorem case21221122 : tree data stages [23] [13, 11, 3] [19, 17, 7, 5, 2] 429 22610 = true := 
  branch case212211220 case212211221 case212211222

theorem case2122112 : tree data stages [19, 23] [13, 11, 3] [17, 7, 5, 2] 429 1190 = true := 
  branch case21221120 case21221121 case21221122

theorem case212211 : tree data stages [17, 19, 23] [13, 11, 3] [7, 5, 2] 429 70 = true := 
  branch case2122110 case2122111 case2122112

theorem case21221 : tree data stages [13, 17, 19, 23] [11, 3] [7, 5, 2] 33 70 = true := 
  branch case212210 case212211 case212212

theorem case2122 : tree data stages [11, 13, 17, 19, 23] [3] [7, 5, 2] 3 70 = true := 
  branch case21220 case21221 case21222

theorem case212 : tree data stages [7, 11, 13, 17, 19, 23] [3] [5, 2] 3 10 = true := 
  branch case2120 case2121 case2122

theorem case21 : tree data stages [5, 7, 11, 13, 17, 19, 23] [3] [2] 3 2 = true := 
  branch case210 case211 case212

theorem case2201 : tree data stages [11, 13, 17, 19, 23] [7] [3, 2] 7 6 = true := 
  branch case22010 case22011 case22012

theorem case220 : tree data stages [7, 11, 13, 17, 19, 23] [] [3, 2] 1 6 = true := 
  branch case2200 case2201 case2202

theorem case221112 : tree data stages [17, 19, 23] [11, 7, 5] [13, 3, 2] 385 78 = true := 
  branch case2211120 case2211121 case2211122

theorem case22111 : tree data stages [13, 17, 19, 23] [11, 7, 5] [3, 2] 385 6 = true := 
  branch case221110 case221111 case221112

theorem case221122 : tree data stages [17, 19, 23] [7, 5] [13, 11, 3, 2] 35 858 = true := 
  branch case2211220 case2211221 case2211222

theorem case22112 : tree data stages [13, 17, 19, 23] [7, 5] [11, 3, 2] 35 66 = true := 
  branch case221120 case221121 case221122

theorem case2211 : tree data stages [11, 13, 17, 19, 23] [7, 5] [3, 2] 35 6 = true := 
  branch case22110 case22111 case22112

theorem case2212121 : tree data stages [19, 23] [17, 11, 5] [13, 7, 3, 2] 935 546 = true := 
  branch case22121210 case22121211 case22121212

theorem case221212 : tree data stages [17, 19, 23] [11, 5] [13, 7, 3, 2] 55 546 = true := 
  branch case2212120 case2212121 case2212122

theorem case22121 : tree data stages [13, 17, 19, 23] [11, 5] [7, 3, 2] 55 42 = true := 
  branch case221210 case221211 case221212

theorem case22122212 : tree data stages [23] [17, 5] [19, 13, 11, 7, 3, 2] 85 114114 = true := 
  branch case221222120 case221222121 case221222122

theorem case2212221 : tree data stages [19, 23] [17, 5] [13, 11, 7, 3, 2] 85 6006 = true := 
  branch case22122210 case22122211 case22122212

theorem case221222 : tree data stages [17, 19, 23] [5] [13, 11, 7, 3, 2] 5 6006 = true := 
  branch case2212220 case2212221 case2212222

theorem case22122 : tree data stages [13, 17, 19, 23] [5] [11, 7, 3, 2] 5 462 = true := 
  branch case221220 case221221 case221222

theorem case2212 : tree data stages [11, 13, 17, 19, 23] [5] [7, 3, 2] 5 42 = true := 
  branch case22120 case22121 case22122

theorem case221 : tree data stages [7, 11, 13, 17, 19, 23] [5] [3, 2] 5 6 = true := 
  branch case2210 case2211 case2212

theorem case2220 : tree data stages [11, 13, 17, 19, 23] [] [5, 3, 2] 1 30 = true := 
  branch case22200 case22201 case22202

theorem case22211 : tree data stages [13, 17, 19, 23] [11, 7] [5, 3, 2] 77 30 = true := 
  branch case222110 case222111 case222112

theorem case222122 : tree data stages [17, 19, 23] [7] [13, 11, 5, 3, 2] 7 4290 = true := 
  branch case2221220 case2221221 case2221222

theorem case22212 : tree data stages [13, 17, 19, 23] [7] [11, 5, 3, 2] 7 330 = true := 
  branch case222120 case222121 case222122

theorem case2221 : tree data stages [11, 13, 17, 19, 23] [7] [5, 3, 2] 7 30 = true := 
  branch case22210 case22211 case22212

theorem case2222 : tree data stages [11, 13, 17, 19, 23] [] [7, 5, 3, 2] 1 210 = true := 
  branch case22220 case22221 case22222

theorem case222 : tree data stages [7, 11, 13, 17, 19, 23] [] [5, 3, 2] 1 30 = true := 
  branch case2220 case2221 case2222

theorem case22 : tree data stages [5, 7, 11, 13, 17, 19, 23] [] [3, 2] 1 6 = true := 
  branch case220 case221 case222

theorem case2 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23] [] [2] 1 2 = true := 
  branch case20 case21 case22

theorem exhaustive : tree data stages [2, 3, 5, 7, 11, 13, 17, 19, 23] [] [] 1 1 = true := 
  branch case0 case1 case2

end TwentyThree

namespace TwentyThree
open SmoothGap

theorem no_congruence {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 24)
    (hy : y ∈ Nat.smoothNumbers 24) :
    ¬ x ≡ y + 2516509 [MOD data.base] :=
  universal (by decide +kernel) (by decide +kernel) full allowed certified exhaustive hx hy

theorem no_difference {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 24)
    (hy : y ∈ Nat.smoothNumbers 24) : x ≠ y + 2516509 := by
  intro h
  exact no_congruence hx hy (by rw [h])

end TwentyThree

open TwentyThree SmoothGap in
theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1.H1 := by
  intro A B hA hB _ _
  have hm : 1 < data.base := by decide +kernel
  obtain ⟨initials, mult, sep⟩ :=
    witness (n := 24) (gap := 2516509) hm (by decide) no_congruence
  exact ⟨data.base, allStates data.base 24, allStates data.base 24, hm, initials A hA,
    initials B hB, fun r hr p hp => mult r hr p (hA hp),
    fun r hr p hp => mult r hr p (hB hp), sep⟩
