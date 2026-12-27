import OMAReductions.R_oeis_a308247_R1_H3_R1

-- Step oeis-a308247.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a308247.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ A B : Finset ℕ, A ⊆ (20 : ℕ).primesBelow → B ⊆ (20 : ℕ).primesBelow →     A.Nonempty → Disjoint A B →     ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧       (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧       (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧       (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧       ∀ r ∈ Y, (r + 681179) % m ∉ X

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the statement, @jeremymccartycollective-ai for this reduction
-- Credit: @evelyn-pearce3 for the original computational solution, the residue
-- sieve and the formal reduction from the smooth-number problem
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in the seventh case
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean (via LTS Wiki)

/-!
# A single modular obstruction for all differences of 19-smooth numbers

For D = 681179, the residues of the positive 19-smooth numbers are
disjoint from their translate by D modulo Nineteen.data.base. Thus in
the requested statement we can use the same modulus and the same set
on both sides, independently of the supports. The nonexistence result
does not require an upper bound on either operand.

* A common support prime would divide D. The ternary tree covers all
  6561 assignments of the eight primes, including empty supports.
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
    let w := p ^ k
    if m = 3 then s ++ (s.map (w * ·) ++ s.map (w*w * ·)) else s ++ s.map (w * ·)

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
      · exact Or.inr (Or.inl ⟨_, ih, by rw [e, pow_one]⟩)
      · exact Or.inr (Or.inr ⟨_, ih, by rw [e, pow_two]⟩)
    · rcases (show f p % m = 0 ∨ f p % m = 1 by omega) with e | e
      · exact Or.inl (by simpa only [e, pow_zero, one_mul] using ih)
      · exact Or.inr ⟨_, ih, by rw [e, pow_one]⟩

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

def Rule.key (r : Rule) (u : ℕ) : ℕ := ((u % r.q) ^ r.h % r.q) % r.s

def Rule.hit (r : Rule) (u v : ℕ) : Bool :=
  Nat.beq ((r.bits >>> (r.key u * r.s + r.key v)) % 2) 1

def Rule.OK (d : Data) (k : ℕ) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ Stable d r.q (k*r.h) ∧
    (List.range r.q).all (fun z => r.hit (z+d.gap) z) = true

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {r : Rule}

theorem Rule.key_eq {u v : ℕ} (h : u ^ r.h ≡ v ^ r.h [MOD r.q]) :
    r.key u = r.key v := by
  unfold key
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
  tests.filter (fun r => Nat.beq (b % r.q) 0)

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

def Stage.OK (d : Data) (k : ℕ) (s : Stage) : Prop :=
  (s.m = 2 ∨ s.m = 3) ∧ s.main ∣ d.base ∧ s.special ∣ d.base ∧
  d.gap % s.special ≠ 0 ∧ Stable d s.main (k*s.m) ∧
  Special d s.special (k*s.m) s.prime ∧
  (∀ r ∈ s.single, Rule.OK d (k*s.m) r) ∧ (∀ r ∈ s.pair, Rule.OK d (k*s.m) r)

def valid (d : Data) : ℕ → List Stage → Prop
  | _, [] => True
  | k, s::ss => Stage.OK d k s ∧ valid d (k*s.m) ss

def compatible (d : Data) (s : Stage) (a b : ℕ) : Bool :=
  Nat.beq (a % s.main) ((b + d.gap) % s.main) &&
  (Nat.beq (a % s.special) ((b + d.gap) % s.special) ||
    (Nat.beq (a % s.prime) 0 && Nat.beq ((b+d.gap) % s.special) 0) ||
    (Nat.beq (b % s.prime) 0 && Nat.beq (a % s.special) (d.gap % s.special))) &&
  s.pair.all (fun r => r.hit a b)

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {s : Stage}

theorem compatible_of (hs : Stage.OK d k s) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a (k*s.m) x) (hy : Fits d vs b (k*s.m) y) :
    compatible d s a b = true := by
  obtain ⟨_, hm, hp, hn, hr, ht, _, hpair⟩ := hs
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

def lifts (s : Stage) (left : Bool) (us : List ℕ) (a b k : ℕ) : List ℕ :=
  ((factors k s.m us).map (a * ·)).filter fun z => testOne left b z s.single

/-- True means every lift was eliminated at some stage. -/
def search (d : Data) (us vs : List ℕ) : List Stage → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | s::ss, k, a, b =>
    checkAll (Nat.ble us.length vs.length) (lifts s true us a b k) (lifts s false vs b a k)
      (fun u v => !(compatible d s u v) || search d us vs ss (k*s.m) u v)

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
    have hl : a*z ∈ lifts s true us a b k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hz, rfl⟩, hsx⟩
    have hr : b*w ∈ lifts s false vs b a k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hw, rfl⟩, hsy⟩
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
    (tree d ss ps (p::us) vs (a*p) b && tree d ss ps us (p::vs) a (b*p))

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
  rw [tree, skip, left, right]
  rfl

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

namespace Nineteen
open SmoothGap

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19], 681179,
  307776481597170974154641169600958902002571058248301900980454080⟩

def test2 : Stage := ⟨2, 6, 8, 2,
  [⟨3, 1, 3, 0x62⟩,
   ⟨5, 2, 5, 0x1200222⟩,
   ⟨7, 3, 4, 0x674⟩,
   ⟨11, 5, 4, 0x674⟩,
   ⟨13, 6, 5, 0x1cc4⟩,
   ⟨17, 8, 6, 0x13000490⟩,
   ⟨19, 9, 4, 0x762⟩],
  [⟨5, 2, 5, 0x1200222⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test2_ok : Stage.OK data 1 test2 := by
  unfold Stage.OK Special Rule.OK Stable
  decide +kernel

def test6 : Stage := ⟨3, 7, 9, 3,
  [⟨7, 1, 7, 0x404040406020⟩,
   ⟨13, 2, 13, 0x201000004a02000000000000006000050000811000⟩,
   ⟨19, 3, 13, 0x9010c100000000a281000012400000000003004080⟩],
  [⟨13, 2, 13, 0x201000004a02000000000000006000050000811000⟩,
   ⟨19, 3, 13, 0x9010c100000000a281000012400000000003004080⟩,
   ⟨31, 5, 9, 0xcad17839000340025608⟩,
   ⟨37, 6, 14, 0x640ad00d409c010003902000000000000000000000a408400⟩,
   ⟨43, 7, 8, 0xf4f4b67600c2f104⟩,
   ⟨73, 12, 10, 0x8d93700000cdb3400332c9900⟩,
   ⟨61, 10, 9, 0xdcbc7e1f1f8fc40⟩,
   ⟨109, 18, 10, 0x17a0013a5e9785e8005ac02⟩,
   ⟨67, 11, 16, 0x606660260000000000000000000000006067606600000000606660662000⟩,
   ⟨79, 13, 10, 0x17b0017a5e97a5e8001e802⟩,
   ⟨97, 16, 11, 0xcf39c7380000039c738e7100⟩,
   ⟨139, 23, 10, 0x1cc739ce00000739ce73d00⟩,
   ⟨157, 26, 10, 0x7e1f86f1f87e1f810⟩,
   ⟨223, 37, 15, 0x161a00005868b05000000000000000161b2c340000b0d0200⟩,
   ⟨277, 46, 14, 0x4f2000000013c84b313c84f2000000013c8040⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test6_ok : Stage.OK data 2 test6 := by
  unfold Stage.OK Special Rule.OK Stable
  decide +kernel

def test12 : Stage := ⟨2, 65, 16, 2,
  [⟨13, 1, 13, 0x80020008002000800200080030004001000400100⟩,
   ⟨5, 1, 5, 0x182082⟩,
   ⟨17, 4, 7, 0x158043011aa10⟩],
  [⟨37, 3, 24, 0x18400000000000000000000000000000000000000000000000000040a000000801100004004800820000000001088001440004120004082000000800840000409000062000800⟩,
   ⟨61, 5, 22, 0x1b2000000000000010c8200000210c10000000020c800114800000010062444080000000000090024a50003000000520081403000000081a00800800⟩,
   ⟨73, 6, 17, 0x400e05e204302420e000010e60aa2466803280000000000860e6a0a24068242c2000⟩,
   ⟨97, 8, 33, 0x1890000288082001c0041804c000000000000000008403048000000000000000001c00600380000000000000000000000000000000000000000032400046092041200000000000000000000000000000000000000000000401001600000000000000000480600380000000000000000382001200c1040110c082048000000200⟩,
   ⟨109, 9, 24, 0x511312709320601132000000000000619030731300339030000000000000028202000000000000528030530310000000000000238320218122000000000000738001001000⟩,
   ⟨157, 13, 20, 0x7b6186b6000000b3861878700000127b61b6b20b5b61a7a6000001a3100b7900000013734195a400020⟩,
   ⟨181, 15, 32, 0x1340b30809401200000000000000000000000000000000000000000c1b4034001940b6000000000c0b40a6040b40b600000000041300b40000000000000000000000000000000000000000000000000c1a0036000000000c1200b6041b40b20000000008124036041b408604000000⟩,
   ⟨193, 16, 29, 0x1ae44002a7a200129d0008a9e800440000000d7a00117bc0008bda08004ef4402000000007a51000000000000000000000000060d100880000000000000000000000000000000000000000000000000000000000da080060000000000000000000003dc080440000020⟩,
   ⟨17, 4, 7, 0x158043011aa10⟩,
   ⟨229, 19, 16, 0xdcdcce5a000094945eded4de9e5f0000ccde5ade0000dc8ede5edcd6decc1000⟩,
   ⟨241, 20, 26, 0x89e0528000000000000000000089a45600000000000002228151896454a03915a89e4568000000000000023915a0000000000000000000227901a000000227901a000000027914a886456800000080e4568040000⟩,
   ⟨277, 23, 37, 0x680591830340248c188000000000d00b21062000000000000000000000000000000000000000000000000000000000000000000000000002805918310000000001a016440c4c00b230620000000000000000001a014460c40000000000000000000000000001a01642086d00b2106200000000000000000000000000000000000000000000002402c8c189a006420040000000000000000000000000001a016060c4000000020⟩,
   ⟨313, 26, 30, 0x8c31484800000000000000000000008c314cca30c53320000000000000000000000000000008c314cca30c53320000000000000000000000230c01230000000230c13300000000000000008c3044c830c52320000000000000000c314cca30c13220000000000000008c310cc80004000⟩,
   ⟨337, 28, 25, 0x28650ca4b2c68000000d2cb1a0000000000000a5963400000069658d34b2c6800000000000069618d0000001a5923452cb1a0000000000000000000d2cb1a69658d0000000a59634800000⟩,
   ⟨29, 7, 10, 0x18661c00000000010661804⟩,
   ⟨41, 10, 6, 0xf79e790⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test12_ok : Stage.OK data 6 test12 := by
  unfold Stage.OK Special Rule.OK Stable
  decide +kernel

def test24 : Stage := ⟨2, 1, 32, 2,
  [⟨17, 2, 10, 0x8200600030108488410148004⟩],
  [⟨73, 3, 68, 0x4011000000000000000000000000000300080000000010001000001008000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000008000000000000000000000000000000000000000000000000000000000001020000080000000001000000000000a000000000000000000800800000000020000000000000000000000000000000000000000000000022000800000000000000000000000000000000003000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000400000000000000000000000000000000000048000000000000002000000000000000000000000000000000000000000040200004000000000000000000000000000102000200000000000400480000000000000000000000000000000000000000000000000000000000000002000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000100020000000080040000008000000800400000010000040000002008000000000000000000000000000000000000000840000040000000002000000000410100000000084000000010000000000001420000000000000000⟩,
   ⟨97, 4, 68, 0x1000c0001000000000000000000020400010008000000604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000002800000000000000000000000000000000000000000000000000000000000000000101002020000000000000000000000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000001010006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000002010000000000002001002100000000000000000000000000800002202000000000000000000000000000000000000000000000000000000000000000000000000408000001008000000000000000000000000000000000000004000100000200200000000000500030140400000000020001000000000101008000000000000000000000040808010000000000000000000000000000000000000000000000000000000000000000101040000200000000000000000000000000000000000000000020280001000000000000000000000000000000000000000000000000000000004000a00000200000000000000000000000000001040006000000880000000080000008800010000801000000080100200000000000000000000000000000000000000000400020201000000000800000000000⟩,
   ⟨17, 2, 10, 0x8200600030108488410148004⟩,
   ⟨193, 8, 52, 0x1200000a9a0000000000000000000000000000001762001000000000000000000000000000000001602110120000000000000000000000000000005620000b000000000000000000000000000000000000000020001002008180000000000000001042000112020001240100200491242001000000000000000004901102000880490600000280040004220130200000000000000400202000a80041011600110000000000000000000000000000000000000000004810500002820000000000000000000000000000000000000000000000000000008020000080900000000000000000000000000000000000000000805120008222001004011030000000000000020000342001200400412000300201006420001000000000000000010600001a1820910000008a020010400100220000000000000208001020100a0000000010000⟩,
   ⟨241, 10, 38, 0x510014c088442819004401054180000000000000000000284040d0a200000000031004009640008a20204000000000000000000300060c3140081050948000000000000000000094629080440918422000000000004081050890000000000000000000080268085004900021da90608088000000000039000013244101870800000000000801820634b0440011240480810b08842018292250022445800601827000000000000444891208408020b80020000000⟩,
   ⟨313, 13, 66, 0xa114a00404480000000000000000000000000000000000000000000000000000002010c044040c804800000000000000008000040080c0c01c800000000000000000000000000000000028440003011220400000000000000000008051013031000120000000000000000000000000000000000000000000000000001001012221100320000000000000000221410011000100700000000000000000000000000000000008850000440000004a01010802230200220240400088044000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008411812211100000000000000000000000000000000000008050000440848810809453010011100200000000000000000000000000000000008a0140000880c810000000000000000000000000000000000000000000000000000a51080008808808221000003231100200000000000000000000000000000000000000000000000000200011001231020600000000000000000000000000000000000a110c0088804004a290018010200206000000000000000000000000000000000088104c000000c8048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520020000202088500804c800880000044181101020000000000000000000000000000000000000080102040804881880000000000000040⟩,
   ⟨337, 14, 89, 0x40020044200200280084050000000000000000000000000221000000200208000120000000000000000000000000a84002082c008200001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002805280800040080000082000000000000000000000022044202104000001042020000000000000000000000028140800400400c040080800000000000000000000000000000000000000000000000201100020000000211140000000000000000000000140a9000008080400080410000000000000000000000000000000000000000000000000000000000000000000400010440002c0280080410000000000000000000000000000000000000000000000000000000000000000000400a00400000c06800800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220140001001402010400080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804280001048000410080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220440201040002000420280000000000000000000000280008884000804000088a040000440080c0200000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008840420020028000445200040220000603410400200000000000000000000000a8000088000000c00008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a01400010400010000222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080042888410400400000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040029000000280482000000000000000000000000000000000000000000000000000000000000000000000000000814400080c0482080400000000000000000000000000000000000000000000000000000000000000000000500290040002c0602000000000000000000000000000110205100800a01000200002000000000000000000000⟩,
   ⟨41, 5, 15, 0x14408000120a00015018285c6040000000000000002a0910201870004⟩,
   ⟨89, 11, 14, 0xd94961200022d29348000c34f65200036d00000000db09000⟩,
   ⟨113, 14, 12, 0x35e000b4eb5e000b5e00094bb56b4eb5e010⟩,
   ⟨137, 17, 22, 0x2a5408000002a4448000002a544800000000000a9512000000a95020000002951200000000000000000a95130000000000022500800002⟩,
   ⟨257, 32, 13, 0x1ada96d00035b4000d6d6b68001ad8d6d0003596002⟩,
   ⟨233, 29, 14, 0xf4cbd32f4cbd320003d320000000f4cfd120000000f4c8010⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test24_ok : Stage.OK data 12 test24 := by
  unfold Stage.OK Special Rule.OK Stable
  decide +kernel

def test48 : Stage := ⟨2, 17, 64, 2,
  [⟨17, 1, 17, 0x40001000040001000040001000040001000040001000060000800020000800020000800⟩],
  [⟨97, 2, 97, 0x10000800000000000000100000000000008010000010000000000000000000000000200000000000000040000000000000000000000000000000000100000000000800000000000000000000000000000000000000000402000000000000000020000000000004000000000000000000000000000000000000800000000001000000000000400000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000800000000000000000000000000000000000000008000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000008000000000000000000000000000000000000000000002040000000004004000000000000000000000000000000000000010000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000004000000000000000008000200000000000200000000000000000000800000000000000000000000000000000008000000200000000100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000120000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000c000000000000000000000000000000000800002000000000000000000800000200000000000000000000000000000000000000000000000000000100000002000000000000000000000000000200000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080040000000000000000000100002000000000000000000000000000000000000000004000000000800000000000000000000000000000101000000000000000000000400040000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000400000000000000000000000000000000000010000002000000000000020000000000000100000000000000000000000000000000000000100000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200000000000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040080000000000000000008000000040000000000000000000000000000000000000400000000000008000088000000000000000000000000000000000000000000000000008000000000000000000400000000000000000000000000000080000000000000000400000000010000000000200000050000000000000000000000400100000000000000000000002000000000000000000000⟩,
   ⟨193, 4, 152, 0x800000000000000000000001080000000020000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000010004000000000000000000000000000000000000000000000000000000000000100000000000008000002800000000000000001000000000000080000000000090400000000000000000000000010100000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000020000000000040000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000100000040080000000000000000000000000200100020100000000000000000001000004000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000100000400000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001000000000000000000042000000003000000000000000200000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001800100000000200010000000000008000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000300080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000200000000001000000020000000000000000001000000000000002002008000042000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800005200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000040000000000020080000040000000000000000008000010000001040800000000000000000000001000010000000000000000000000000000000000000000000000000000000100000000000000000000820100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000500000400000000000000000000000000000000000000000000000000000000000000000000000000000000080080000000000000001000000001000000000000000000000000000000000000000000000000400000000000000000000000805000000000000020000000000000000000000000001000100000400000000000000000000080100000020000000000000000000000000000000000000000000000000200000000000080000400200000000000000000000000000000000000000000000000000000000000000000008020050000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000020000000000008000000000002000000000000000000200000000101000000002002000000000000002000000000400000000200000000000000000000000000000000000000000004000001000000000000800000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000200000000400000000010000000000000000002000000000000000000920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000200000200000000000000000000000000000000000000000008408000000000000000000000800000000000000020000000000000000800400000001000000000400000000002000000000400000000020000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000028000000000000000000000000000000000000000000000100000000000000020000000000000010000200000000000000000000000000000000000000400000000000000000000000000010100010000100000000000000000000000200000030000000040800000000000000008004000000000000000000000000000000000000000000000000000000000000000000000000000000000010008200000000000000000000000000002000000000⟩,
   ⟨241, 5, 183, 0x4400000000000000208200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000100000000000000008000000000000000800010000000000000000000800000800004080000000000000001000000000000000000000080040040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000800000000002000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800800040000000c0002000000000000001020000000000000000001000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400040000040002000000000000000000000000000000000000000000000000000400000000000000000000020000000000004010000002000000000000000000000000000000000000000000000000000000000000080000000000000041000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000100000000000000280000008000000000000000080000000000000000040000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000100000020020000000000000000000000000000000000000000000000001000000000000000000000000000000020000000404020000000000000000000000000000000000000000000000080000000000000000000000000001000000020020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000008000000000000100000000800000000100000000000000008000000000008200000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000010300100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000420000044002000000000000100000000000000008000100000400000000000000000080004000000000000000800000000800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000100000000000000020000000000080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000040000000280000000000000000000100000000000000000100000010000110000000000000000000000000000000000000000000000000000000000000000000000800000000000001004200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000040000500100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000400000000000000000000101000000100420000000000000000000002002000000000000000002000000000000000000000000400000008000200004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000000048000008000000000000000000011000000000000000000000004000400400000000000000000000000000000000000000000000000200000000000000000000000010000000140004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000080000000000000044000000400000000000000000000000000000000000000000000000000000000000000000040800000000000000000004000000180000000000000000000000000000000000000000000000000000000000001000000000000020000000000080012000000000000000000000000000000000000000000000000000004000010000000000000000000002000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000800000400000000000104000000000000000000000000000000000000000000000000100000000000000020000000000021040000000000000000000000000000000000000000000020118000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000010000100008000400000420000000000000000000000000002000001020000000008008000000000000000000000000040000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000002000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000100000000000000021000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000100004004080000000000000000000000000000000000000000000000000000008000000000000000000000000001001200000000100001001000000000000000000000000000000000484000000000000000001000000000000000000000000000000⟩,
   ⟨337, 7, 131, 0x100010000003000000010100000000010200002100002000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008100000100000480000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000100000001000100010030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000002000800000804060000000020000008100404000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000002000000004200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000012000000010000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000002000220000000000200000000800000000020000000018800010004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400002020000002001000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000100000310000000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081000000010008201000000000002001000000000000010000102000000044000000000000000000000000000000000000000000000000000000000000000000000000000000000501080001001000020011000000000020000000004002040403000002000020000000000020000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000400000000100002000004001000400000000000000000000000000000000000000000008000010011000240004000000000000010000000c00008001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008040000020100050000100010000000000080000040105000000008020000080000008085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008008001040000000010000100000000000000000000a021004000000030000000000000000000000000000000000000000000000000000000000000000000008000020000004000000400000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400148000110040000000000000000000000000000000000000000000000088000040060000040400000000000000000000000000000000000010000004000200200000002000000010000080000000000408000200004002040000000000000000000000000000000000000000000800880020800000000800210010001080000000000014200000000000000000000000000000000000000000000000000000400020000010028400080000001080000000008010000240000000000000000000000000000000000000000000000020002004000040014040000000000000000000000000000000000000000800000000000080001000010101080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000100002000000020c100000000000000000000000000000000000000000000000000000000000000000000000000000080004001000008400000208000040000000030000020500000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040000001001010000020000110000800000000000000000284000840000000000200000200000000000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000800400100008000000000000100000000000880000000600000101000000000000000000000000000000000000000002000004080000020004400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000c20400000000001000080000000000004001100080000a000000100100000000000020040080100002000000000000000000000000000008000⟩,
   ⟨113, 7, 45, 0x50004540000000000000001000450000a0000000000005000404002800000000000000000000000000000000000000000000080000084094000000000000a000029000400000000000000000000000000000000000000000000000811440100000000000005020540000000000000000040200500120000000000000020011200a8000000000000021400800a000000000004008500000880000000000000000000000881002000000000000000000000000000000000000000000000000000000000000000000000000000a0050000b000000000000000000000002102220000400000000000805008240000000000000022000a01020400000008000⟩,
   ⟨257, 16, 22, 0x7d16d2f6826cd96d3368a6f126d3c6d94000003f481274b4d0000005da65292514000002b2d14bc208800000f8825ab6d24000003f2d3051028c00002⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test48_ok : Stage.OK data 24 test48 := by
  unfold Stage.OK Special Rule.OK Stable
  decide +kernel

def stages : List Stage := [test2, test6, test12, test24, test48]

theorem certified : valid data 1 stages :=
  ⟨test2_ok, test6_ok, test12_ok, test24_ok, test48_ok, trivial⟩

theorem full : data.ps.toFinset = Nat.primesBelow 20 := by decide +kernel

theorem allowed : ∀ p ∈ data.ps, p ∣ data.base ∧ ¬p ∣ data.gap := by decide +kernel

end Nineteen

namespace Nineteen
open SmoothGap

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case0 : tree data stages [3, 5, 7, 11, 13, 17, 19] [] [] 1 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case100 : tree data stages [7, 11, 13, 17, 19] [2] [] 2 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case101 : tree data stages [7, 11, 13, 17, 19] [5, 2] [] 10 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case102 : tree data stages [7, 11, 13, 17, 19] [2] [5] 2 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1100 : tree data stages [11, 13, 17, 19] [3, 2] [] 6 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1101 : tree data stages [11, 13, 17, 19] [7, 3, 2] [] 42 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1102 : tree data stages [11, 13, 17, 19] [3, 2] [7] 6 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1110 : tree data stages [11, 13, 17, 19] [5, 3, 2] [] 30 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1111 : tree data stages [11, 13, 17, 19] [7, 5, 3, 2] [] 210 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11120 : tree data stages [13, 17, 19] [5, 3, 2] [7] 30 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11121 : tree data stages [13, 17, 19] [11, 5, 3, 2] [7] 330 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11122 : tree data stages [13, 17, 19] [5, 3, 2] [11, 7] 30 77 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1120 : tree data stages [11, 13, 17, 19] [3, 2] [5] 6 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11210 : tree data stages [13, 17, 19] [7, 3, 2] [5] 42 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11211 : tree data stages [13, 17, 19] [11, 7, 3, 2] [5] 462 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11212 : tree data stages [13, 17, 19] [7, 3, 2] [11, 5] 42 55 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11220 : tree data stages [13, 17, 19] [3, 2] [7, 5] 6 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112210 : tree data stages [17, 19] [11, 3, 2] [7, 5] 66 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112211 : tree data stages [17, 19] [13, 11, 3, 2] [7, 5] 858 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112212 : tree data stages [17, 19] [11, 3, 2] [13, 7, 5] 66 455 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11222 : tree data stages [13, 17, 19] [3, 2] [11, 7, 5] 6 385 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1200 : tree data stages [11, 13, 17, 19] [2] [3] 2 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1201 : tree data stages [11, 13, 17, 19] [7, 2] [3] 14 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1202 : tree data stages [11, 13, 17, 19] [2] [7, 3] 2 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1210 : tree data stages [11, 13, 17, 19] [5, 2] [3] 10 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1211 : tree data stages [11, 13, 17, 19] [7, 5, 2] [3] 70 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12120 : tree data stages [13, 17, 19] [5, 2] [7, 3] 10 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121210 : tree data stages [17, 19] [11, 5, 2] [7, 3] 110 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121211 : tree data stages [17, 19] [13, 11, 5, 2] [7, 3] 1430 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121212 : tree data stages [17, 19] [11, 5, 2] [13, 7, 3] 110 273 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12122 : tree data stages [13, 17, 19] [5, 2] [11, 7, 3] 10 231 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1220 : tree data stages [11, 13, 17, 19] [2] [5, 3] 2 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12210 : tree data stages [13, 17, 19] [7, 2] [5, 3] 14 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12211 : tree data stages [13, 17, 19] [11, 7, 2] [5, 3] 154 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122120 : tree data stages [17, 19] [7, 2] [11, 5, 3] 14 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221210 : tree data stages [19] [13, 7, 2] [11, 5, 3] 182 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221211 : tree data stages [19] [17, 13, 7, 2] [11, 5, 3] 3094 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221212 : tree data stages [19] [13, 7, 2] [17, 11, 5, 3] 182 2805 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122122 : tree data stages [17, 19] [7, 2] [13, 11, 5, 3] 14 2145 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12220 : tree data stages [13, 17, 19] [2] [7, 5, 3] 2 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122210 : tree data stages [17, 19] [11, 2] [7, 5, 3] 22 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122211 : tree data stages [17, 19] [13, 11, 2] [7, 5, 3] 286 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122212 : tree data stages [17, 19] [11, 2] [13, 7, 5, 3] 22 1365 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12222 : tree data stages [13, 17, 19] [2] [11, 7, 5, 3] 2 1155 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case20 : tree data stages [5, 7, 11, 13, 17, 19] [] [2] 1 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2100 : tree data stages [11, 13, 17, 19] [3] [2] 3 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2101 : tree data stages [11, 13, 17, 19] [7, 3] [2] 21 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2102 : tree data stages [11, 13, 17, 19] [3] [7, 2] 3 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2110 : tree data stages [11, 13, 17, 19] [5, 3] [2] 15 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21110 : tree data stages [13, 17, 19] [7, 5, 3] [2] 105 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211110 : tree data stages [17, 19] [11, 7, 5, 3] [2] 1155 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21111100 : tree data stages [] [13, 11, 7, 5, 3] [2] 15015 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21111101 : tree data stages [] [19, 13, 11, 7, 5, 3] [2] 285285 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21111102 : tree data stages [] [13, 11, 7, 5, 3] [19, 2] 15015 38 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2111111 : tree data stages [19] [17, 13, 11, 7, 5, 3] [2] 255255 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2111112 : tree data stages [19] [13, 11, 7, 5, 3] [17, 2] 15015 34 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211112 : tree data stages [17, 19] [11, 7, 5, 3] [13, 2] 1155 26 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211120 : tree data stages [17, 19] [7, 5, 3] [11, 2] 105 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211121 : tree data stages [17, 19] [13, 7, 5, 3] [11, 2] 1365 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211122 : tree data stages [17, 19] [7, 5, 3] [13, 11, 2] 105 286 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21120 : tree data stages [13, 17, 19] [5, 3] [7, 2] 15 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21121 : tree data stages [13, 17, 19] [11, 5, 3] [7, 2] 165 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21122 : tree data stages [13, 17, 19] [5, 3] [11, 7, 2] 15 154 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2120 : tree data stages [11, 13, 17, 19] [3] [5, 2] 3 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21210 : tree data stages [13, 17, 19] [7, 3] [5, 2] 21 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21211 : tree data stages [13, 17, 19] [11, 7, 3] [5, 2] 231 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21212 : tree data stages [13, 17, 19] [7, 3] [11, 5, 2] 21 110 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21220 : tree data stages [13, 17, 19] [3] [7, 5, 2] 3 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212210 : tree data stages [17, 19] [11, 3] [7, 5, 2] 33 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212211 : tree data stages [17, 19] [13, 11, 3] [7, 5, 2] 429 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212212 : tree data stages [17, 19] [11, 3] [13, 7, 5, 2] 33 910 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21222 : tree data stages [13, 17, 19] [3] [11, 7, 5, 2] 3 770 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2200 : tree data stages [11, 13, 17, 19] [] [3, 2] 1 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2201 : tree data stages [11, 13, 17, 19] [7] [3, 2] 7 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2202 : tree data stages [11, 13, 17, 19] [] [7, 3, 2] 1 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22100 : tree data stages [13, 17, 19] [5] [3, 2] 5 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22101 : tree data stages [13, 17, 19] [11, 5] [3, 2] 55 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22102 : tree data stages [13, 17, 19] [5] [11, 3, 2] 5 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22110 : tree data stages [13, 17, 19] [7, 5] [3, 2] 35 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221110 : tree data stages [17, 19] [11, 7, 5] [3, 2] 385 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211110 : tree data stages [19] [13, 11, 7, 5] [3, 2] 5005 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211111 : tree data stages [19] [17, 13, 11, 7, 5] [3, 2] 85085 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2211112 : tree data stages [19] [13, 11, 7, 5] [17, 3, 2] 5005 102 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221112 : tree data stages [17, 19] [11, 7, 5] [13, 3, 2] 385 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221120 : tree data stages [17, 19] [7, 5] [11, 3, 2] 35 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221121 : tree data stages [17, 19] [13, 7, 5] [11, 3, 2] 455 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221122 : tree data stages [17, 19] [7, 5] [13, 11, 3, 2] 35 858 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22120 : tree data stages [13, 17, 19] [5] [7, 3, 2] 5 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221210 : tree data stages [17, 19] [11, 5] [7, 3, 2] 55 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212110 : tree data stages [19] [13, 11, 5] [7, 3, 2] 715 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212111 : tree data stages [19] [17, 13, 11, 5] [7, 3, 2] 12155 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212112 : tree data stages [19] [13, 11, 5] [17, 7, 3, 2] 715 714 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212120 : tree data stages [19] [11, 5] [13, 7, 3, 2] 55 546 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212121 : tree data stages [19] [17, 11, 5] [13, 7, 3, 2] 935 546 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2212122 : tree data stages [19] [11, 5] [17, 13, 7, 3, 2] 55 9282 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22122 : tree data stages [13, 17, 19] [5] [11, 7, 3, 2] 5 462 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2220 : tree data stages [11, 13, 17, 19] [] [5, 3, 2] 1 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22210 : tree data stages [13, 17, 19] [7] [5, 3, 2] 7 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222110 : tree data stages [17, 19] [11, 7] [5, 3, 2] 77 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221110 : tree data stages [19] [13, 11, 7] [5, 3, 2] 1001 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221111 : tree data stages [19] [17, 13, 11, 7] [5, 3, 2] 17017 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221112 : tree data stages [19] [13, 11, 7] [17, 5, 3, 2] 1001 510 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222112 : tree data stages [17, 19] [11, 7] [13, 5, 3, 2] 77 390 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22212 : tree data stages [13, 17, 19] [7] [11, 5, 3, 2] 7 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22220 : tree data stages [13, 17, 19] [] [7, 5, 3, 2] 1 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222210 : tree data stages [17, 19] [11] [7, 5, 3, 2] 11 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222211 : tree data stages [17, 19] [13, 11] [7, 5, 3, 2] 143 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222212 : tree data stages [17, 19] [11] [13, 7, 5, 3, 2] 11 2730 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22222 : tree data stages [13, 17, 19] [] [11, 7, 5, 3, 2] 1 2310 = true := by decide +kernel

theorem case10 : tree data stages [5, 7, 11, 13, 17, 19] [2] [] 2 1 = true := 
  branch case100 case101 case102

theorem case110 : tree data stages [7, 11, 13, 17, 19] [3, 2] [] 6 1 = true := 
  branch case1100 case1101 case1102

theorem case1112 : tree data stages [11, 13, 17, 19] [5, 3, 2] [7] 30 7 = true := 
  branch case11120 case11121 case11122

theorem case111 : tree data stages [7, 11, 13, 17, 19] [5, 3, 2] [] 30 1 = true := 
  branch case1110 case1111 case1112

theorem case1121 : tree data stages [11, 13, 17, 19] [7, 3, 2] [5] 42 5 = true := 
  branch case11210 case11211 case11212

theorem case11221 : tree data stages [13, 17, 19] [11, 3, 2] [7, 5] 66 35 = true := 
  branch case112210 case112211 case112212

theorem case1122 : tree data stages [11, 13, 17, 19] [3, 2] [7, 5] 6 35 = true := 
  branch case11220 case11221 case11222

theorem case112 : tree data stages [7, 11, 13, 17, 19] [3, 2] [5] 6 5 = true := 
  branch case1120 case1121 case1122

theorem case11 : tree data stages [5, 7, 11, 13, 17, 19] [3, 2] [] 6 1 = true := 
  branch case110 case111 case112

theorem case120 : tree data stages [7, 11, 13, 17, 19] [2] [3] 2 3 = true := 
  branch case1200 case1201 case1202

theorem case12121 : tree data stages [13, 17, 19] [11, 5, 2] [7, 3] 110 21 = true := 
  branch case121210 case121211 case121212

theorem case1212 : tree data stages [11, 13, 17, 19] [5, 2] [7, 3] 10 21 = true := 
  branch case12120 case12121 case12122

theorem case121 : tree data stages [7, 11, 13, 17, 19] [5, 2] [3] 10 3 = true := 
  branch case1210 case1211 case1212

theorem case122121 : tree data stages [17, 19] [13, 7, 2] [11, 5, 3] 182 165 = true := 
  branch case1221210 case1221211 case1221212

theorem case12212 : tree data stages [13, 17, 19] [7, 2] [11, 5, 3] 14 165 = true := 
  branch case122120 case122121 case122122

theorem case1221 : tree data stages [11, 13, 17, 19] [7, 2] [5, 3] 14 15 = true := 
  branch case12210 case12211 case12212

theorem case12221 : tree data stages [13, 17, 19] [11, 2] [7, 5, 3] 22 105 = true := 
  branch case122210 case122211 case122212

theorem case1222 : tree data stages [11, 13, 17, 19] [2] [7, 5, 3] 2 105 = true := 
  branch case12220 case12221 case12222

theorem case122 : tree data stages [7, 11, 13, 17, 19] [2] [5, 3] 2 15 = true := 
  branch case1220 case1221 case1222

theorem case12 : tree data stages [5, 7, 11, 13, 17, 19] [2] [3] 2 3 = true := 
  branch case120 case121 case122

theorem case1 : tree data stages [3, 5, 7, 11, 13, 17, 19] [2] [] 2 1 = true := 
  branch case10 case11 case12

theorem case210 : tree data stages [7, 11, 13, 17, 19] [3] [2] 3 2 = true := 
  branch case2100 case2101 case2102

theorem case2111110 : tree data stages [19] [13, 11, 7, 5, 3] [2] 15015 2 = true := 
  branch case21111100 case21111101 case21111102

theorem case211111 : tree data stages [17, 19] [13, 11, 7, 5, 3] [2] 15015 2 = true := 
  branch case2111110 case2111111 case2111112

theorem case21111 : tree data stages [13, 17, 19] [11, 7, 5, 3] [2] 1155 2 = true := 
  branch case211110 case211111 case211112

theorem case21112 : tree data stages [13, 17, 19] [7, 5, 3] [11, 2] 105 22 = true := 
  branch case211120 case211121 case211122

theorem case2111 : tree data stages [11, 13, 17, 19] [7, 5, 3] [2] 105 2 = true := 
  branch case21110 case21111 case21112

theorem case2112 : tree data stages [11, 13, 17, 19] [5, 3] [7, 2] 15 14 = true := 
  branch case21120 case21121 case21122

theorem case211 : tree data stages [7, 11, 13, 17, 19] [5, 3] [2] 15 2 = true := 
  branch case2110 case2111 case2112

theorem case2121 : tree data stages [11, 13, 17, 19] [7, 3] [5, 2] 21 10 = true := 
  branch case21210 case21211 case21212

theorem case21221 : tree data stages [13, 17, 19] [11, 3] [7, 5, 2] 33 70 = true := 
  branch case212210 case212211 case212212

theorem case2122 : tree data stages [11, 13, 17, 19] [3] [7, 5, 2] 3 70 = true := 
  branch case21220 case21221 case21222

theorem case212 : tree data stages [7, 11, 13, 17, 19] [3] [5, 2] 3 10 = true := 
  branch case2120 case2121 case2122

theorem case21 : tree data stages [5, 7, 11, 13, 17, 19] [3] [2] 3 2 = true := 
  branch case210 case211 case212

theorem case220 : tree data stages [7, 11, 13, 17, 19] [] [3, 2] 1 6 = true := 
  branch case2200 case2201 case2202

theorem case2210 : tree data stages [11, 13, 17, 19] [5] [3, 2] 5 6 = true := 
  branch case22100 case22101 case22102

theorem case221111 : tree data stages [17, 19] [13, 11, 7, 5] [3, 2] 5005 6 = true := 
  branch case2211110 case2211111 case2211112

theorem case22111 : tree data stages [13, 17, 19] [11, 7, 5] [3, 2] 385 6 = true := 
  branch case221110 case221111 case221112

theorem case22112 : tree data stages [13, 17, 19] [7, 5] [11, 3, 2] 35 66 = true := 
  branch case221120 case221121 case221122

theorem case2211 : tree data stages [11, 13, 17, 19] [7, 5] [3, 2] 35 6 = true := 
  branch case22110 case22111 case22112

theorem case221211 : tree data stages [17, 19] [13, 11, 5] [7, 3, 2] 715 42 = true := 
  branch case2212110 case2212111 case2212112

theorem case221212 : tree data stages [17, 19] [11, 5] [13, 7, 3, 2] 55 546 = true := 
  branch case2212120 case2212121 case2212122

theorem case22121 : tree data stages [13, 17, 19] [11, 5] [7, 3, 2] 55 42 = true := 
  branch case221210 case221211 case221212

theorem case2212 : tree data stages [11, 13, 17, 19] [5] [7, 3, 2] 5 42 = true := 
  branch case22120 case22121 case22122

theorem case221 : tree data stages [7, 11, 13, 17, 19] [5] [3, 2] 5 6 = true := 
  branch case2210 case2211 case2212

theorem case222111 : tree data stages [17, 19] [13, 11, 7] [5, 3, 2] 1001 30 = true := 
  branch case2221110 case2221111 case2221112

theorem case22211 : tree data stages [13, 17, 19] [11, 7] [5, 3, 2] 77 30 = true := 
  branch case222110 case222111 case222112

theorem case2221 : tree data stages [11, 13, 17, 19] [7] [5, 3, 2] 7 30 = true := 
  branch case22210 case22211 case22212

theorem case22221 : tree data stages [13, 17, 19] [11] [7, 5, 3, 2] 11 210 = true := 
  branch case222210 case222211 case222212

theorem case2222 : tree data stages [11, 13, 17, 19] [] [7, 5, 3, 2] 1 210 = true := 
  branch case22220 case22221 case22222

theorem case222 : tree data stages [7, 11, 13, 17, 19] [] [5, 3, 2] 1 30 = true := 
  branch case2220 case2221 case2222

theorem case22 : tree data stages [5, 7, 11, 13, 17, 19] [] [3, 2] 1 6 = true := 
  branch case220 case221 case222

theorem case2 : tree data stages [3, 5, 7, 11, 13, 17, 19] [] [2] 1 2 = true := 
  branch case20 case21 case22

theorem exhaustive : tree data stages [2, 3, 5, 7, 11, 13, 17, 19] [] [] 1 1 = true := 
  branch case0 case1 case2

end Nineteen

namespace Nineteen
open SmoothGap

theorem no_congruence {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 20)
    (hy : y ∈ Nat.smoothNumbers 20) :
    ¬ x ≡ y + 681179 [MOD data.base] :=
  universal (by decide +kernel) (by decide +kernel) full allowed certified exhaustive hx hy

theorem no_difference {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 20)
    (hy : y ∈ Nat.smoothNumbers 20) : x ≠ y + 681179 := by
  intro h
  exact no_congruence hx hy (by rw [h])

end Nineteen

open Nineteen SmoothGap in
theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1.H1 := by
  intro A B hA hB _ _
  have hm : 1 < data.base := by decide +kernel
  obtain ⟨initials, mult, sep⟩ :=
    witness (n := 20) (gap := 681179) hm (by decide) no_congruence
  exact ⟨data.base, allStates data.base 20, allStates data.base 20, hm, initials A hA,
    initials B hB, fun r hr p hp => mult r hr p (hA hp),
    fun r hr p hp => mult r hr p (hB hp), sep⟩
