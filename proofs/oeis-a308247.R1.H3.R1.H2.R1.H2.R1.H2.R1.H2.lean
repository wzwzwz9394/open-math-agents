import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧     ∀ x ∈ Nat.smoothNumbers 32, ∀ y ∈ Nat.smoothNumbers 32,     x ≤ 31^(m-1) → y ≤ 31^(m-1) → 2 ∣ y → ¬ x ≡ y + 51292187 [MOD m]

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the Lean statement
-- Credit: @evelyn-pearce3 for the computational solution and reduction
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in case 7
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean
-- Source: my earlier proof of the 29-smooth case, https://lefttosolve.com/r/147824
-- Source: my reduction of these cases, https://lefttosolve.com/r/147831

/-!
# The obstruction for 31-smooth numbers with the second operand even

We exhibit a modulus ruling out the difference 51292187 even without
the bounds on the two operands. The first variable of the search is
always even. For an even second operand we swap the variables and use
the negative of the difference modulo the chosen modulus.

Each allowed prime divides the modulus and is coprime to the gap.
Thus that prime occurs on at most one side. We enumerate the supports
and use two classes of residues to constrain exponent parities. Every
bit pattern has a slot in the starting mask. A surviving slot gives
positive exponents modulo 2 on the specified supports.

We first test whether any lift to period 4 is possible. Then the main
calculation refines the residues through periods 6, 12, 24, 48. A bit
represents a simultaneous choice of the next exponent digits. Modular
powers filter many choices at once. The tables are checked for every
possible residue and digit, with separate arguments for prime powers
and divisors of the gap. Each test only needs to preserve the bit of
a genuine solution. Reaching the end with no such bit is a contradiction.

All table checks and the exhaustive search are evaluated in the kernel.
-/

namespace LiftGrid11m

/-- A true bit means that an exponent assignment is still possible.
Only the inclusion of actual solutions is needed for the argument. -/
def Has (v j : Nat) : Prop := v.testBit j = true

def flag (u j : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight u j) 2) 1
def full (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def span (m : Nat) (ps : List Nat) := Nat.pow m ps.length

theorem flag_iff {u j : Nat} : flag u j = true ↔ Has u j := by
  unfold flag Has
  rw [Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change (u >>> j) % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

variable {a b c i j w m e : Nat}

theorem full_has (h : j < w) : Has (full w) j := by
  change ((1 <<< w : Nat) - 1).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem Has.ne (h : Has a i) : a ≠ 0 := by
  intro eq
  subst a
  have h0 := Nat.testBit_lt_two_pow (i := i) (Nat.pow_pos (show 0 < 2 by decide))
  exact Bool.noConfusion ((show Nat.testBit 0 i = true from h).symm.trans h0)

theorem Has.both (h : Has a j) (g : Has b j) : Has (Nat.land a b) j := by
  change (a &&& b).testBit j = true
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨h,g⟩

theorem Has.left (h : Has a j) (r : Nat) : Has (Nat.lor a r) j := by
  change (a ||| r).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inl h

theorem Has.right (h : Has a j) (r : Nat) : Has (Nat.lor r a) j := by
  change (r ||| a).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inr h

theorem Has.move (h : Has a j) (v : Nat) : Has (Nat.shiftLeft a v) (j+v) := by
  change (a <<< v).testBit (j+v) = true
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),h⟩

theorem Has.back (h : Has a (w+j)) : Has (Nat.shiftRight a w) j := by
  change (a >>> w).testBit j = true
  rw [Nat.testBit_shiftRight]
  exact h

theorem Has.low (h : Has a j) (hj : j < w) : Has (Nat.mod a (Nat.shiftLeft 1 w)) j := by
  change (a % ((1 : Nat) <<< w)).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Bool.and_eq_true]
  exact ⟨decide_eq_true hj,h⟩

def du (w a b : Nat) := Nat.lor a (Nat.shiftLeft b w)
def tri (w a b c : Nat) := du w a (du w b c)

theorem du0 (h : Has a j) : Has (du w a b) (j+w*0) := by
  rw [Nat.mul_zero, Nat.add_zero]
  exact h.left _

theorem du1 (h : Has b j) : Has (du w a b) (j+w*1) := by
  rw [Nat.mul_one]
  exact (h.move w).right _

theorem tri0 (h : Has a j) : Has (tri w a b c) (j+w*0) := du0 h
theorem tri1 (h : Has b j) : Has (tri w a b c) (j+w*1) := du1 (h.left _)
theorem tri2 (h : Has c j) : Has (tri w a b c) (j+w*2) := by
  rw [Nat.mul_two, ← Nat.add_assoc]
  exact (((h.move w).right _).move w).right _

structure Bands where
  x : Nat
  y : Nat
  z : Nat

def Bands.get (b : Bands) (i : Nat) := bif Nat.beq i 0 then b.x else
  bif Nat.beq i 1 then b.y else b.z

def extend (m w h : Nat) (b : Bands) : Bands :=
  bif Nat.beq m 2 then
    bif Nat.beq h 1 then ⟨du w b.x b.y, du w b.y b.x, 0⟩
    else ⟨du w b.x b.x, du w b.y b.y, 0⟩
  else
    bif Nat.beq h 1 then
      ⟨tri w b.x b.z b.y, tri w b.y b.x b.z, tri w b.z b.y b.x⟩
    else bif Nat.beq h 2 then
      ⟨tri w b.x b.y b.z, tri w b.y b.z b.x, tri w b.z b.x b.y⟩
    else
      ⟨tri w b.x b.x b.x, tri w b.y b.y b.y, tri w b.z b.z b.z⟩

def Base (m : Nat) : Prop := m = 2 ∨ m = 3

theorem Base.pos (hm : Base m) : 0 < m := by unfold Base at hm; omega

theorem extend_mem {q : Nat} {v : Bands} (hm : Base m)
    (he : e < m) (hi : i < m) (hq : q < m) (h : Has (v.get i) j) :
    Has ((extend m w q v).get ((i+e*q)%m)) (j+w*e) := by
  rcases hm with rfl | rfl
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
      first | exact du0 h | exact du1 h
  · rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
      first | exact tri0 h | exact tri1 h | exact tri2 h

end LiftGrid11m

namespace LiftGrid11m

def addr (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => f p % m + m * addr m f ps

def shade (m : Nat) (f tone : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => (f p % m * tone p + shade m f tone ps) % m

def paint (m : Nat) (tone : Nat → Nat) : List Nat → Nat → Bands → Bands
  | [], _, b => b
  | p::ps, w, b => paint m tone ps (Nat.mul w m) (extend m w (tone p) b)

variable {m w j i : Nat} {b : Bands} {tone : Nat → Nat} {us vs : List Nat}

theorem span_cons (m p : Nat) (ps : List Nat) : span m (p::ps) = m * span m ps := by
  change m ^ (ps.length+1) = m * m ^ ps.length
  rw [Nat.pow_succ, Nat.mul_comm]

theorem addr_lt (hm : Base m) (f : Nat → Nat) (us : List Nat) :
    addr m f us < span m us := by
  induction us with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [addr, span_cons]
    have hd := Nat.mod_lt (f p) hm.pos
    have hs := Nat.mul_le_mul_left m (show addr m f ps + 1 ≤ span m ps from ih)
    rw [Nat.mul_succ] at hs
    omega

theorem shade_lt (hm : Base m) (f t : Nat → Nat) (us : List Nat) : shade m f t us < m := by
  cases us with
  | nil => exact hm.pos
  | cons => rw [shade]; exact Nat.mod_lt _ hm.pos

theorem paint_mem (hm : Base m) (f : Nat → Nat) (ht : ∀ p ∈ us, tone p < m)
    (hi : i < m) (h : Has (b.get i) j) :
    Has ((paint m tone us w b).get ((i + shade m f tone us) % m)) (j + w * addr m f us) := by
  induction us generalizing w b i j with
  | nil =>
    simpa only [paint, shade, addr, Nat.add_zero, Nat.mul_zero, Nat.mod_eq_of_lt hi] using h
  | cons p ps ih =>
    have hh := extend_mem (w := w) hm (Nat.mod_lt (f p) hm.pos) hi (ht p (.head _)) h
    have hc := ih (w := w*m) (fun q hq => ht q (.tail _ hq)) (Nat.mod_lt _ hm.pos) hh
    rw [Nat.mod_add_mod, Nat.add_assoc i] at hc
    rw [paint, shade, addr, Nat.add_mod_mod, Nat.mul_add, ← Nat.mul_assoc w m, ← Nat.add_assoc j]
    exact hc

/-- The product index uses the places of the first support first. -/
def pos (m : Nat) (us vs : List Nat) (f g : Nat → Nat) :=
  addr m f us + span m us * addr m g vs

def width (m : Nat) (us vs : List Nat) := Nat.mul (span m us) (span m vs)

theorem pos_lt (hm : Base m) (f g : Nat → Nat) :
    pos m us vs f g < width m us vs := by
  unfold pos
  change _ < span m us * span m vs
  have hx := addr_lt hm f us
  have hy := Nat.mul_le_mul_left (span m us)
    (show addr m g vs + 1 ≤ span m vs from addr_lt hm g vs)
  rw [Nat.mul_succ] at hy
  omega

def leftSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m (fun _ => 0) vs (span m us) (paint m t us 1 ⟨1,0,0⟩)

def rightSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m t vs (span m us) ⟨full (span m us),0,0⟩

theorem sides_mem (hm : Base m) (f g : Nat → Nat) {t u : Nat → Nat}
    (ht : ∀ p ∈ us, t p < m) (hu : ∀ p ∈ vs, u p < m) :
    Has ((leftSide m us vs t).get (shade m f t us)) (pos m us vs f g) ∧
    Has ((rightSide m us vs u).get (shade m g u vs)) (pos m us vs f g) := by
  have hx := paint_mem (w := 1) (b := ⟨1,0,0⟩) (j := 0) hm f ht hm.pos (by rfl)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm f t us), Nat.zero_add, Nat.one_mul] at hx
  have he : shade m g (fun _ => 0) vs = 0 := by
    induction vs with
    | nil => rfl
    | cons p ps ih =>
      rw [shade, Nat.mul_zero, Nat.zero_add, ih (fun q hq => hu q (.tail _ hq)), Nat.zero_mod]
  have hl := paint_mem (w := span m us) (us := vs) (tone := fun _ => 0)
    hm g (fun _ _ => hm.pos) (shade_lt hm f t us) hx
  rw [he, Nat.add_zero, Nat.mod_eq_of_lt (shade_lt hm f t us)] at hl
  have hr := paint_mem (w := span m us) (b := ⟨full (span m us),0,0⟩) (j := addr m f us)
    hm g hu hm.pos (full_has (addr_lt hm f us))
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm g u vs)] at hr
  exact ⟨hl,hr⟩

end LiftGrid11m

namespace LiftGrid11m

def twice (w x : Nat) := du w x x

def bank (w u v t k a : Nat) :=
  Nat.shiftLeft (twice (Nat.mul w t) (twice (Nat.mul w v) (twice (Nat.mul w u) a))) (Nat.mul w k)

def tape (w : Nat) (a b : Bands) :=
  Nat.lor (Nat.lor (bank w 2 4 8 1 (Nat.land a.x b.x)) (bank w 1 4 8 2 (Nat.land a.y b.x)))
    (Nat.lor (bank w 1 2 8 4 (Nat.land a.x b.y)) (bank w 1 2 4 8 (Nat.land a.y b.y)))

def pick2 (w code : Nat) (a b : Bands) :=
  Nat.shiftRight (tape w a b) (Nat.mul w code)

variable {w m c i j z x y a b u v t k : Nat}

theorem Has.twice_at (h : Has x z) (w : Nat) (hy : y < 2) :
    Has (twice w x) (z+w*y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · exact du0 h
  · exact du1 h

theorem bank_at {d e f : Nat} (h : Has x z) (hd : d < 2) (he : e < 2) (hf : f < 2)
    (hc : c = u*d + v*e + t*f + k) :
    Has (bank w u v t k x) (w*c+z) := by
  have H := (((h.twice_at (w*u) hd).twice_at (w*v) he).twice_at (w*t) hf).move (w*k)
  rw [hc, Nat.add_comm _ z]
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] at H ⊢
  exact H

theorem pick2_mem {A B : Bands} (hi : i < 2) (hj : j < 2)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 16) (hb : Has c (i + 2*j)) :
    Has (pick2 w c A B) z := by
  have d : c % 2 < 2 := by omega
  have e : c / 2 % 2 < 2 := by omega
  have f : c / 4 % 2 < 2 := by omega
  have g : c / 8 % 2 < 2 := by omega
  apply Has.back
  change Has (tape w A B) (w*c+z)
  have h := hx.both hy
  unfold Has at hb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change c / 1 % 2 = 1 at hb
    apply Has.left
    apply Has.left
    exact bank_at h e f g (by omega)
  · change c / 4 % 2 = 1 at hb
    apply Has.right
    apply Has.left
    exact bank_at h d e g (by omega)
  · change c / 2 % 2 = 1 at hb
    apply Has.left
    apply Has.right
    exact bank_at h d f g (by omega)
  · change c / 8 % 2 = 1 at hb
    apply Has.right
    apply Has.right
    exact bank_at h d e f (by omega)

def marked (u i a : Nat) := bif flag u i then a else 0

def select3 (u : Nat) (a : Bands) :=
  Nat.lor (marked u 0 a.x) (Nat.lor (marked u 1 a.y) (marked u 2 a.z))

def pick3 (c : Nat) (a b : Bands) :=
  Nat.lor (Nat.land (select3 c a) b.x)
    (Nat.lor (Nat.land (select3 (Nat.shiftRight c 3) a) b.y)
      (Nat.land (select3 (Nat.shiftRight c 6) a) b.z))

theorem marked_mem (hc : Has c i) (h : Has a z) : Has (marked c i a) z := by
  rw [marked,flag_iff.mpr hc]
  exact h

theorem select3_mem {A : Bands} (hi : i < 3) (hx : Has (A.get i) z) (hc : Has c i) :
    Has (select3 c A) z := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact (marked_mem hc hx).left _
  · exact ((marked_mem hc hx).left _).right _
  · exact ((marked_mem hc hx).right _).right _

theorem pick3_mem {A B : Bands} (hi : i < 3) (hj : j < 3)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hb : Has c (i + 3*j)) : Has (pick3 c A B) z := by
  rw [Nat.add_comm] at hb
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.mul_zero,Nat.zero_add] at hb
    exact ((select3_mem hi hx hb).both hy).left _
  · exact (((select3_mem hi hx (Has.back (w := 3) hb)).both hy).left _).right _
  · exact (((select3_mem hi hx (Has.back (w := 6) hb)).both hy).right _).right _

def pick (m w c : Nat) (A B : Bands) :=
  bif Nat.beq m 2 then pick2 w c A B else pick3 c A B

theorem pick_mem {A B : Bands} (hm : Base m) (hi : i < m) (hj : j < m)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 2^(m*m)) (hb : Has c (i + m*j)) : Has (pick m w c A B) z := by
  rcases hm with rfl | rfl
  · exact pick2_mem hi hj hx hy hc hb
  · exact pick3_mem hi hj hx hy hb

end LiftGrid11m

namespace LiftGrid11m

/-- All exponents in pv are nonnegative. Earlier digits are kept in a. -/
def pv (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: ps => p ^ f p * pv f ps

variable {c a b u v m k h g i j q t x y : Nat} {ps : List Nat} {f : Nat → Nat}

theorem split_pv (m : Nat) (f : Nat → Nat) (us : List Nat) :
    pv f us = pv (fun p => f p % m) us * (pv (fun p => f p / m) us) ^ m := by
  induction us with
  | nil => simp [pv]
  | cons p us ih =>
    rw [pv, pv, pv, ih, mul_pow]
    have hpow : p ^ (f p % m) * (p ^ (f p / m)) ^ m = p ^ f p := by
      rw [← pow_mul, Nat.mul_comm (f p / m) m, ← pow_add, Nat.mod_add_div]
    rw [← hpow]
    ac_rfl

def nextVal (a k m : Nat) (us : List Nat) (f : Nat → Nat) :=
  a * (pv (fun p => f p % m) us)^k

theorem higher (he : x = a * (pv f ps)^k) (m : Nat) :
    x = nextVal a k m ps f * (pv (fun p => f p / m) ps)^(k*m) := by
  unfold nextVal
  rw [he,split_pv m f ps,mul_pow, ← pow_mul, Nat.mul_comm m k,mul_assoc]

theorem replacePow (hr : c*u ≡ c*v [MOD q]) (n : Nat) :
    c*u^n ≡ c*v^n [MOD q] := by
  induction n with
  | zero => simp only [pow_zero]; exact Nat.ModEq.refl _
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine (ih.mul_right _).trans ?_
    rw [mul_assoc, mul_comm (v^n) u, ← mul_assoc, mul_assoc c (v^n) v, mul_comm (v^n) v, ← mul_assoc]
    exact hr.mul_right _

theorem turn_reduce (hr : g^m ≡ 1 [MOD q]) (n : Nat) :
    g^n ≡ g^(n%m) [MOD q] := by
  have r := (hr.pow (n/m)).mul_left (g^(n%m))
  rw [one_pow,mul_one, ← pow_mul, ← pow_add,Nat.mod_add_div] at r
  exact r

theorem rotated (hr : g^m ≡ 1 [MOD q]) (f tone : Nat → Nat)
    (ha : ∀ p ∈ ps, c*p^k ≡ c*g^(tone p) [MOD q]) :
    c * (pv f ps)^k ≡ c * g^(shade m f tone ps) [MOD q] := by
  induction ps with
  | nil => simp only [shade,pv,one_pow,pow_zero]; exact Nat.ModEq.refl _
  | cons p ps ih =>
    rw [pv,mul_pow,← pow_mul,Nat.mul_comm (f p) k,pow_mul,← mul_assoc]
    have hp := replacePow (ha p (.head _)) (f p)
    have hp' := ((turn_reduce hr (f p)).pow (tone p)).mul_left c
    rw [← pow_mul, Nat.mul_comm (f p) (tone p), pow_mul, ← pow_mul g (f p % m) (tone p)] at hp'
    refine ((hp.trans hp').mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← mul_assoc]
    refine ((ih (fun z hz => ha z (.tail _ hz))).mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← pow_add, shade]
    exact (turn_reduce hr _).mul_left _

theorem active_dvd (ht : t ∈ ps) (hf : f t ≠ 0) : t ∣ pv f ps := by
  induction ps with
  | nil => cases ht
  | cons p ps ih =>
    rw [pv]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ hf) _
    · exact dvd_mul_of_dvd_right (ih ht) _

/-- When t divides the old product, an additional factor t can force
zero modulo a new power of t. The other primes preserve this residue. -/
theorem special_case (he : x = a * (pv f ps)^k)
    (hd : t ∣ a) (hz : t^(k+1) ≡ 0 [MOD q])
    (hs : ∀ p ∈ ps, p ≠ t → t*p^k ≡ t [MOD q])
    {tone : Nat → Nat} (ht : ∀ p ∈ ps, p ≠ t → tone p = 0) (m : Nat) :
    (shade m f tone ps = 0 ∧ x ≡ a [MOD q]) ∨ x ≡ 0 [MOD q] := by
  by_cases act : t ∈ ps ∧ f t ≠ 0
  · right
    rw [he]
    apply Nat.modEq_zero_iff_dvd.mpr
    have hdiv := Nat.modEq_zero_iff_dvd.mp hz
    rw [pow_succ, mul_comm] at hdiv
    exact hdiv.trans (Nat.mul_dvd_mul hd (pow_dvd_pow_of_dvd (active_dvd act.1 act.2) k))
  left
  rw [he]
  clear he
  induction ps with
  | nil => rw [shade,pv,one_pow,mul_one]; exact ⟨rfl, Nat.ModEq.refl _⟩
  | cons p ps ih =>
    obtain ⟨e,r⟩ := ih (fun z hz => hs z (.tail _ hz))
      (fun z hz => ht z (.tail _ hz)) (fun h => act ⟨.tail _ h.1,h.2⟩)
    rw [pv,mul_pow, ← pow_mul, Nat.mul_comm (f p) k,pow_mul,← mul_assoc,shade,e,Nat.add_zero]
    by_cases h : p = t
    · subst p
      have hf : f t = 0 := by
        by_contra ne
        exact act ⟨.head _,ne⟩
      rw [hf,Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,pow_zero,mul_one]
      exact ⟨rfl,r⟩
    rw [ht p (.head _) h,Nat.mul_zero,Nat.zero_mod]
    refine ⟨rfl, ?_⟩
    have hb : a*(p^k) ≡ a*1 [MOD q] := by
      obtain ⟨b,rfl⟩ := hd
      rw [mul_one, mul_comm t b,mul_assoc]
      exact (hs p (.head _) h).mul_left _
    have hh := replacePow hb (f p)
    rw [one_pow,mul_one] at hh
    exact (hh.mul_right _).trans r

end LiftGrid11m

namespace LiftGrid11m

structure Data where
  ps : List Nat
  gap : Nat
  base : Nat

/-- Powers are read modulo q. The residue g is the multiplier for one
step of the rotation. For an exceptional prime t the extra exponent of
t can force zero. The fields u,v encode the choices of the multipliers.
The final three fields encode the allowed pairs. -/
structure Rule where
  q : Nat
  h : Nat
  t : Nat
  g : Nat
  u : Nat
  v : Nat
  s : Nat
  tags : Nat
  bits : Nat

def Rule.mark (r : Rule) (p : Nat) :=
  bif flag r.u p then 1 else bif flag r.v p then 2 else 0

def Rule.bad (r : Rule) (a : Nat) :=
  !(Nat.beq r.t 0) && Nat.beq (Nat.mod a r.t) 0

def Rule.tone (r : Rule) (a : Nat) : Nat → Nat :=
  bif r.bad a then (fun p => bif Nat.beq p r.t then 1 else 0) else r.mark

def Rule.Rotates (d : Data) (k m : Nat) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ r.g^m ≡ 1 [MOD r.q] ∧
  (∀ p ∈ d.ps, r.mark p < m ∧
    ((r.t = 0 ∨ p ≠ r.t) → p*p^(k*r.h) ≡ p*r.g^(r.mark p) [MOD r.q])) ∧
  (r.t = 0 ∨ (r.h = 1 ∧ r.t ∣ r.q ∧ r.t^(k+1) ≡ 0 [MOD r.q] ∧
    ∀ p ∈ d.ps, p ≠ r.t → r.t*p^k ≡ r.t [MOD r.q]))

def Rule.View (r : Rule) (a i x : Nat) : Prop :=
  if r.bad a then (i = 0 ∧ x ≡ a [MOD r.q]) ∨ x ≡ 0 [MOD r.q]
  else x^r.h ≡ a^r.h * r.g^i [MOD r.q]

def Based (d : Data) (us : List Nat) (a : Nat) :=
  ∀ p ∈ us, p ∈ d.ps ∧ p ∣ a

variable {r : Rule} {k m a x p : Nat} {d : Data} {us : List Nat} {f : Nat → Nat}

theorem Rule.bad_eq : r.bad a = true ↔ r.t ≠ 0 ∧ r.t ∣ a := by
  unfold bad
  rw [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq]
  change (Nat.beq r.t 0 = false ∧ a % r.t = 0) ↔ _
  simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

theorem Rule.Rotates.bound (hr : Rule.Rotates d k m r) (hm : Base m) (a : Nat) (hp : p ∈ d.ps) :
    r.tone a p < m := by
  unfold tone
  cases r.bad a
  · exact (hr.2.2.2.2.1 p hp).1
  · change (bif Nat.beq p r.t then 1 else 0) < m
    cases Nat.beq p r.t <;> rcases hm with rfl | rfl <;> decide

theorem Rule.Rotates.view (hr : Rule.Rotates d k m r) (ha : Based d us a)
    (he : x = a * (pv f us)^k) :
    r.View a (shade m f (r.tone a) us) x := by
  obtain ⟨_, hh, _, hg, hp, hs⟩ := hr
  unfold View
  split
  · rename_i hb
    obtain ⟨ht,hd⟩ := Rule.bad_eq.mp hb
    obtain ⟨_,_,hz,hf⟩ := hs.resolve_left ht
    apply special_case he hd hz (fun p h => hf p (ha p h).1)
    intro p _ hne
    unfold Rule.tone
    simp [hb,show Nat.beq p r.t = false from Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))]
  · rename_i hb
    rw [he,mul_pow,← pow_mul]
    apply rotated hg
    intro p h
    obtain ⟨hin,hda⟩ := ha p h
    have ok : r.t = 0 ∨ p ≠ r.t := by
      by_cases ht : r.t = 0
      · exact .inl ht
      exact .inr fun e => hb (Rule.bad_eq.mpr ⟨ht,e ▸ hda⟩)
    have z := (hp p hin).2 ok
    obtain ⟨b,hb'⟩ := dvd_pow hda hh.ne'
    have ee := Bool.eq_false_iff.mpr hb
    rw [hb',Nat.mul_comm p b,Nat.mul_assoc,Nat.mul_assoc]
    simp only [Rule.tone,ee,cond_false]
    exact z.mul_left _

def smallPower (z h q : Nat) : Nat :=
  bif Nat.ble h 6000 then Nat.pow z h else
    Nat.mul (Nat.pow (Nat.mod (Nat.pow z 197) q) (Nat.div h 197)) (Nat.pow z (Nat.mod h 197))

theorem smallPower_ok (z h q : Nat) : smallPower z h q ≡ z^h [MOD q] := by
  unfold smallPower
  cases Nat.ble h 6000 with
  | true => exact Nat.ModEq.refl _
  | false =>
    change ((z ^ 197) % q) ^ (h / 197) * z ^ (h % 197) ≡ z ^ h [MOD q]
    have hx : (z ^ 197) % q ≡ z ^ 197 [MOD q] := Nat.mod_mod _ _
    refine ((hx.pow (h / 197)).mul_right (z ^ (h % 197))).trans ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def Rule.value (r : Rule) (a : Nat) :=
  Nat.mod (smallPower (Nat.mod a r.q) r.h r.q) r.q

theorem Rule.value_eq (r : Rule) (a : Nat) : r.value a = a ^ r.h % r.q := by
  change smallPower (a % r.q) r.h r.q % r.q = _
  rw [show smallPower (a % r.q) r.h r.q % r.q = (a % r.q)^r.h % r.q from smallPower_ok _ _ _,
    ← Nat.pow_mod]

end LiftGrid11m

namespace LiftGrid11m

variable {r : Rule} {d : Data} {m a b x y k i j z t : Nat}

/-- A table may put different residues in the same slot. It need only
accept every attainable pair. When no table is given, compare directly. -/
def Rule.tag (r : Rule) (v : Nat) :=
  bif Nat.beq r.tags 0 then Nat.mod v r.s
  else Nat.mod (Nat.shiftRight r.tags (Nat.mul 8 v)) 256

def Rule.table (r : Rule) (m u v : Nat) :=
  let index := Nat.add (Nat.mul (r.tag u) r.s) (r.tag v)
  Nat.shiftRight r.bits (Nat.mul (Nat.mul m m) index)

def Rule.unwind (r : Rule) (m v i : Nat) :=
  Nat.mod (Nat.mul (r.value v) (Nat.pow r.g (Nat.sub m i))) r.q

def Rule.cmp (r : Rule) (a b e : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.mul a (Nat.pow r.g e)) r.q) b

def Rule.direct (r : Rule) (m u v : Nat) :=
  bif Nat.beq m 2 then
    Nat.lor (bif r.cmp u v 0 then 9 else 0) (bif r.cmp u v 1 then 6 else 0)
  else
    Nat.lor (bif r.cmp u v 0 then 273 else 0)
      (Nat.lor (bif r.cmp u v 1 then 98 else 0) (bif r.cmp u v 2 then 140 else 0))

def Rule.raw (r : Rule) (m a b : Nat) :=
  bif Nat.beq r.s 0 then r.direct m (r.value a) (r.value b)
  else r.table m (r.value a) (r.value b)

def Rule.code (r : Rule) (m a b : Nat) :=
  Nat.mod (r.raw m a b) (Nat.shiftLeft 1 (Nat.mul m m))

theorem Rule.code_lt : r.code m a b < 2^(m*m) := by
  change r.raw m a b % ((1:Nat) <<< (m*m)) < _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem Rule.normal (ht : r.t = 0) (hv : r.View a i x) :
    x^r.h ≡ a^r.h * r.g^i [MOD r.q] := by
  have hn : ¬ r.bad a = true := fun h => (Rule.bad_eq.mp h).1 ht
  simpa only [View,if_neg hn] using hv

theorem Rule.undo (hg : r.g^m ≡ 1 [MOD r.q]) (hi : i < m)
    (hv : x^r.h ≡ a^r.h*r.g^i [MOD r.q]) (hx : x ≡ z [MOD r.q]) :
    r.value a = r.unwind m z i := by
  have t := ((hx.symm.pow r.h).trans hv).mul_right (r.g^(m-i))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le] at t
  have t' := t.trans (hg.mul_left (a^r.h))
  rw [mul_one] at t'
  change r.value a = r.value z * r.g^(m-i) % r.q
  rw [value_eq, value_eq, Nat.mod_mul_mod]
  exact t'.symm

theorem Rule.cmp_true (hg : r.g^m ≡ 1 [MOD r.q]) (hj : j < m)
    (he : a^r.h * r.g^i ≡ b^r.h * r.g^j [MOD r.q]) :
    r.cmp (r.value a) (r.value b) ((i+(m-j))%m) = true := by
  have ht := he.mul_right (r.g^(m-j))
  rw [mul_assoc, mul_assoc (b^r.h), ← pow_add, ← pow_add, Nat.add_sub_of_le hj.le] at ht
  have h := (((turn_reduce hg (i+(m-j))).symm.mul_left _).trans ht).trans (hg.mul_left _)
  rw [mul_one] at h
  unfold cmp
  rw [Nat.beq_eq,value_eq,value_eq]
  change (a^r.h%r.q) * r.g^((i+(m-j))%m) % r.q = _
  rw [Nat.mod_mul_mod]
  exact h

theorem Rule.direct_mem (hm : Base m) (hi : i < m) (hj : j < m)
    (h : r.cmp a b ((i+(m-j))%m) = true) :
    Has (r.direct m a b) (i+m*j) := by
  rcases hm with rfl | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      first
      | (change r.cmp a b 0 = true at h; unfold direct; rw [h]; exact Has.left (by rfl) _)
      | (change r.cmp a b 1 = true at h; unfold direct; rw [h]; exact Has.right (Has.left (by rfl) _) _)
      | (change r.cmp a b 2 = true at h; unfold direct; rw [h]; exact Has.right (Has.right (by rfl) _) _)

def Ordinary (d : Data) (m : Nat) (r : Rule) :=
  ∀ z ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    flag (r.table m (r.unwind m (z+d.gap) i) (r.unwind m z j)) (i+m*j) = true

theorem ordinary_sound (hr : Rule.Rotates d k m r) (ht : r.t = 0)
    (hv : if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
    (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,hg,_⟩ := hr
  have hx := Rule.normal ht ha
  have hy := Rule.normal ht hb
  have hs := hc.of_dvd hd
  unfold Rule.raw
  by_cases eq : r.s = 0
  · rw [if_pos eq] at hv
    rw [show Nat.beq r.s 0 = true from Nat.beq_eq.mpr eq]
    apply Rule.direct_mem hm hi hj
    have hw := (Nat.modEq_zero_iff_dvd.mpr hv).add_left y
    rw [add_zero] at hw
    exact Rule.cmp_true hg hj (hx.symm.trans (((hs.trans hw).pow r.h).trans hy))
  · rw [if_neg eq] at hv
    have hy' : y ≡ y % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
    rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => eq (Nat.beq_eq.mp h)),
      Rule.undo hg hi hx (hs.trans (hy'.add_right d.gap)), Rule.undo hg hj hy hy']
    exact flag_iff.mp (hv _ (List.mem_range.mpr (Nat.mod_lt y hq))
      _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj))

end LiftGrid11m

namespace LiftGrid11m

variable {r : Rule} {d : Data} {a b k m i j x y : Nat}

def Rule.project (r : Rule) (u i : Nat) :=
  if u % r.t = 0 then (if i = 0 then u else 0) else u * r.g^i

def Exceptional (d : Data) (m : Nat) (r : Rule) :=
  ∀ u ∈ List.range r.q, ∀ v ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    (r.project u i ≡ r.project v j + d.gap [MOD r.q] ∨
     (r.t ∣ u ∧ 0 ≡ r.project v j + d.gap [MOD r.q]) ∨
     (r.t ∣ v ∧ r.project u i ≡ d.gap [MOD r.q])) →
    flag (r.table m u v) (i+m*j) = true

theorem Rule.shown (ht : r.t ≠ 0) (hd : r.t ∣ r.q) (hh : r.h = 1)
    (hv : r.View a i x) :
    x ≡ r.project (a % r.q) i [MOD r.q] ∨
      (r.t ∣ a % r.q ∧ x ≡ 0 [MOD r.q]) := by
  have he : a ≡ a % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
  unfold View at hv
  unfold project
  rw [Nat.mod_mod_of_dvd _ hd]
  split at hv
  · rename_i hb
    have hp := (Rule.bad_eq.mp hb).2
    rcases hv with ⟨rfl,hv⟩ | hz
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hp),if_pos rfl]
      exact .inl (hv.trans he)
    · exact .inr ⟨(he.dvd_iff hd).mp hp, hz⟩
  · rename_i hb
    have he' : a % r.t ≠ 0 := fun h =>
      hb (Rule.bad_eq.mpr ⟨ht,Nat.dvd_of_mod_eq_zero h⟩)
    rw [if_neg he']
    rw [hh,pow_one,pow_one] at hv
    exact .inl (hv.trans (he.mul_right _))

theorem exceptional_sound (hr : Rule.Rotates d k m r) (ht : r.t ≠ 0)
    (hv : r.s ≠ 0 ∧ Exceptional d m r)
    (hi : i < m) (hj : j < m) (ha : r.View a i x) (hb : r.View b j y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hdg : ¬ r.q ∣ d.gap) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,_,_,hs⟩ := hr
  obtain ⟨hh,htq,_,_⟩ := hs.resolve_left ht
  unfold Rule.raw
  rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => hv.1 (Nat.beq_eq.mp h)),
    Rule.value_eq,Rule.value_eq,hh,pow_one,pow_one]
  apply flag_iff.mp
  apply hv.2 _ (List.mem_range.mpr (Nat.mod_lt a hq))
    _ (List.mem_range.mpr (Nat.mod_lt b hq)) _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj)
  rcases Rule.shown ht htq hh ha with h | ⟨ha',h⟩ <;>
    rcases Rule.shown ht htq hh hb with g | ⟨hb',g⟩ <;>
    have v := h.symm.trans ((hc.of_dvd hd).trans (g.add_right d.gap))
  · exact .inl v
  · rw [zero_add] at v
    exact .inr (.inr ⟨hb',v⟩)
  · exact .inr (.inl ⟨ha',v⟩)
  · rw [zero_add] at v
    exact (hdg (Nat.modEq_zero_iff_dvd.mp v.symm)).elim

def Rule.Good (d : Data) (k m : Nat) (r : Rule) :=
  Rule.Rotates d k m r ∧
  if r.t = 0 then (if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
  else (r.s ≠ 0 ∧ Exceptional d m r) ∧ ¬ r.q ∣ d.gap

theorem Rule.Good.has (hr : Rule.Good d k m r) (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.code m a b) (i+m*j) := by
  obtain ⟨hs,ht⟩ := hr
  apply Has.low
  · split at ht
    · rename_i he
      exact ordinary_sound hs he ht hm hi hj ha hb hc
    · rename_i he
      exact exceptional_sound hs he ht.1 hi hj ha hb hc ht.2
  · change i+m*j < m*m
    rcases hm with rfl | rfl <;> omega

/-- One bit for every combination of digits. A genuine pair keeps
its bit through every test. -/
def mask (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  pick m (width m us vs) (r.code m a b)
    (leftSide m us vs (r.tone a)) (rightSide m us vs (r.tone b))

def sieve (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, r::rs => bif Nat.beq z 0 then 0 else sieve m us vs a b (Nat.land z (mask m us vs a b r)) rs

theorem sieve_mem {us vs : List Nat} {f g : Nat → Nat} {rs : List Rule} {z : Nat}
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sieve m us vs a b z rs) (pos m us vs f g) := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    have h := hr r (.head _)
    obtain ⟨hl,hr'⟩ := sides_mem hm f g
      (fun p hp => h.1.bound hm a (hu p hp).1)
      (fun p hp => h.1.bound hm b (hv p hp).1)
    have H := h.has hm (shade_lt hm f _ us) (shade_lt hm g _ vs)
      (h.1.view hu hx) (h.1.view hv hy) hc
    rw [sieve,show Nat.beq z 0 = false from
        Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun t ht => hr t (.tail _ ht)) (hz.both
      (pick_mem hm (shade_lt hm _ _ _) (shade_lt hm _ _ _) hl hr' Rule.code_lt H))

end LiftGrid11m

namespace LiftGrid11m

/-- Traverse the most significant places first. A zero mask discharges
an entire subtree, including all choices of the remaining digits. -/
def rank (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => span m ps * (f p % m) + rank m f ps

variable {m n a z i k p : Nat} {ps us vs : List Nat} {f g : Nat → Nat}

theorem addr_snoc (m : Nat) (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    addr m f (ps ++ [p]) = span m ps * (f p % m) + addr m f ps := by
  induction ps with
  | nil => simp [addr,span]
  | cons x xs ih =>
    rw [List.cons_append,addr,addr,ih,span_cons,Nat.mul_add,← Nat.mul_assoc]
    omega

theorem rank_reverse (m : Nat) (f : Nat → Nat) (ps : List Nat) :
    rank m f ps = addr m f ps.reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [rank,List.reverse_cons,addr_snoc,ih]
    simp only [span,List.length_reverse]

theorem pv_snoc (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    pv f (ps ++ [p]) = p^f p * pv f ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih => rw [List.cons_append,pv,ih,pv]; ac_rfl

theorem pv_reverse (f : Nat → Nat) (ps : List Nat) : pv f ps.reverse = pv f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.reverse_cons,pv_snoc,ih,pv]

def scan (m k n : Nat) (next : Nat → Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | p::ps, a, z =>
    Nat.beq z 0 ||
    let w := Nat.mul n (span m ps)
    let hi := Nat.shiftRight z w
    let lim := Nat.shiftLeft 1 w
    let b := Nat.mul a (Nat.pow p k)
    scan m k n next ps a (Nat.mod z lim) &&
      (bif Nat.beq m 2 then scan m k n next ps b hi
       else scan m k n next ps b (Nat.mod hi lim) &&
        scan m k n next ps (Nat.mul b (Nat.pow p k)) (Nat.shiftRight hi w))

theorem scan_has {next : Nat → Nat → Bool} (hm : Base m) (hi : i < n)
    (hz : Has z (n*rank m f ps+i)) (he : scan m k n next ps a z = true) :
    ∃ t, Has t i ∧ next (nextVal a k m ps f) t = true := by
  induction ps generalizing a z with
  | nil =>
    rw [rank,Nat.mul_zero,Nat.zero_add] at hz
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    refine ⟨z,hz,?_⟩
    rw [nextVal,pv,one_pow,mul_one]
    exact he.resolve_left hz.ne
  | cons p ps ih =>
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    have h := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at h
    have hlt : n*rank m f ps+i < n*span m ps := by
      have h' := addr_lt hm f ps.reverse
      rw [← rank_reverse] at h'
      simp only [span,List.length_reverse] at h'
      have hh := Nat.mul_le_mul_left n (show rank m f ps + 1 ≤ span m ps from h')
      rw [Nat.mul_succ] at hh
      omega
    rw [rank,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc] at hz
    rw [nextVal,pv,mul_pow,← Nat.mul_assoc]
    have hd := Nat.mod_lt (f p) hm.pos
    rcases hm with rfl | rfl
    · rcases (show f p % 2 = 0 ∨ f p % 2 = 1 by omega) with h0 | h1
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.low hlt) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        exact ih (Has.back hz) h.2
    · rcases (show f p % 3 = 0 ∨ f p % 3 = 1 ∨ f p % 3 = 2 by omega) with h0 | h1 | h2
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.low hlt) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih ((Has.back hz).low hlt) hh.1
      · rw [h2,Nat.mul_two,Nat.add_assoc] at hz
        rw [h2,pow_two,mul_pow,← Nat.mul_assoc]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih (Has.back (Has.back hz)) hh.2

def check (m k : Nat) (us vs : List Nat) (a b z : Nat) (next : Nat → Nat → Bool) :=
  scan m k (span m us)
    (fun v w => scan m k 1 (fun u _ => next u v) us.reverse a w) vs.reverse b z

theorem check_has {b : Nat} {next : Nat → Nat → Bool} (hm : Base m)
    (hz : Has z (pos m us vs f g)) (he : check m k us vs a b z next = true) :
    next (nextVal a k m us f) (nextVal b k m vs g) = true := by
  unfold pos at hz
  rw [Nat.add_comm] at hz
  have eq : rank m g vs.reverse = addr m g vs := by rw [rank_reverse,List.reverse_reverse]
  rw [← eq] at hz
  unfold check at he
  obtain ⟨u,hu,hh⟩ := scan_has hm (addr_lt hm f us) hz he
  have hg : nextVal b k m vs.reverse g = nextVal b k m vs g := by unfold nextVal; rw [pv_reverse]
  rw [hg] at hh
  have hx : Has u (1*rank m f us.reverse+0) := by
    rw [Nat.one_mul,Nat.add_zero,rank_reverse,List.reverse_reverse]
    exact hu
  obtain ⟨_,_,hc⟩ := scan_has hm Nat.zero_lt_one hx hh
  unfold nextVal at hc
  rw [pv_reverse] at hc
  exact hc

end LiftGrid11m

namespace LiftGrid11m

variable {d : Data} {us vs : List Nat}
  {m k a b x y : Nat} {f g : Nat → Nat}

theorem Based.next (ha : Based d us a) : Based d us (nextVal a k m us f) :=
  fun p hp => ⟨(ha p hp).1,dvd_mul_of_dvd_left (ha p hp).2 _⟩

end LiftGrid11m

namespace LiftGrid11m

/-- Two sets of residues, interchanged by the primes whose bits are set
in flips. Only the stated finite closure conditions are used. -/
structure Color where
  q : Nat
  omitP : Nat
  flips : Nat
  pos : Nat
  neg : Nat

structure Row where
  p : Nat
  col : Nat
  color : Color
  x : Bool
  y : Bool

def primes (us : List Row) := us.map Row.p

def Color.Fits (c : Color) (x : Nat) (b : Bool) : Prop :=
  Has (bif b then c.neg else c.pos) (x%c.q)

def Color.Good (d : Data) (c : Color) : Prop :=
  0 < c.q ∧ c.Fits 1 false ∧
    ∀ p ∈ d.ps, p ≠ c.omitP → ∀ z ∈ List.range c.q, ∀ b ∈ [false,true],
      c.Fits z b → c.Fits (p*z) (Bool.xor (flag c.flips p) b)

def parity (mask : Nat) : List Row → Nat
  | [] => 0
  | p::ps =>
    bif flag mask p.p then Nat.xor p.col (parity mask ps) else parity mask ps

def oddBit (n : Nat) := Nat.beq (Nat.mod n 2) 1

def Aligned (j : Nat) (f : Nat → Nat) (rs : List Row) :=
  ∀ r ∈ rs, r.col.testBit j = oddBit (f r.p)

def rich : List Row → Nat → Bool
  | [], v => !(Nat.beq v 0)
  | r::rs, v =>
    rich rs (Nat.land v r.col) && rich rs (Nat.land v (Nat.xor v r.col))

variable {d : Data} {c : Color} {v j z p x y : Nat} {b : Bool} {rs : List Row}
  {f : Nat → Nat}

theorem rich_sound (h : rich rs v = true) (f : Nat → Nat) :
    ∃ j, Has v j ∧ Aligned j f rs := by
  induction rs generalizing v with
  | nil =>
    rw [rich,Bool.not_eq_true',Bool.eq_false_iff] at h
    have h : v ≠ 0 := fun hv => h (Nat.beq_eq.mpr hv)
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨i,hi,by simp [Aligned]⟩
  | cons r rs ih =>
    rw [rich,Bool.and_eq_true] at h
    cases he : oddBit (f r.p) with
    | false =>
      obtain ⟨i,hi,ha⟩ := ih h.2
      change (v &&& (v ^^^ r.col)).testBit i = true at hi
      rw [Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [he]
        have ht := hi.2
        simp [hi.1] at ht
        exact ht
      · exact ha s hs
    | true =>
      obtain ⟨i,hi,ha⟩ := ih h.1
      change (v &&& r.col).testBit i = true at hi
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hi.2.trans he.symm
      · exact ha s hs

theorem Color.Fits.move (h : c.Fits x b) (e : x ≡ y [MOD c.q]) : c.Fits y b := by
  unfold Color.Fits at *
  rwa [← show x%c.q = y%c.q from e]

theorem Color.Good.step (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) : c.Fits (p*z) (Bool.xor (flag c.flips p) b) := by
  have eq : z % c.q ≡ z [MOD c.q] := Nat.mod_mod z c.q
  exact (h.2.2 p hp ho _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) b
    (by cases b <;> simp) (hz.move eq.symm)).move (eq.mul_left p)

theorem Color.Good.steps (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) (n : Nat) :
    c.Fits (p^n*z) (bif flag c.flips p then Bool.xor (oddBit n) b else b) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; cases flag c.flips p <;> cases b <;> exact hz
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    have hi := h.step hp ho ih
    have hn : oddBit (n+1) = !(oddBit n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [oddBit,Nat.beq_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
      change (n+1)%2 = 1 ↔ ¬ n%2 = 1
      omega
    rw [hn]
    generalize flag c.flips p = t at hi ⊢
    generalize oddBit n = w at hi ⊢
    cases t <;> cases w <;> cases b <;> exact hi

theorem Color.Good.product (h : c.Good d) (ha : Aligned j f rs)
    (hp : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ c.omitP) :
    c.Fits (pv f (primes rs)) ((parity c.flips rs).testBit j) := by
  induction rs with
  | nil =>
    simp only [primes,List.map_nil,pv,parity,Nat.zero_testBit]
    exact h.2.1
  | cons r rs ih =>
    have m := hp r (.head _)
    have ht := ih (fun s hs => ha s (.tail _ hs)) (fun s hs => hp s (.tail _ hs))
    have hl := h.steps m.1 m.2 ht (f r.p)
    rw [← ha r (.head _)] at hl
    change c.Fits (r.p^f r.p * pv f (primes rs)) _
    rw [parity]
    generalize flag c.flips r.p = u at hl ⊢
    cases u
    · exact hl
    · simp only [cond_true]
      change c.Fits _ ((r.col ^^^ parity c.flips rs).testBit j)
      rw [Nat.testBit_xor]
      exact hl

end LiftGrid11m

namespace LiftGrid11m

def aim (all v : Nat) (neg : Bool) : Nat := bif neg then v else Nat.xor all v

def constrain (all : Nat) (left : Bool) (us : List Row) : List Row → Nat → Nat
  | [], m => m
  | p::ps, m => bif Nat.beq m 0 then 0 else
    constrain all left us ps
      (Nat.land m (aim all (parity p.color.flips us) (bif left then p.x else p.y)))

def Row.goal (r : Row) (d : Data) (left : Bool) (a : Nat) : Prop :=
  if left then a ≡ d.gap [MOD r.p] else 0 ≡ a + d.gap [MOD r.p]

def Row.Good (d : Data) (r : Row) : Prop :=
  r.p ∈ d.ps ∧ r.p ∣ d.base ∧ ¬r.p ∣ d.gap ∧ r.color.q = r.p ∧
  r.color.omitP = r.p ∧ r.color.Good d ∧
  ∀ a ∈ List.range r.p, ∀ b ∈ [false,true], r.color.Fits a b →
    ∀ left ∈ [false,true], r.goal d left a → b = (bif left then r.x else r.y)

structure Side (d : Data) (j : Nat) (f : Nat → Nat) (rs : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ rs, r.Good d ∧ 0 < f r.p
  bits : Aligned j f rs
  product : x = pv f (primes rs)

variable {d : Data} {r : Row} {all j x y v z p : Nat} {b left : Bool}
  {us vs rs : List Row} {f g : Nat → Nat}

theorem aim_bit (ha : Has all j) (v : Nat) (t : Bool) :
    (aim all v t).testBit j = (v.testBit j == t) := by
  cases t
  · change (all ^^^ v).testBit j = _
    rw [Nat.testBit_xor,show all.testBit j = true from ha]
    cases v.testBit j <;> rfl
  · change v.testBit j = _
    cases v.testBit j <;> rfl

theorem Has.aim_of (ha : Has all j) (h : v.testBit j = b) : Has (aim all v b) j := by
  unfold Has
  rw [aim_bit ha,h,beq_self_eq_true]

theorem Side.dvd (hx : Side d j f us x) (hr : r ∈ us) : r.p ∣ x := by
  rw [hx.product]
  exact active_dvd (List.mem_map.mpr ⟨_,hr,rfl⟩) (hx.sound r hr).2.ne'

theorem Side.fits {c : Color} (hx : Side d j f us x) (hc : c.Good d)
    (ho : ∀ r ∈ us, r.p ≠ c.omitP) :
    c.Fits x ((parity c.flips us).testBit j) := by
  rw [hx.product]
  exact hc.product hx.bits (fun r hr => ⟨(hx.sound r hr).1.1,ho r hr⟩)

theorem Row.Good.force (hr : r.Good d) (hc : r.goal d left x)
    (hx : Side d j f us x) :
    (parity r.color.flips us).testBit j = (bif left then r.x else r.y) := by
  obtain ⟨_,_,hgap,hq,ho,hv,hs⟩ := hr
  have ht : ¬r.p ∣ x := by
    intro hp
    apply hgap
    unfold Row.goal at hc
    split at hc
    · exact (hc.dvd_iff (dvd_refl _)).mp hp
    · exact (Nat.dvd_add_right hp).mp (Nat.modEq_zero_iff_dvd.mp hc.symm)
  have hd := hx.fits hv (fun s h he => ht ((he.trans ho) ▸ hx.dvd h))
  have he : x % r.p ≡ x [MOD r.p] := Nat.mod_mod _ _
  refine hs (x % r.p) (List.mem_range.mpr (Nat.mod_lt _ (hq ▸ hv.1))) _
    (by cases (parity r.color.flips us).testBit j <;> simp)
    (hd.move (by rw [hq]; exact he.symm)) left (by cases left <;> simp) ?_
  unfold Row.goal at hc ⊢
  split at hc <;> rename_i e <;> simp only [e,if_true]
  · exact he.trans hc
  · exact hc.trans (he.symm.add_right _)

theorem constrain_mem (ha : Has all j) (hx : Side d j f us x)
    (h : ∀ r ∈ rs, r.Good d ∧ r.goal d left x) (hz : Has z j) :
    Has (constrain all left us rs z) j := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    obtain ⟨hr,hg⟩ := h r (.head _)
    rw [constrain, show Nat.beq z 0 = false from
      Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun s hs => h s (.tail _ hs)) (hz.both (ha.aim_of (hr.force hg hx)))

theorem single_left (_hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ vs, r.Good d ∧ r.goal d true x := by
  intro r hr
  have h := (hy.sound r hr).1
  have hz := Nat.modEq_zero_iff_dvd.mpr (hy.dvd hr)
  refine ⟨h,?_⟩
  change x ≡ d.gap [MOD r.p]
  exact (hc.of_dvd h.2.1).trans (by simpa only [zero_add] using hz.add_right d.gap)

theorem single_right (hx : Side d j f us x) (_hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ us, r.Good d ∧ r.goal d false y := by
  intro r hr
  have h := (hx.sound r hr).1
  exact ⟨h,(Nat.modEq_zero_iff_dvd.mpr (hx.dvd hr)).symm.trans (hc.of_dvd h.2.1)⟩

end LiftGrid11m

namespace LiftGrid11m

def member (p : Nat) (us : List Row) : Bool := us.any fun q => Nat.beq p q.p
def away (p : Nat) (us vs : List Row) := !(member p us || member p vs)

def line (all : Nat) (us vs : List Row) (r : Row) (n : Bool) :=
  Nat.land (aim all (parity r.color.flips us) n) (aim all (parity r.color.flips vs) r.x)

/-- For a missing prime, neither side vanishes modulo that prime.
The modulus 3 determines both colors. The modulus 5 forbids a pair. -/
def Row.Pair (d : Data) (includeLine : Bool) (r : Row) : Prop :=
  r.Good d ∧ ∀ a ∈ List.range r.p, ∀ b ∈ List.range r.p,
    ∀ e ∈ [false,true], ∀ f ∈ [false,true], r.color.Fits a e → r.color.Fits b f →
      a ≡ b + d.gap [MOD r.p] →
      (if includeLine then e = r.y ∧ f = r.x else ¬ (e = r.x ∧ f = r.x))

def pairTest (all : Nat) (us vs : List Row) (r : Row) (incl : Bool) (v : Nat) :=
  bif away r.p us vs then
    Nat.land v (bif incl then line all us vs r r.y else Nat.xor all (line all us vs r r.x))
  else v

variable {d : Data} {r : Row} {all j x y v p : Nat} {b incl : Bool}
  {us vs : List Row} {f g : Nat → Nat}

theorem missing (h : member p us = false) : ∀ r ∈ us, r.p ≠ p := by
  intro r hr e
  have hm : member p us = true := List.any_eq_true.mpr ⟨r,hr,Nat.beq_eq.mpr e.symm⟩
  exact Bool.noConfusion (h.symm.trans hm)

theorem line_bit (ha : Has all j) :
    Has (line all us vs r b) j ↔
    (parity r.color.flips us).testBit j = b ∧ (parity r.color.flips vs).testBit j = r.x := by
  change (_ &&& _ : Nat).testBit j = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,aim_bit ha,aim_bit ha,beq_iff_eq,beq_iff_eq]

theorem Has.negative (ha : Has all j) (h : ¬Has v j) : Has (Nat.xor all v) j := by
  change (all ^^^ v).testBit j = true
  rw [Nat.testBit_xor,show all.testBit j = true from ha,show v.testBit j = false from Bool.eq_false_iff.mpr h]
  rfl

theorem pair_mem (ha : Has all j) (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hr : r.Pair d incl) (hv : Has v j) :
    Has (pairTest all us vs r incl v) j := by
  unfold pairTest
  cases he : away r.p us vs
  · exact hv
  rw [away,Bool.not_eq_true',Bool.or_eq_false_iff] at he
  obtain ⟨⟨_,hd,_,hq,ho,hv',_⟩,hrel⟩ := hr
  have pos : 0 < r.p := hq ▸ hv'.1
  have ex : x ≡ x % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have fx := hx.fits hv' (by rw [ho]; exact missing he.1)
  have fy := hy.fits hv' (by rw [ho]; exact missing he.2)
  have h := hrel _ (List.mem_range.mpr (Nat.mod_lt x pos)) _ (List.mem_range.mpr (Nat.mod_lt y pos))
    _ (by cases (parity r.color.flips us).testBit j <;> simp)
    _ (by cases (parity r.color.flips vs).testBit j <;> simp)
    (fx.move (by rw [hq]; exact ex)) (fy.move (by rw [hq]; exact ey))
    (ex.symm.trans ((hc.of_dvd hd).trans (ey.add_right _)))
  apply hv.both
  cases incl
  · exact ha.negative (fun e => h ((line_bit ha).mp e))
  · exact (line_bit ha).mpr h

end LiftGrid11m

namespace LiftGrid11m

structure Octet where
  two : Row
  low : Color
  high : Color

def tail8 (d : Data) (t : Nat) := (t + 8 - d.gap%8)%8
def low8 (d : Data) (t : Nat) := Nat.beq (tail8 d t % 4) 3
def high8 (d : Data) (t : Nat) :=
  Nat.beq (tail8 d t) 3 || Nat.beq (tail8 d t) 5

def expected (d : Data) (all b c t : Nat) :=
  Nat.land (aim all b (low8 d t)) (aim all c (high8 d t))

def octTest (d : Data) (all twos a b c : Nat) :=
  Nat.lor (expected d all b c 0)
    (Nat.lor (Nat.land (Nat.xor all twos) (expected d all b c 4))
      (Nat.land twos (Nat.lor (Nat.land a (expected d all b c 6))
        (Nat.land (Nat.xor all a) (expected d all b c 2)))))

def Octet.Good (d : Data) (o : Octet) :=
  o.two.p = 2 ∧ 8 ∣ d.base ∧
  o.low.Good d ∧ o.low.q = 8 ∧ o.low.omitP = 2 ∧ flag o.low.flips 2 = false ∧
  o.high.Good d ∧ o.high.q = 8 ∧ o.high.omitP = 2 ∧
  ∀ u ∈ List.range 8, ∀ v ∈ List.range 8, ∀ a ∈ [false,true], ∀ b ∈ [false,true], ∀ c ∈ [false,true],
    o.low.Fits u a → o.low.Fits v b → o.high.Fits v c →
    (0 ≡ v + d.gap [MOD 8] → b = low8 d 0 ∧ c = high8 d 0) ∧
    (4*u ≡ v + d.gap [MOD 8] → b = low8 d 4 ∧ c = high8 d 4) ∧
    (2*u ≡ v + d.gap [MOD 8] →
      b = low8 d (bif a then 6 else 2) ∧ c = high8 d (bif a then 6 else 2))

def Tail (two : Row) (us : List Row) : Prop :=
  ∃ ls, us = ls ++ [two] ∧ ∀ r ∈ ls, r.p ≠ 2

variable {d : Data} {o : Octet} {all j x y v t a b c : Nat}
  {us vs : List Row} {f g : Nat → Nat}

theorem parity_snoc {r : Row} (ht : flag t r.p = false) (ls : List Row) :
    parity t (ls++[r]) = parity t ls := by
  induction ls with
  | nil => simp only [List.nil_append,parity,ht,cond_false]
  | cons p ls ih => rw [List.cons_append,parity,parity,ih]

theorem expected_ok (ha : Has all j)
    (h : b.testBit j = low8 d t ∧ c.testBit j = high8 d t) :
    Has (expected d all b c t) j := (ha.aim_of h.1).both (ha.aim_of h.2)

theorem oct_mem (ho : o.Good d) (ha : Has all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail o.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (octTest d all o.two.col (parity o.low.flips us)
      (parity o.low.flips vs) (parity o.high.flips vs)) j := by
  obtain ⟨ls,rfl,hl⟩ := hl
  obtain ⟨h2,hd,c4,q4,s4,f4,c8,q8,s8,hh⟩ := ho
  let u := pv f (primes ls)
  have hm : o.two ∈ ls++[o.two] := by simp
  have hn : 0 < f 2 := h2 ▸ (hx.sound _ hm).2
  have he : o.two.col.testBit j = oddBit (f 2) := by rw [hx.bits _ hm,h2]
  have hx' : x = 2^f 2 * u := by
    rw [hx.product,primes,List.map_append,List.map_singleton,pv_snoc,h2]
    rfl
  have hu : o.low.Fits u ((parity o.low.flips ls).testBit j) := by
    apply c4.product (fun r h => hx.bits r (List.mem_append_left _ h))
    exact fun r h => ⟨(hx.sound r (List.mem_append_left _ h)).1.1,by rw [s4];exact hl r h⟩
  have hy4 := hy.fits c4 (by rw [s4];exact hr)
  have hy8 := hy.fits c8 (by rw [s8];exact hr)
  have eu : u ≡ u%8 [MOD 8] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y%8 [MOD 8] := (Nat.mod_mod _ _).symm
  obtain ⟨hz,hw,ht⟩ := hh _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) _
    (List.mem_range.mpr (Nat.mod_lt y (by decide)))
    _ (by cases (parity o.low.flips ls).testBit j <;> simp)
    _ (by cases (parity o.low.flips vs).testBit j <;> simp)
    _ (by cases (parity o.high.flips vs).testBit j <;> simp)
    (hu.move (by rw [q4]; exact eu)) (hy4.move (by rw [q4]; exact ey))
    (hy8.move (by rw [q8]; exact ey))
  have h := (hc.of_dvd hd).trans (ey.add_right _)
  rw [hx'] at h
  rw [parity_snoc (by rw [h2]; exact f4)]
  unfold octTest
  rcases (show f 2 = 1 ∨ f 2 = 2 ∨ 3 ≤ f 2 by omega) with h1 | h2' | h3
  · rw [h1] at he h
    have hi : Has o.two.col j := he
    have e := ht ((eu.symm.mul_left 2).trans h)
    apply Has.right
    apply Has.right
    apply hi.both
    cases hbit : (parity o.low.flips ls).testBit j <;> rw [hbit] at e
    · exact Has.right ((ha.negative (Bool.eq_false_iff.mp hbit)).both (expected_ok ha e)) _
    · exact Has.left ((show Has _ _ from hbit).both (expected_ok ha e)) _
  · rw [h2'] at he h
    have hi : ¬ Has o.two.col j := Bool.eq_false_iff.mp he
    exact Has.right (Has.left ((ha.negative hi).both
      (expected_ok ha (hw ((eu.symm.mul_left 4).trans h)))) _) _
  · have zero : 2^f 2*u ≡ 0 [MOD 8] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 h3) _)
    exact Has.left (expected_ok ha (hz (zero.symm.trans h))) _

end LiftGrid11m

namespace LiftGrid11m

abbrev Solver := List Nat → List Nat → Nat → Nat → Bool

def Safe (d : Data) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∈ us → Based d us a → Based d vs b →
    x = a * (pv f us)^2 → y = b * (pv g vs)^2 →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

/-- On each support the exponent is positive. Keep one copy for an
odd exponent or two for an even exponent, then halve the remainder. -/
def lowExp (f : Nat → Nat) (p : Nat) := if oddBit (f p) then 1 else 2
def halfExp (f : Nat → Nat) (p : Nat) := (f p - 1)/2

def walk (next : Nat → Nat → Bool) : List Row → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | r::rs, a, z =>
    Nat.beq z 0 ||
    let t := Nat.mul a r.p
    walk next rs t (Nat.land z r.col) &&
      walk next rs (Nat.mul t r.p) (Nat.land z (Nat.xor z r.col))

def drill (go : Solver) (us vs : List Row) (z : Nat) : Bool :=
  walk (fun a u => walk (fun b _ => go (primes us) (primes vs) a b) vs 1 u) us 1 z

variable {d : Data} {us vs rs : List Row} {a x y j z : Nat} {f g : Nat → Nat}

theorem low_high (hp : ∀ r ∈ rs, 0 < f r.p) :
    pv f (primes rs) = pv (lowExp f) (primes rs) * (pv (halfExp f) (primes rs))^2 := by
  induction rs with
  | nil => simp [primes,pv]
  | cons r rs ih =>
    have hi := ih (fun s h => hp s (.tail _ h))
    have h : f r.p = lowExp f r.p + halfExp f r.p * 2 := by
      have hn := hp r (.head _)
      unfold lowExp halfExp oddBit
      simp only [Nat.beq_eq]
      change f r.p = (if f r.p%2 = 1 then 1 else 2) + (f r.p-1)/2*2
      split <;> omega
    change r.p^f r.p * pv f (primes rs) =
      (r.p^lowExp f r.p * pv (lowExp f) (primes rs)) *
      (r.p^halfExp f r.p * pv (halfExp f) (primes rs))^2
    rw [hi,h,pow_add,pow_mul,mul_pow]
    ac_rfl

theorem Side.based (h : Side d j f us x) :
    Based d (primes us) (pv (lowExp f) (primes us)) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h.sound r hr).1.1,active_dvd hp (by unfold lowExp; split <;> decide)⟩

theorem walk_sound {next : Nat → Nat → Bool} (hal : Aligned j f rs) (hz : Has z j)
    (he : walk next rs a z = true) :
    ∃ t, Has t j ∧ next (a * pv (lowExp f) (primes rs)) t = true := by
  induction rs generalizing a z with
  | nil =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    exact ⟨z,hz,by simpa only [primes,List.map_nil,pv,mul_one] using he.resolve_left hz.ne⟩
  | cons r rs ih =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    have hh := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at hh
    have hr := hal r (.head _)
    have ht : Aligned j f rs := fun s h => hal s (.tail _ h)
    change ∃ t, Has t j ∧ next (a * (r.p^lowExp f r.p * pv (lowExp f) (primes rs))) t = true
    rw [← Nat.mul_assoc]
    cases e : oddBit (f r.p)
    · have hn : ¬ Has r.col j := Bool.eq_false_iff.mp (hr.trans e)
      rw [show lowExp f r.p = 2 by simp [lowExp,e],pow_two,← Nat.mul_assoc]
      exact ih ht (hz.both (hz.negative hn)) hh.2
    · rw [show lowExp f r.p = 1 by simp [lowExp,e],pow_one]
      exact ih ht (hz.both (show Has r.col j from hr.trans e)) hh.1

theorem drill_sound {go : Solver} (h : Safe d go)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (ht : 2 ∈ primes us)
    (hz : Has z j) (he : drill go us vs z = true) : False := by
  obtain ⟨t,hh,he'⟩ := walk_sound hx.bits hz he
  rw [one_mul] at he'
  obtain ⟨_,_,hv⟩ := walk_sound hy.bits hh he'
  rw [one_mul] at hv
  exact h ht hx.based hy.based
    (hx.product.trans (low_high (fun r hr => (hx.sound r hr).2)))
    (hy.product.trans (low_high (fun r hr => (hy.sound r hr).2))) hc hv

end LiftGrid11m

namespace LiftGrid11m

/-- The auxiliary character is used when a divisor of the gap forces
the product of the operands to be a square modulo that divisor. -/
def Color.Squares (d : Data) (c : Color) : Prop :=
  c.Good d ∧ c.q ∣ d.base ∧ c.q ∣ d.gap ∧ c.omitP ∉ d.ps ∧
    ∀ z ∈ List.range c.q, ¬ c.Fits (z*z) true

structure Seed where
  oct : Octet
  three : Row
  five : Row
  aux : Color
  all : Nat

def Seed.Good (d : Data) (s : Seed) :=
  s.oct.Good d ∧ s.three.Pair d true ∧ s.five.Pair d false ∧ s.aux.Squares d

def screen (d : Data) (s : Seed) (us vs : List Row) (z : Nat) :=
  let v := constrain s.all true us vs z
  bif Nat.beq v 0 then 0 else
  let v := constrain s.all false vs us v
  bif Nat.beq v 0 then 0 else
  let v := pairTest s.all us vs s.three true v
  let v := pairTest s.all us vs s.five false v
  bif Nat.beq v 0 then 0 else
  Nat.land v (octTest d s.all s.oct.two.col
    (parity s.oct.low.flips us) (parity s.oct.low.flips vs) (parity s.oct.high.flips vs))

def first (s : Seed) (rs : List Row) :=
  Nat.xor s.all (parity s.aux.flips rs)

variable {d : Data} {s : Seed} {rs us vs : List Row} {j z x y : Nat}
  {f g : Nat → Nat}

theorem pv_add (f g : Nat → Nat) (ps : List Nat) :
    pv (fun p => f p + g p) ps = pv f ps * pv g ps := by
  induction ps with
  | nil => simp [pv]
  | cons p ps ih =>
    rw [pv,pow_add,pv,pv,ih]
    ac_rfl

theorem first_mem (hs : s.Good d) (hp : primes rs = d.ps)
    (hc : pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base])
    (ha : Has s.all j) (hal : Aligned j (fun p => f p + g p) rs) :
    Has (first s rs) j := by
  obtain ⟨h,hd,hg,hout,hb⟩ := hs.2.2.2
  have hl : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ s.aux.omitP := by
    intro r hr
    have hm : r.p ∈ d.ps := hp ▸ (show r.p ∈ primes rs from List.mem_map.mpr ⟨_,hr,rfl⟩)
    exact ⟨hm,fun e => hout (e ▸ hm)⟩
  have hfit := h.product hal hl
  rw [hp,pv_add] at hfit
  have he : pv f d.ps ≡ pv g d.ps [MOD s.aux.q] := by
    simpa only [Nat.add_zero] using
      (hc.of_dvd hd).trans ((Nat.modEq_zero_iff_dvd.mpr hg).add_left (pv g d.ps))
  have ey : pv g d.ps ≡ pv g d.ps % s.aux.q [MOD s.aux.q] := (Nat.mod_mod _ _).symm
  apply ha.negative
  intro hbit
  rw [show (parity s.aux.flips rs).testBit j = true from hbit] at hfit
  exact hb _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) (hfit.move ((he.trans ey).mul ey))

theorem Has.nonempty (hz : Has z j) : Nat.beq z 0 = false :=
  Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h))

theorem screen_mem (hs : s.Good d) (ha : Has s.all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z j) :
    Has (screen d s us vs z) j := by
  have t := constrain_mem ha hx (single_left hx hy hc) hz
  have u := constrain_mem ha hy (single_right hx hy hc) t
  have w := pair_mem ha hx hy hc hs.2.2.1 (pair_mem ha hx hy hc hs.2.1 u)
  unfold screen
  dsimp only
  rw [t.nonempty,cond_false,u.nonempty,cond_false,w.nonempty,cond_false]
  exact w.both (oct_mem hs.1 ha hx hy hl hr hc)

end LiftGrid11m

namespace LiftGrid11m

/-- Split the odd primes by support. The first operand is the even one
and hence always uses the prime 2. -/
def visit (d : Data) (s : Seed) (go : Solver) :
    List Row → List Row → List Row → Nat → Bool
  | [], us, vs, z =>
    let m := screen d s us vs z
    Nat.beq m 0 || drill go us vs m
  | r::rs, us, vs, z =>
    visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) &&
    (visit d s go rs (r::us) vs z && visit d s go rs us (r::vs) z)

structure Part (d : Data) (j : Nat) (f : Nat → Nat) (rs us : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ us, r.Good d ∧ 0 < f r.p
  bits : Aligned j f us
  product : x = pv f (primes us) * pv f (primes rs)

variable {d : Data} {s : Seed} {go : Solver} {r : Row} {us vs rs : List Row}
  {x y z j : Nat} {f g : Nat → Nat}

theorem Part.finish (h : Part d j f [] us x) : Side d j f us x := by
  exact ⟨h.sound,h.bits,by simpa only [primes,List.map_nil,pv,mul_one] using h.product⟩

theorem Part.skip (h : Part d j f (r::rs) us x) (he : f r.p = 0) :
    Part d j f rs us x := by
  refine ⟨h.sound,h.bits,?_⟩
  have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
  rwa [he,pow_zero,one_mul] at ht

theorem Part.take (h : Part d j f (r::rs) us x) (hr : r.Good d)
    (he : f r.p ≠ 0) (hb : r.col.testBit j = oddBit (f r.p)) :
    Part d j f rs (r::us) x := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hr,Nat.pos_of_ne_zero he⟩
    · exact h.sound _ hq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact h.bits _ hq
  · have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
    change x = r.p^f r.p * pv f (primes us) * pv f (primes rs)
    rw [ht]
    ac_rfl

theorem Tail.cons (h : Tail s.oct.two us) (hr : r.p ≠ 2) : Tail s.oct.two (r::us) := by
  obtain ⟨ls,rfl,h⟩ := h
  refine ⟨r::ls,rfl,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hr
  · exact h _ ht

theorem visit_sound (hs : s.Good d) (hg : Safe d go) (ha : Has s.all j)
    (hc : x ≡ y + d.gap [MOD d.base])
    (hp : ∀ r ∈ rs, r.Good d ∧ r.p ≠ 2 ∧ (f r.p = 0 ∨ g r.p = 0))
    (hal : Aligned j (fun p => f p + g p) rs)
    (hx : Part d j f rs us x) (hy : Part d j g rs vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hz : Has z j) (he : visit d s go rs us vs z = true) : False := by
  induction rs generalizing us vs z with
  | nil =>
    have hm := screen_mem hs ha hx.finish hy.finish hl hr hc hz
    have ht : 2 ∈ primes us := by
      obtain ⟨ls,rfl,_⟩ := hl
      exact List.mem_map.mpr ⟨_,by simp,hs.1.1⟩
    rw [visit,Bool.or_eq_true,Nat.beq_eq] at he
    exact drill_sound hg hx.finish hy.finish hc ht hm (he.resolve_left hm.ne)
  | cons r rs ih =>
    have h := hp r (.head _)
    have ht : ∀ u ∈ rs, u.Good d ∧ u.p ≠ 2 ∧ (f u.p = 0 ∨ g u.p = 0) :=
      fun u hu => hp u (.tail _ hu)
    have hs' : Aligned j (fun p => f p + g p) rs := fun t h => hal t (.tail _ h)
    have hb : r.col.testBit j = oddBit (f r.p + g r.p) := hal _ (.head _)
    rw [visit,Bool.and_eq_true,Bool.and_eq_true] at he
    by_cases hf : f r.p = 0
    · by_cases hh : g r.p = 0
      · rw [hf,hh] at hb
        exact ih ht hs' (hx.skip hf) (hy.skip hh) hl hr
          (hz.both (ha.negative (Bool.eq_false_iff.mp hb))) he.1
      · rw [hf,Nat.zero_add] at hb
        have hnr : ∀ u ∈ r::vs, u.p ≠ 2 := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h.2.1
          · exact hr _ hu
        exact ih ht hs' (hx.skip hf) (hy.take h.1 hh hb) hl hnr hz he.2.2
    · have hh := h.2.2.resolve_left hf
      rw [hh,Nat.add_zero] at hb
      exact ih ht hs' (hx.take h.1 hf hb) (hy.skip hh) (hl.cons h.2.1) hr hz he.2.1

theorem branch
    (skip : visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) = true)
    (left : visit d s go rs (r::us) vs z = true)
    (right : visit d s go rs us (r::vs) z = true) :
    visit d s go (r::rs) us vs z = true := by
  rw [visit,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨skip,left,right⟩

def Prepared (d : Data) (s : Seed) (rs : List Row) :=
  s.Good d ∧ s.oct.two.Good d ∧ (∀ r ∈ rs, r.Good d ∧ r.p ≠ 2) ∧
    rich (s.oct.two::rs) s.all = true

theorem exhaust (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (h2 : f 2 ≠ 0) (hd : ∀ p ∈ d.ps, f p = 0 ∨ g p = 0) :
    ¬ pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base] := by
  intro hc
  obtain ⟨hs,ht,hr,hm⟩ := hv
  obtain ⟨i,ha,hi⟩ := rich_sound hm (fun p => f p + g p)
  have hz := first_mem hs hp hc ha hi
  have hn : f s.oct.two.p ≠ 0 := by rwa [hs.1.1]
  have hy : g s.oct.two.p = 0 := (hd _ ht.1).resolve_left hn
  have px : Part d i f (s.oct.two::rs) [] (pv f d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have py : Part d i g (s.oct.two::rs) [] (pv g d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have hb : s.oct.two.col.testBit i = oddBit (f s.oct.two.p + g s.oct.two.p) := hi _ (.head _)
  rw [hy,Nat.add_zero] at hb
  exact visit_sound hs hg ha hc
    (fun r h => ⟨(hr r h).1,(hr r h).2,hd _ (hr r h).1.1⟩) (fun r h => hi r (.tail _ h))
    (px.take ht hn hb) (py.skip hy) ⟨[],rfl,by simp⟩ (by simp) hz he

end LiftGrid11m

namespace LiftGrid11m

instance fitsDec (c : Color) (x : Nat) (b : Bool) : Decidable (c.Fits x b) := by
  unfold Color.Fits Has
  infer_instance

instance colorDec (c : Color) (d : Data) : Decidable (c.Good d) := by
  unfold Color.Good
  infer_instance

instance goalDec (r : Row) (d : Data) (b : Bool) (x : Nat) : Decidable (r.goal d b x) := by
  unfold Row.goal
  infer_instance

instance rowDec (r : Row) (d : Data) : Decidable (r.Good d) := by
  unfold Row.Good
  infer_instance

instance pairDec (r : Row) (d : Data) (b : Bool) : Decidable (r.Pair d b) := by
  unfold Row.Pair
  infer_instance

instance sqDec (c : Color) (d : Data) : Decidable (c.Squares d) := by
  unfold Color.Squares
  infer_instance

instance octDec (o : Octet) (d : Data) : Decidable (o.Good d) := by
  unfold Octet.Good
  infer_instance

end LiftGrid11m

namespace LiftGrid11m

/-- Preconditions shared by all the lifting stages. -/
def EvenData (d : Data) :=
  16 ∣ d.base ∧ d.gap % 2 = 1

variable {d : Data} {a b k m x y p : Nat} {us vs : List Nat} {f g : Nat → Nat}

theorem right_odd (hd : EvenData d) (he : 2 ∈ us)
    (ha : Based d us a) (hx : x = a * (pv f us)^k)
    (hy : y = b * (pv g vs)^k) (hc : x ≡ y + d.gap [MOD d.base]) : ¬2 ∣ b := by
  have h2 : 2 ∣ d.base := dvd_trans (by decide : 2 ∣ 16) hd.1
  have h : 2 ∣ x := hx.symm ▸ dvd_mul_of_dvd_left (ha 2 he).2 _
  have hv : 2 ∣ y + d.gap := (hc.dvd_iff h2).mp h
  intro hb
  have h' : 2 ∣ y := hy.symm ▸ dvd_mul_of_dvd_left hb _
  have he' := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h').mp hv)
  exact Nat.zero_ne_one (he'.symm.trans hd.2)

/-- Before lifting from period 2 to 6, independently try lifting to 4.
Modulo 16 an even number times a square has only three possibilities. -/
def switch16 (p : Nat) := bif Nat.beq (Nat.mod (Nat.pow (Nat.mod p 16) 2) 16) 9 then 1 else 0

def admits16 (a v : Nat) := Nat.beq (Nat.mod v 16) 0 ||
  (Nat.beq (Nat.mod v 16) (Nat.mod a 16) ||
   Nat.beq (Nat.mod v 16) (Nat.mod (Nat.mul 4 a) 16))

def screen16 (d : Data) (us vs : List Nat) (a b : Nat) :=
  let B := rightSide 2 us vs switch16
  Nat.lor (bif admits16 a (Nat.add b d.gap) then B.x else 0)
    (bif admits16 a (Nat.add (Nat.mul b 9) d.gap) then B.y else 0)

theorem square16 (ha : 2 ∣ a) (u : Nat) :
    admits16 a (a * u^2) = true := by
  have e : a%16 * (u%16)^2 ≡ a*u^2 [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul
      ((show u%16 ≡ u [MOD 16] from Nat.mod_mod _ _).pow _)
  have ho : 2 ∣ a%16 :=
    ((show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).dvd_iff (by decide)).mpr ha
  have h : ∀ t ∈ List.range 16, ∀ w ∈ List.range 16,
      2 ∣ t → admits16 t (t*w^2) = true := by decide +kernel
  have hr := h _ (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) ho
  have eq : 4*(a%16) ≡ 4*a [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul_left _
  unfold admits16 at *
  change (Nat.beq (a%16*(u%16)^2%16) 0 ||
    (Nat.beq (a%16*(u%16)^2%16) (a%16%16) ||
     Nat.beq (a%16*(u%16)^2%16) (4*(a%16)%16))) = true at hr
  rw [show a%16*(u%16)^2%16 = a*u^2%16 from e,Nat.mod_mod,show 4*(a%16)%16 = 4*a%16 from eq] at hr
  exact hr

theorem screen16_mem (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (he : 2 ∈ us) (ha : Based d us a) (hb : Based d vs b)
    (hx : x = a * (pv f us)^2) (hy : y = b * (pv g vs)^2)
    (hc : x ≡ y + d.gap [MOD d.base]) : Has (screen16 d us vs a b) (pos 2 us vs f g) := by
  have nod := right_odd hd he ha hx hy hc
  have hs : y ≡ b * 9^(shade 2 g switch16 vs) [MOD 16] := by
    rw [hy]
    apply rotated (by decide)
    intro p h
    obtain ⟨h',hd'⟩ := hb p h
    exact (hp p h' (fun e => nod (e ▸ hd'))).mul_left _
  have h := (hc.of_dvd hd.1).trans (hs.add_right d.gap)
  have hi := square16 (ha 2 he).2 (pv f us)
  rw [← hx] at hi
  have ht : admits16 a (b * 9^(shade 2 g switch16 vs) + d.gap) = true := by
    unfold admits16 at *
    change x.mod 16 = Nat.mod _ 16 at h
    rw [h] at hi
    exact hi
  have hm : Base 2 := Or.inl rfl
  have hu : ∀ p ∈ us, 0 < 2 := fun _ _ => by decide
  have hv : ∀ p ∈ vs, switch16 p < 2 := by
    intro p _
    unfold switch16
    cases Nat.beq ((p.mod 16).pow 2 |>.mod 16) 9 <;> decide
  have hside := (sides_mem hm f g (t := fun _ => 0) hu hv).2
  have he' := shade_lt hm g switch16 vs
  unfold screen16
  rcases (show shade 2 g switch16 vs = 0 ∨ shade 2 g switch16 vs = 1 by omega) with hs' | hs'
  · rw [hs',pow_zero,mul_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add b d.gap) = true from ht]
    exact hside.left _
  · rw [hs',pow_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add (Nat.mul b 9) d.gap) = true from ht]
    exact hside.right _

end LiftGrid11m

namespace LiftGrid11m

def stopMask (r : Rule) (p : Nat) : Nat := bif Nat.beq p r.t then 1 else 0

def ready (m : Nat) (us vs : List Nat) (u v : Nat → Nat) (c : Nat) :=
  pick m (width m us vs) c (leftSide m us vs u) (rightSide m us vs v)

def board (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  let c := r.code m a b
  bif Nat.beq r.t 0 then ready m us vs r.mark r.mark c else
  bif r.bad a then
    bif r.bad b then ready m us vs (stopMask r) (stopMask r) c
    else ready m us vs (stopMask r) r.mark c
  else bif r.bad b then ready m us vs r.mark (stopMask r) c else ready m us vs r.mark r.mark c

def flatTag (r : Rule) (a : Nat) :=
  bif Nat.beq r.h 1 && Nat.beq r.s r.q then Nat.mod a r.q
  else Nat.mod (r.value a) r.s

def shortCode (r : Rule) (a b : Nat) :=
  bif Nat.beq r.s 0 then r.code 2 a b else
  bif Nat.beq r.tags 0 then
    Nat.mod (Nat.shiftRight r.bits (Nat.mul 4 (Nat.add (Nat.mul (flatTag r a) r.s) (flatTag r b)))) 16
  else r.code 2 a b

/-- In the binary stages, use a tape containing all 16 possible
unions. For the powers of two only the first operand can vanish. -/
def plate (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  bif Nat.beq m 2 then
    bif Nat.beq r.t 0 then ready 2 us vs r.mark r.mark (shortCode r a b) else
    bif Nat.beq r.t 2 then ready 2 us vs (stopMask r) r.mark (shortCode r a b) else
    board m us vs a b r
  else board m us vs a b r

variable {r : Rule} {m k a b x y z : Nat} {us vs : List Nat} {d : Data}
  {f g : Nat → Nat}

theorem flatTag_eq (ht : r.tags = 0) (a : Nat) :
    flatTag r a = r.tag (r.value a) := by
  unfold flatTag Rule.tag
  rw [ht]
  have hh : Nat.beq 0 0 = true := rfl
  rw [hh,cond_true]
  cases he : (Nat.beq r.h 1 && Nat.beq r.s r.q)
  · rfl
  · rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at he
    rw [Rule.value_eq,he.1,he.2,pow_one]
    exact (Nat.mod_mod _ _).symm

theorem shortCode_eq (r : Rule) (a b : Nat) : shortCode r a b = r.code 2 a b := by
  unfold shortCode
  cases hs : Nat.beq r.s 0
  · cases ht : Nat.beq r.tags 0
    · rfl
    · unfold Rule.code Rule.raw
      rw [hs,flatTag_eq (Nat.beq_eq.mp ht),flatTag_eq (Nat.beq_eq.mp ht)]
      rfl
  · rfl

theorem board_eq (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :
    board m us vs a b r = mask m us vs a b r := by
  unfold board mask Rule.tone
  cases ht : Nat.beq r.t 0
  · cases r.bad a <;> cases r.bad b <;> rfl
  · have h (v : Nat) : r.bad v = false := by unfold Rule.bad; rw [ht]; rfl
    rw [h a,h b]
    rfl

theorem plate_eq (ha : 2 ∣ a) (hb : ¬2 ∣ b) (m : Nat) (us vs : List Nat) (r : Rule) :
    plate m us vs a b r = mask m us vs a b r := by
  unfold plate
  rw [shortCode_eq]
  cases hm : Nat.beq m 2
  · exact board_eq _ _ _ _ _ _
  · rw [Nat.beq_eq] at hm
    subst m
    simp only [cond_true]
    rw [← board_eq]
    unfold board
    cases ht : Nat.beq r.t 0
    · cases hu : Nat.beq r.t 2
      · rfl
      · have h : r.t = 2 := Nat.beq_eq.mp hu
        have hl : r.bad a = true := Rule.bad_eq.mpr (by rw [h];exact ⟨by decide,ha⟩)
        have hr : r.bad b = false :=
          Bool.eq_false_iff.mpr (fun e => hb (h ▸ (Rule.bad_eq.mp e).2))
        rw [hl,hr]
        rfl
    · rfl

end LiftGrid11m

namespace LiftGrid11m

abbrev Gate := List Nat → List Nat → Nat → Nat → Nat

/-- A gate retains every possible digit vector. A solver returns true
only for a branch without solutions. -/
def Keeps (d : Data) (k m : Nat) (gate : Gate) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∈ us → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → Has (gate us vs a b) (pos m us vs f g)

def Solves (d : Data) (k : Nat) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∈ us → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

def sweep (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, [r] => Nat.land z (plate m us vs a b r)
  | z, r::t::rs =>
    let v := Nat.land (Nat.land z (plate m us vs a b r)) (plate m us vs a b t)
    bif Nat.beq v 0 then 0 else sweep m us vs a b v rs

variable {d : Data} {us vs : List Nat} {k m a b x y z : Nat} {f g : Nat → Nat}
  {rs : List Rule} {gate : Gate} {go : Solver}

theorem sweep_mem (he : 2 ∣ a) (ho : ¬2 ∣ b)
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sweep m us vs a b z rs) (pos m us vs f g) := by
  have step (r : Rule) (h : r.Good d k m) {w : Nat} (hw : Has w (pos m us vs f g)) :
      Has (Nat.land w (plate m us vs a b r)) (pos m us vs f g) := by
    rw [plate_eq he ho]
    have hs := sieve_mem (rs := [r]) hm (by simpa only [List.forall_mem_singleton] using h)
      hu hv hx hy hc hw
    rw [sieve,hw.nonempty,cond_false] at hs
    exact hs
  induction z,rs using sweep.induct m us vs a b with
  | case1 z => exact hz
  | case2 z r => exact step r (hr r (.head _)) hz
  | case3 z r t rs v hzero =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    exact (h.ne (Nat.beq_eq.mp hzero)).elim
  | case4 z r t rs v _ ih =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    rw [sweep,h.nonempty,cond_false]
    exact ih (fun a h => hr a (.tail _ (.tail _ h))) h

theorem full_gate (hd : EvenData d) (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r) :
    Keeps d k m (fun us vs a b => sweep m us vs a b (full (width m us vs)) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem (hu 2 he).2 (right_odd hd he hu hx hy hc) hm hr hu hv hx hy hc
    (full_has (pos_lt hm f g))

theorem four_gate (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (hr : ∀ r ∈ rs, Rule.Good d 2 2 r) :
    Keeps d 2 2 (fun us vs a b => sweep 2 us vs a b (screen16 d us vs a b) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem (hu 2 he).2 (right_odd hd he hu hx hy hc) (.inl rfl) hr hu hv hx hy hc
    (screen16_mem hd hp he hu hv hx hy hc)

theorem Solves.stop (h : Keeps d k m gate) :
    Solves d k (fun us vs a b => Nat.beq (gate us vs a b) 0) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact (h he hu hv hx hy hc).ne (Nat.beq_eq.mp halt)

theorem Solves.lift (hm : Base m) (h : Keeps d k m gate) (next : Solves d (k*m) go) :
    Solves d k (fun us vs a b => check m k us vs a b (gate us vs a b) (go us vs)) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact next he hu.next hv.next (higher hx m) (higher hy m)
    hc (check_has hm (h he hu hv hx hy hc) halt)

theorem Solves.precheck (h : Keeps d 2 2 gate) (next : Solves d 2 go) :
    Safe d (fun us vs a b => Nat.beq (gate us vs a b) 0 || go us vs a b) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  rw [Bool.or_eq_true,Nat.beq_eq] at halt
  exact next he hu hv hx hy hc (halt.resolve_left (h he hu hv hx hy hc).ne)

end LiftGrid11m

namespace LiftGrid11m

variable {d : Data} {s : Seed} {go : Solver} {rs : List Row} {x y n M D : Nat}

theorem product_form {ps : List Nat} (hd : ps.Nodup) (hs : ps.toFinset = n.primesBelow)
    (hx : x ∈ n.smoothNumbers) : pv x.factorization ps = x := by
  have hp : x.factorization.support ⊆ ps.toFinset := by
    rw [hs,Nat.support_factorization]
    exact Nat.primeFactors_subset_of_mem_smoothNumbers hx
  calc
    _ = ∏ p ∈ ps.toFinset, p^x.factorization p := by
      rw [List.prod_toFinset _ hd]
      clear hd hs hp
      induction ps with
      | nil => simp [pv]
      | cons p ps ih => simp only [pv,List.map_cons,List.prod_cons,ih]
    _ = ∏ p ∈ x.factorization.support, p^x.factorization p := by
      symm
      apply Finset.prod_subset hp
      intro p _ h
      rw [Finsupp.notMem_support_iff.mp h,pow_zero]
    _ = x := Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_mem_smoothNumbers hx)

/-- A common prime factor would divide both the modulus and the gap.
This justifies the three support branches at each odd prime. -/
theorem universal
    (hd : d.ps.Nodup) (hs : d.ps.toFinset = n.primesBelow)
    (ha : ∀ p ∈ d.ps, p ∣ d.base ∧ ¬p ∣ d.gap)
    (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (hx : x ∈ n.smoothNumbers) (hy : y ∈ n.smoothNumbers) (ht : 2 ∣ x) :
    ¬ x ≡ y + d.gap [MOD d.base] := by
  intro hc
  have h2 := Nat.prime_two.factorization_pos_of_dvd (Nat.ne_zero_of_mem_smoothNumbers hx) ht
  have dis : ∀ p ∈ d.ps, x.factorization p = 0 ∨ y.factorization p = 0 := by
    intro p h
    by_cases hpx : p ∣ x
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpy
      obtain ⟨hbase,hgap⟩ := ha p h
      exact hgap ((Nat.dvd_add_right hpy).mp ((hc.dvd_iff hbase).mp hpx))
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd hpx)
  apply exhaust hp hv hg he h2.ne' dis
  rw [product_form hd hs hx,product_form hd hs hy]
  exact hc

theorem reverse_gap (hd : D ≤ M) (h : x ≡ y + D [MOD M]) : y ≡ x + (M-D) [MOD M] := by
  have he := h.add_right (M-D)
  rw [Nat.add_assoc,Nat.add_sub_of_le hd] at he
  exact (show y ≡ y+M [MOD M] from (Nat.add_mod_right _ _).symm).trans he.symm

end LiftGrid11m

namespace ElevenNeg
open LiftGrid11m

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], 321825561778187944979251369303890619750303869436803926861903244739202918484090540990326143155440753805160464630487333,
  321825561778187944979251369303890619750303869436803926861903244739202918484090540990326143155440753805160464681779520⟩

def r2 : Row := ⟨2, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  ⟨2, 2, 0x0, 0x2, 0x0⟩, false, false⟩

def r3 : Row := ⟨3, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  ⟨3, 3, 0x20820824, 0x2, 0x4⟩, false, true⟩

def r5 : Row := ⟨5, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  ⟨5, 5, 0x82208c, 0x12, 0xc⟩, true, true⟩

def r7 : Row := ⟨7, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  ⟨7, 7, 0x800a2028, 0x16, 0x68⟩, true, false⟩

def r11 : Row := ⟨11, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  ⟨11, 11, 0x200a2084, 0x23a, 0x5c4⟩, true, false⟩

def r13 : Row := ⟨13, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  ⟨13, 13, 0x800808a4, 0x161a, 0x9e4⟩, true, true⟩

def r17 : Row := ⟨17, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  ⟨17, 17, 0xa08008a8, 0x1a316, 0x5ce8⟩, false, false⟩

def r19 : Row := ⟨19, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  ⟨19, 19, 0xa000200c, 0x30af2, 0x4f50c⟩, false, true⟩

def r23 : Row := ⟨23, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  ⟨23, 23, 0xa08a0, 0x5335e, 0x7acca0⟩, true, false⟩

def r29 : Row := ⟨29, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨29, 29, 0x800a080c, 0x13d122f2, 0xc2edd0c⟩, true, true⟩

def r31 : Row := ⟨31, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨31, 31, 0x20822808, 0x121d47b6, 0x6de2b848⟩, false, true⟩

def odds : List Row := [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31]

def seed : Seed :=
  ⟨⟨r2, ⟨8, 2, 0x80880888, 0x22, 0x88⟩, ⟨8, 2, 0x20082828, 0x82, 0x28⟩⟩,
   r3, r5, ⟨1, 0, 0x0, 0x1, 0x0⟩,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩

theorem prime_list : primes (seed.oct.two::odds) = data.ps := by rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem prepared : Prepared data seed odds := by
  unfold Prepared Seed.Good
  decide +kernel

theorem evenData : EvenData data := by unfold EvenData; decide +kernel

theorem roots16 : ∀ p ∈ data.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16] := by
  decide +kernel

def t4_5 : Rule := ⟨5, 1, 0, 4, 0x82208c, 0x0, 5, 0x0, 0x42810200851004a814200c300⟩
def t4_13 : Rule := ⟨13, 3, 0, 12, 0x800808a4, 0x0, 9, 0x0, 0x20080d07500000000000000000010040e0ba000000000d0070b0e0000000000e00b070d0c00300000⟩
def t4_17 : Rule := ⟨17, 4, 0, 16, 0xa08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t4_29 : Rule := ⟨29, 7, 0, 28, 0x800a080c, 0x0, 10, 0x0, 0xff0000ff00fd00007f500000000000000000000000000000000000000000fe0000bfa0ff0000ff000c0000300⟩
def t4_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0xeffb50ffff00ffff00dff7a0300c0⟩

def stage4 : List Rule := [t4_5, t4_13, t4_17, t4_29, t4_41]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass4 : ∀ r ∈ stage4, Rule.Good data 2 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate4 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := screen16 data us vs a b
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_5.mark) (rightSide 2 us vs t4_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_13.mark) (rightSide 2 us vs t4_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 13) 3) 13) 9) 9) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 13) 3) 13) 9)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_17.mark) (rightSide 2 us vs t4_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_29.mark) (rightSide 2 us vs t4_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_41.mark) (rightSide 2 us vs t4_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric4 : Keeps data 2 2 gate4 := by
  have e : gate4 = fun us vs a b => sweep 2 us vs a b (screen16 data us vs a b) stage4 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact four_gate evenData roots16 pass4 he hu hv hx hy hc

def t6_7 : Rule := ⟨7, 1, 0, 4, 0x880024, 0x80020808, 7, 0x0, 0x8001100200800c9200044008020022488610022220020002000600081001124145000604400400014500220600200000000380001f8000⟩
def t6_9 : Rule := ⟨9, 1, 3, 4, 0x20000884, 0x80802020, 9, 0x0, 0x50800010a00000a8000000126000025800004903c0000e080000780000000540000142000042800000049800009280001242380001c800000720000002140000150000050800000026800004b000009207000038000000e00000⟩
def t6_13 : Rule := ⟨13, 2, 0, 3, 0x2080080c, 0xa0080, 13, 0x0, 0xa00207020000000005007000e1240000000000000000000000000000008400446200000000042046008c24a42003206800000000218d00020c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140040a84000000000a00a801504925001123400000000028e800106000000000000000000000000000000012800890a400000000145480011401c0000e00000000000007000000000⟩
def t6_19 : Rule := ⟨19, 3, 0, 7, 0x2002c, 0x20802000, 13, 0x0, 0x1a2a500000b42a8022c00000015200388780000273c001890000001839200000000000000000000000000000000000000000000000000000000000d1d0800005a87001160000000e800550d400004aea001520000001462480000000000000000000000000000298d40000252a300194000000468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002382b0000247580039000000031524070000001c0000007000000000000⟩
def t6_31 : Rule := ⟨31, 5, 0, 25, 0xa0088, 0x2820, 9, 0x0, 0x18fad1f95600f8801aa00be3cfcade004bc019b24d5de8bd8f003d400d1803755deb5ac00b7003b6480000000000000000000073ea6767500770014e00000000000000000000001f3aee5ed4005f005d925c00001c00001c0000000⟩
def t6_37 : Rule := ⟨37, 6, 0, 26, 0x20004, 0x820a8, 14, 0x0, 0x7f79fe7fc0067c00000000000009f803db1ab7a8c017d00000000000001a892def3fddf9005dc00000000000003f803eca9db95401be00000000000002944900000000000000000000000000000002f7d7eefe800ef000000000000017e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed9d1bf0e003ec0000000000000d0c9000380001c0000000000000000038000⟩
def t6_43 : Rule := ⟨43, 7, 0, 36, 0x80880028, 0x20022080, 8, 0x0, 0xf3f77f8ef004fef692d5ef9ebf60057b6e00ebfbbf577002ff7a49af5f757ed003d6de00000000000000000000e7fcff39f001fdfd247abeebddb006adbe000001c0038000038000⟩
def t6_73 : Rule := ⟨73, 12, 0, 64, 0xa0082004, 0x800820, 10, 0x0, 0xfafec0000bf77c01af7fc937eff00003effb007fbbe00000000000000000000000000000000000000000000000ef7f40000ddfbc00f7bfa4affbf00003dffe007f7ee0000000000000000000000003d7fe00001fbf70057f7e497fdfc0000efff401fbf780380000000070000001c0000⟩
def t6_61 : Rule := ⟨61, 10, 0, 47, 0x20a4, 0xa00a0000, 9, 0x0, 0xe5ae7fe57ffffa480000ab6abfeb5ffffc9200007ffffffffffffe000000316f1ff97bffff9200001fffffffffffff8000000fffffffffffffc0000000e00e00e00000000⟩
def t6_109 : Rule := ⟨109, 18, 0, 63, 0x200020a8, 0x80000800, 10, 0x0, 0x1ff007fdfffffd803bf240000000000000000000000001ff007fefffffe803de92003fc01dff7feefe00fe80001ff007ff7fffff003ee49006fc01f7efff9fe00fd8000000000000000000000000005fc01effbff77e00ff00001c0000e00007000000000⟩
def t6_67 : Rule := ⟨67, 11, 0, 37, 0x8a2004, 0xa0000880, 16, 0x0, 0x7fffa00000000000007ffde00007fefe00007fffe00000000000007fffe00007fffe49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc00000000000007ffee00007ff7e00007fffe00000000000007fffe00007fffe92000000000000000000000000000000000000000000000000000000000000000000000000007fff600000000000007ffbe00007fdfe00007fffe00000000000007fffe00007ffff24000e000000000000000001c0000007000000⟩
def t6_79 : Rule := ⟨79, 13, 0, 23, 0x200c, 0xa08808a0, 10, 0x0, 0x1ff007ffefffdf803fc000000000000000000000000001ff007ffbfff7f803f600007fc01ffffffffe00ffa4801ff007ffdfffbf803fa00007fc01ffffffffe00ffc900000000000000000000000007fc01ffffffffe00ff9240007007000038000000000⟩
def t6_97 : Rule := ⟨97, 16, 0, 35, 0xa00020ac, 0x820800, 11, 0x0, 0x1fedfffc0000fbffffe4900003f6ffff80001dfffffe4800007ffffff00003ffffff800000000000000000000000000000000000000000000000000000003fb7fff80001efffffd2400007ffffff00003ffffff8000000ffffffe00007ffffff000000007e000000001c0000000⟩
def t6_139 : Rule := ⟨139, 23, 0, 96, 0x20082804, 0x800200a8, 10, 0x0, 0x1ffffefc0000fffdffc00007ffff7f00003ffeffe80001ffffffc0000fffffff24000000000000000000000000000000000000000000000007fffeff00003ffdffd80001ffffffc0000ffffffe92007ffffff00003ffffff92400071c0000000e00000000⟩
def t6_157 : Rule := ⟨157, 26, 0, 12, 0xa0828, 0x80002000, 10, 0x0, 0x7ffffffffffffe000000001fffffffffffff8000000007ffffefffdfffa920000001fffffffffffff8000000007ffffdfffbfff7240000001fffffdfffbfff1240000000000038007000e00⟩
def t6_223 : Rule := ⟨223, 37, 0, 183, 0x80880008, 0x20000820, 15, 0x0, 0x1ff007fff6000000001ffef801fe00000000000000000000000000000000000000007fc01fffe8000000007ffde00bf8000000ff803ffff000000000ffffc01ff2480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff007fffc000000001fffb8037e0000003fe00ffffc000000003ffff007fd2400000000000000000000000000000000000000ff803ffff000000000ffffc01ff9200001c0000e00000000000007000000000⟩
def t6_277 : Rule := ⟨277, 46, 0, 160, 0xa0000008, 0x8208a0, 14, 0x0, 0x3fc0000fdfffbfff00003ff240000000000000000000000000000000000000000000000000000000000000000000001bf00003fdfffbffc0000ff9240000007fc0000fffffffff00003fe0000000017f00003fbfff7ffc0000ffa480000007fc0000fffffffff00003fe000000000000000000000000000000000000000000000000000000000000000000000001ff00003ffffffffc0000ff8000000007000000038007000000000000⟩

def stage6 : List Rule := [t6_7, t6_9, t6_13, t6_19, t6_31, t6_37, t6_43, t6_73, t6_61, t6_109, t6_67, t6_79, t6_97, t6_139, t6_157, t6_223, t6_277]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass6 : ∀ r ∈ stage6, Rule.Good data 2 3 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate6 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 3 us vs
  let z := full n
  let z := Nat.land z (board 3 us vs a b t6_7)
  let z := Nat.land z (board 3 us vs a b t6_9)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_13)
  let z := Nat.land z (board 3 us vs a b t6_19)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_31)
  let z := Nat.land z (board 3 us vs a b t6_37)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_43)
  let z := Nat.land z (board 3 us vs a b t6_73)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_61)
  let z := Nat.land z (board 3 us vs a b t6_109)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_67)
  let z := Nat.land z (board 3 us vs a b t6_79)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_97)
  let z := Nat.land z (board 3 us vs a b t6_139)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_157)
  let z := Nat.land z (board 3 us vs a b t6_223)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_277)
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric6 : Keeps data 2 3 gate6 := by
  have e : gate6 = fun us vs a b => sweep 3 us vs a b (full (width 3 us vs)) stage6 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inr rfl) pass6 he hu hv hx hy hc

def t12_16 : Rule := ⟨16, 1, 2, 9, 0x20082828, 0x0, 16, 0x0, 0x10000000200000030100000c0400a0a0a0b0a0a0a0a400030001000c0000200000001000000004030000010c0000002000000010000000070000000d0000000020000000100000030400000c0100505050705050505100030004000c0000100000002000000001030000040c0000001000000020000000030000000c000⟩
def t12_5 : Rule := ⟨5, 1, 0, 4, 0x82208c, 0x0, 5, 0x0, 0x42810200851004a814200c300⟩
def t12_13 : Rule := ⟨13, 1, 0, 12, 0x800808a4, 0x0, 13, 0x0, 0x2010000004080000100004000a80001004000200800014000200008004100200000084001200000004800210000004008200100004000280001004000200800010000200008000510200000080400300000000c00⟩
def t12_37 : Rule := ⟨37, 3, 0, 36, 0xa08a2024, 0x0, 24, 0x0, 0x12508822058400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021a044110a480000000000000000000000000800000000209000914600060200000000800250000005805c00000000300c002148003000000000000000000000000001000000004090200c3008060100000000408080528502020200000000804040a14a010102000000008060100c3004090000000000000000000000000c00000000300c001284003001000000004001a000000a40a400000000106000628900090000000000000c00000000300⟩
def t12_17 : Rule := ⟨17, 4, 0, 16, 0xa08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t12_29 : Rule := ⟨29, 7, 0, 28, 0x800a080c, 0x0, 10, 0x0, 0xff0000ff00fd00007f500000000000000000000000000000000000000000fe0000bfa0ff0000ff000c0000300⟩
def t12_61 : Rule := ⟨61, 5, 0, 60, 0xa0820884, 0x0, 22, 0x0, 0xa08500500500520a50000000000000000000000000000000000000000000000000504a00a00a00a105a0000000000000000000000300c020210c4001304808000000000000000000000001004020660180024099080c0030806901300c4069020000000000000000000000000000508809f00f6022050c0030401a0f0000f0a401000000000000000000000000000000000000000000000c003080250f0000f05802000000a04406f00f90110a00000000000000000000000c0030409602300c809601020080109902400180660400000000000000000000000300c010120c80023084040c003000000000000000000⟩
def t12_73 : Rule := ⟨73, 6, 0, 72, 0xa00228a0, 0x0, 17, 0x0, 0x6b270d8e900c00300d0b30ce07004961004d6000971003bec0075080205d008552a000000000000000000ba04010ae004aa1508e90006b20037dc00e0730cd0b00869200971b0e4d600c003000000000000000000000000000000000000a2580258a0011440009d30c760001eb40006e30cb90002d780051a401a4500228800000c030000000000⟩
def t12_97 : Rule := ⟨97, 8, 0, 96, 0x208a20a0, 0x0, 33, 0x0, 0xec200900d00000410000070060083b000a7600100c00000c3000003004009da00046600300d00000aa00000700c0099100000000000000000000000000000000000000000000000000000000000000000000091500e00200000ff00000800b00546000000000000000000000000000000000000000000000000000000000000000000000bab00400000000be00000000100eae5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac00f00d000001400000700f003a800015c00f00e000002800000b00f00354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000757008000000007d00000000200d5da0000000000000000000000000000000000000000000000000000000000000000000062a00d00100000ff00000400700a8900000000000000000000000000000000000000000000000000000000000000000000089900300e000005500000b00c006620005b900200c00000c3000003008006e5000dc100600e000008200000b00900437000000000003000000000000c000000000⟩
def t12_109 : Rule := ⟨109, 9, 0, 108, 0x8a2804, 0x0, 24, 0x0, 0x2de00b7800a0054001500a00db9006e700700b0000e00d007990066d00e00b700de00b00000000000000000000000000000000000000000000000000b660099e00d007b00ed00700e76009db00b0070000d00e001ed007b400500a8002a005000000000000000000000000000000000000000000000000003e700dbc00000db00e700000000000000000000000000000000000000000000000000000cbb00ee300d00d300c70070040e00b0100b00a4001a00ea000000000000000000000000000000000000000000000000080d007020070058002500d50c7700dd300e00e300cb00b000000000000000000000000000000000000000000000000003db00e7c00000e700db0000000000000000000300c00000⟩
def t12_157 : Rule := ⟨157, 13, 0, 156, 0x208000a4, 0x0, 20, 0x0, 0x50da0fd7f0a70505000cf0fb0f7df0ef0f3000000000000000000000000df0680b7de0290f700003b01b0fd7f0e40ec000000000000000000000000ff0bf09d760fe0ff0000de0ed0dbe707b0b70000ed0de0e7db0b707b0000ff07f06eb90fd0ff000000000000000000000000370270febf0d80dc0000ef09407bed0160fb000000000000000000000000cf0f70fbef0df0f300000a0e50febf05b0a0a000c0000000000000030⟩
def t12_181 : Rule := ⟨181, 15, 0, 180, 0x808a0084, 0x0, 32, 0x0, 0xd700000db0fb0b000000e0ef0e700000eb00000e70f707000000d0df0db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7000002e0d70f000000f0d70b800000be000007d0db0f000000f0e707d0000000000000000000000000000000000000ff00000dd0d80e000000b02707700000be00000eb0140e000000b0140eba000000000000000000000000000000000000be00000ff0770b000000e0dd0ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d00000ff0bb07000000d0ee0ff00000000000000000000000000000000000007d00000d70280d00000070280d750000ff00000ee0e40d000000701b0bb00000000000000000000000000000000000007d00000be0e70f000000f0db0be00000eb000001d0eb0f000000f0eb074000000000000000030000000000c00000⟩
def t12_193 : Rule := ⟨193, 16, 0, 192, 0x200a2820, 0x0, 29, 0x0, 0x9dfb0ef760e000e00000000b000b0b9ff0ff6e0d000700000000d00070ffee0bbff03000700000000d000c0dfe609bf70c000f00000000f0003000000000000000000000000000000efd9067fb0c000f00000000f00030ffdd077ff03000b00000000e000c076ff0ff9d0e000b00000000e000b06ef70dfb90d000d0000000070007000000000000000000000000000000eb5a0a5eb0e0005000000005000b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e77f0fddb03000700000000d000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbbf0fee703000b00000000e000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7a505ad70d000a00000000a0007a000000000030000000000000000c0⟩
def t12_229 : Rule := ⟨229, 19, 0, 228, 0xa0802084, 0x0, 16, 0x0, 0xdd0ffff0770fbef0dd0d8270770dd7750000000000000000fd02ff807f0fd7f0f10fbef04f0bffe0f20f7df08f07ffd0fe01ff40bf0febf00000000000000000ee0e41b0bb0eebbaee0ffff0bb0f7df00000000000000000fd0fbef07f0dff70bd0dff707e0fbef07e0effb0bd0f7df0fe0f7df0bf0effb00c00000030000000⟩
def t12_241 : Rule := ⟨241, 20, 0, 240, 0x808a2880, 0x0, 26, 0x0, 0x7000d00d7d7007000d0f07d0fa000000000000000000000000000000000000000000000000000000000000000000000000000000b000700b7de00d000e0f0ff0f00000000000000000000000000000000000000000000000000000b000d00ffff007000e0e07d0b07000700febf00d000d0e0ff0b0b000b00fd7f00e000e0d0ff0707000e00ffff00b000d0d0be07000000000000000000000000000000000000000000000000000007000b007bed00e000d0f0ff0f0000000000000000000000000000000000000000000000000000000000000000000000000000000b000e00ebeb00b000e0f0be0f500000000000000000000000000f000f00eebb00f000f070d70d0000000000000000000000000007000f007ffd00f000d0b0eb0e0b000f00bffe00f000e070d70d000000000000000000000000000f000f00dd7700f000f0b0eb0e0c0000000000000000300000000⟩
def t12_277 : Rule := ⟨277, 23, 0, 276, 0x80020824, 0x0, 37, 0x0, 0xbf0f00000000f0fe00f000fd000007f000f00f00e00000000b00f00f000ef00000fb000fa00000000000000000000000000000000000000f70f00000000f0df00e000ff00000ff000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb0f00000000f0ef00d000ff00000ff0007000000000000000000000000000000000000000f00d00000000700f00f000df00000f7000f507f0f00000000f0fd00f000fe00000bf000f0000000000000000000000000000000000000000000000000000000000000000000000000000ff0700000000d0ff00b000ff00000ff000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f70f00000000f0df00f000fb00000ef000f00df0f00000000f0f700f000bf00000fe000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef0f00000000f0fb00f0007f00000fd000f00fb0f00000000f0ef00f000f700000df000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0b00000000e0ff007000ff00000ff000d0003000000000000c000000000000000000000⟩
def t12_313 : Rule := ⟨313, 26, 0, 312, 0x808200a0, 0x0, 30, 0x0, 0xf000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000fe0000bf000f0500ea00ab0055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000fd00007f000f0a00d5005700aaf000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000f000f30000cf000f0700ff00ff00d0000000000000000000000000000000000000000000000000000000000000f000fe0000bf000f0f009f00f600f0f000fc00003f000f0f00f6009f00f0000000000000000000000000000000000000000000000000000000000000f000fc00003f000f0f00f9006f00f0f000fd00007f000f0f006f00f900f0000000000000000000000000000000000000000000000000000000000000f000f30000cf000f0b00ff00ff00e00000030000c0000000000000000000⟩
def t12_349 : Rule := ⟨349, 29, 0, 348, 0x2884, 0x0, 31, 0x0, 0xbf0c00f00000000f0030fe0f0f0f0f0f60b00f00000000f00e09f0f0f0f0f000000000000000000000000000000005b0b00b00000000e00e0e50f0f0f0fa00000000000000000000000000000000000000000000000000000000000000ff0b00f00000000f00e0ff0f0f0f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0700f00000000f00d0ff0f0f0f0f000000000000000000000000000000000000000000000000000000000000000a70700700000000d00d0da0f0f0f0f50000000000000000000000000000000f90700f00000000f00d06f0f0f0f0f07f0c00f00000000f0030fd0f0f0f0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0f0f0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0d070f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0e0b0f00000000000000000000000000000000ff0f00f00000000f00f0ff0f0f0f0f0000300000000000000c000000000000⟩
def t12_409 : Rule := ⟨409, 34, 0, 408, 0xa0082880, 0x0, 22, 0x0, 0xe00b000fffbf00fefff00000000000000000000000000000000000000000000000d007000fff7f00fdfff000000000000000000000000000000000000000000000000000000000000000000000f00f000ff7fb00efdff000f00f000f1ffb00eff4f500f00f0007ffff00ffffd000d007000fffff00fffff000f00f000ddfff00fff7700000000000000000000000000000000000000000000000f00f000eefff00fffbb000e00b000fffff00fffff000f00f000bffff00ffffe000f00f000f2ff700dff8fa00f00f000ffbf700dfeff00000000000300000000c00⟩
def t12_337 : Rule := ⟨337, 28, 0, 336, 0xa08a0820, 0x0, 25, 0x0, 0x7f0f00f0fd00f0ff000ff0f00ff0f00f0ff00f0fb000ef0f000000000000000000000000000ff0e00b0ff00f0f7000df0f0000000000000000000000000000000000000000000000000000ff0d0070ff00f0fb000ef0f000000000000000000000000000ff0f00f0ff00f0f7000df0f00bf0f00f0fe00f0ff000ff0f0000000000000000000000000000000000000000000000000000ff0f00f0ff00e0ff000ff0b000000000000000000000000000ff0f00f0ff00f0fb000ef0f00fd0700d07f00f0d7000d70fa0000000000000000000000000000000000000000000000000000000000000000000000000000fe0b00e0bf00f0eb000eb0f50ff0f00f0ff00f0f7000df0f000000000000000000000000000ff0f00f0ff00d0ff000ff0700000000000000000c00030000⟩
def t12_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0xeffb50ffff00ffff00dff7a0300c0⟩
def t12_373 : Rule := ⟨373, 31, 0, 372, 0x880824, 0x0, 41, 0x0, 0xff0f0000000f0000ff0000f0000000f0ff00f0f00ff0b0000000f0000ff0000f0000000e0ff00f0f0000000000000000000000000000000000000000000fb040000000f0000be0000f000000010ef00f0fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000d0000ff000070000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0b0000000f0000ff0000f0000000e0ff00f0f00ff070000000f0000ff0000f0000000d0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000e0000ff0000b0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7080000000f00007d0000f000000020df00f0f5000000000000000000000000000000000000000000ff070000000f0000ff0000f0000000d0ff00f0f00ff0f0000000f0000ff0000f0000000f0ff00f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff00b0e0000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff0070d00000300000000000000000000000000c000000000⟩
def t12_397 : Rule := ⟨397, 33, 0, 396, 0x220a4, 0x0, 27, 0x0, 0xf0f000e00f00fbffef00f00ba00000000000000000000000000000f0f000d00f00f7ffdf00f00750000000000000000000000000000000000000000000000000000000000000000000000000000000000070d000b00f00ffffff00f00e000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000b0e000f00f00fdff7f00f00f000f0f000f00f00ffffff00f00f000f0f000f00f00ffffff00f00f00070d000f00f00feffbf00f00f000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000b0e000700f00ffffff00f00d00030c0000000000000000000000⟩
def t12_457 : Rule := ⟨457, 38, 0, 456, 0x80802820, 0x0, 16, 0x0, 0xf0ff0f0febffebf50000000000000000f07d0f0ffffffff0f0be0f0ffffffff00000000000000000f0ff0f0fd7ffd7fa0000000000000000f0ff0f0effffffb0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0ffffffff0f0ff0f0ffffffff0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0dffffff7030000c0000000000⟩
def t12_433 : Rule := ⟨433, 36, 0, 432, 0xa08800a0, 0x0, 31, 0x0, 0xff000f0f000fe000bf000f0f000ff50ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f0007b000ed000f0f000ff00ef000f0f000df000f7000f0f000fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df000f0f000ef000fb000f0f000f700ff000f0f000b7000de000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000fd0007f000f0f000ffa03000000000000000000000000000c0⟩
def t12_421 : Rule := ⟨421, 35, 0, 420, 0x20882004, 0x0, 18, 0x0, 0xd0ff00ff070ff7dff5000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0000000000000000000000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0000000000000000000e0ff00ff0b0ffbeffa000000000000000000f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0e0ff00ff0b0ffd7ff0d0ff00ff070ffebff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0c00000000300000000⟩

def stage12 : List Rule := [t12_16, t12_5, t12_13, t12_37, t12_17, t12_29, t12_61, t12_73, t12_97, t12_109, t12_157, t12_181, t12_193, t12_229, t12_241, t12_277, t12_313, t12_349, t12_409, t12_337, t12_41, t12_373, t12_397, t12_457, t12_433, t12_421]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass12 : ∀ r ∈ stage12, Rule.Good data 6 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate12 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t12_16)) (rightSide 2 us vs t12_16.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_16.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 16) 16) (Nat.mod b 16)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_5.mark) (rightSide 2 us vs t12_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_13.mark) (rightSide 2 us vs t12_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 13) 13) (Nat.mod b 13)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_37.mark) (rightSide 2 us vs t12_37.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_37.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 3) 37) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 3) 37) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_17.mark) (rightSide 2 us vs t12_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_29.mark) (rightSide 2 us vs t12_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_61.mark) (rightSide 2 us vs t12_61.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_61.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 61) 5) 61) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 61) 5) 61) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_73.mark) (rightSide 2 us vs t12_73.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_73.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 73) 6) 73) 17) 17) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 73) 6) 73) 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_97.mark) (rightSide 2 us vs t12_97.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_97.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 97) 8) 97) 33) 33) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 97) 8) 97) 33)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_109.mark) (rightSide 2 us vs t12_109.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_109.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 109) 9) 109) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 109) 9) 109) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_157.mark) (rightSide 2 us vs t12_157.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_157.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 157) 13) 157) 20) 20) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 157) 13) 157) 20)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_181.mark) (rightSide 2 us vs t12_181.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_181.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 181) 15) 181) 32) 32) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 181) 15) 181) 32)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_193.mark) (rightSide 2 us vs t12_193.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_193.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 193) 16) 193) 29) 29) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 193) 16) 193) 29)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_229.mark) (rightSide 2 us vs t12_229.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_229.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 229) 19) 229) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 229) 19) 229) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_241.mark) (rightSide 2 us vs t12_241.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_241.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 241) 20) 241) 26) 26) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 241) 20) 241) 26)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_277.mark) (rightSide 2 us vs t12_277.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_277.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 277) 23) 277) 37) 37) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 277) 23) 277) 37)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_313.mark) (rightSide 2 us vs t12_313.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_313.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 313) 26) 313) 30) 30) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 313) 26) 313) 30)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_349.mark) (rightSide 2 us vs t12_349.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_349.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 349) 29) 349) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 349) 29) 349) 31)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_409.mark) (rightSide 2 us vs t12_409.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_409.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 409) 34) 409) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 409) 34) 409) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_337.mark) (rightSide 2 us vs t12_337.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_337.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 337) 28) 337) 25) 25) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 337) 28) 337) 25)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_41.mark) (rightSide 2 us vs t12_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_373.mark) (rightSide 2 us vs t12_373.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_373.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 373) 31) 373) 41) 41) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 373) 31) 373) 41)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_397.mark) (rightSide 2 us vs t12_397.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_397.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 397) 33) 397) 27) 27) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 397) 33) 397) 27)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_457.mark) (rightSide 2 us vs t12_457.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_457.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 457) 38) 457) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 457) 38) 457) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_433.mark) (rightSide 2 us vs t12_433.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_433.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 433) 36) 433) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 433) 36) 433) 31)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_421.mark) (rightSide 2 us vs t12_421.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_421.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 421) 35) 421) 18) 18) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 421) 35) 421) 18)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric12 : Keeps data 6 2 gate12 := by
  have e : gate12 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage12 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass12 he hu hv hx hy hc

def t24_32 : Rule := ⟨32, 1, 2, 17, 0x20082828, 0x0, 32, 0x0, 0x10000000000000002000000000000003010000000000000c040000000000000000100000000000000020000000000003000100000000000c000400000000000000001000000000000000200000000003000001000000000c000004000000000000000010000000000000002000000003000000010000000c000000040000000000000000100000000000000020000003000000000100000c000000000400a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a40003000000000001000c000000000000200000000000000010000000000000000403000000000000010c000000000000002000000000000000100000000000000007000000000000000d000000000000000020000000000000001000000000000003040000000000000c010000000000000000200000000000000010000000000003000400000000000c000100000000000000002000000000000000100000000003000004000000000c000001000000000000000020000000000000001000000003000000040000000c000000010000000000000000200000000000000010000003000000000400000c000000000100505050505050507050505050505050510003000000000004000c000000000000100000000000000020000000000000000103000000000000040c000000000000001000000000000000200000000000000003000000000000000c00000000000⟩
def t24_73 : Rule := ⟨73, 3, 0, 72, 0xa00228a0, 0x0, 25, 0x18001700000016151413000000000000120000001110000f00000e00000d0000000000000000000000000c00000b00000a000908000000070000000000000605040300000002000100, 0x300c000408201000300c0000001201800900600240840000a0000100210140480040000a00800400804182410200100200020400c0100280040300108005080020000000000008002055080050218000000248050020001010080128002840200404000020801804041010240208000408400024002800180001201009080001009006004000206001081200042000081000842040204210008100004200048108006040002006009008000109008048000180014002400021020001040240808202018010400002020040214001480100808000400a01240000001840a00100a0400100000000000040010aa010800c02001400803002040004008004082418201002001005000020012028084008000050000210240060090018048000000300c000804102000300c00000000c0000000000003000000⟩
def t24_97 : Rule := ⟨97, 4, 0, 96, 0x208a20a0, 0x0, 25, 0x18000017001600001500000000000014000000000013001200000000000000001100100f0000000000000e0000000d00000c0000000b0000000000000a090008000000000000000007000600000000000500000000000004000003000200000100, 0x600004001868292400100009001c0008300214800c200034000a08501040028001040520a0000801110032828c0044402000003180200404101008024c000200100830c014030c200400800811480060800209002144200050005002080020800500050a102000640208208019000804080052a004001400100a8500206404008800600900220010190814821008100004200482142042841200420000810084128109808004400900600110020260400a1500800280020054a001020100098010410402600040800a000a001040010400a000a050422840090400106001288100100200430c028030c10080040003240100808202004018c00000402220031414c00888010000504a02080014002080a1050002c0004300128400c1000380090000800249416180020000600000000c00000000300000000⟩
def t24_17 : Rule := ⟨17, 2, 0, 16, 0xa08008a8, 0x0, 10, 0x0, 0x6902400180960180024000000000004101282840280403c010000850052a0004a00a15140803c020820214148000000c3000⟩
def t24_193 : Rule := ⟨193, 8, 0, 192, 0x200a2820, 0x0, 25, 0x18000000000017001600001500000014000000000000000000000000000000000000000000000000000013000000000012000000000011000000000000001000000000000000000000000000000000000f00000e0d000000000000000000000000000000000000000000000c0b00000a000000000000000000000000000000000009000000000000000800000000000700000000000600000000000000000000000000000000000000000000000000000500000004000003000200000000000100, 0x853a0910018002400460ac520384013042c82823810c4012c05200dc2440eaab01183700850c0084440e02d780b01112003001b207460201408091d08e40095a270e4402008011b0d8a56010422e621c05503489b8810400220624642941681918908800042e02126c5415398480b81001a0040a4a00be00a1a0100a4588e4040930769d0c60101b22004cb10322d6009788c04e310008c720311e9006b44c08d320044d8080630b96e0c902027110250080585007d00525020058a081d01219ca82a36484074200011091898168294262460440020811d912c0aa0384674420806a51b0d880100402270e45a9002710b890102804062e04d800c0048880d01eb407022210030a100ec1880d55702243b004a0348023081c41413420c8021c04a3506200240018008905ca1000000000030000c0000000000⟩
def t24_241 : Rule := ⟨241, 10, 0, 240, 0x808a2880, 0x0, 25, 0x1817001600000015000000000000141300000000000000000000000000120011000000000000000000000000000000000000000000000000000000100000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000d0c0000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000009000000000000000000000000000000000000000000000000000000080007000000000000000000000000000605000000000000040000000300020100, 0xe9184dc2a96a8371246b00000ea22fd244141187f88ab000ee60844012582584011209bb09c00e52298941626885b00360148e0e8c5012840532b0b21408423e10da901406a704bc81202f2480704ea14ab10d0218f80bb04ab00010aa04000ea10ee5a4193c2070b82e0d083c641a0424809e107caa3d04b6021810c23910c0da1414a703046c8309182411c8c2698323441824606241822c4c196431388241890c13620c0e528285b03089c430818406d20bc553e087901242058263c10b0741d0e043c98250770857000205508000d520dda1f1840b08d5285720e0124f404813d20e56028095b087c4210284d0d4ca021480a3170712806c00da116468291944a700390dd90488021a41a4802210677000d511fe18828224bf445700000d6248ec1569543b218970000000000300000000c00000000⟩
def t24_313 : Rule := ⟨313, 13, 0, 312, 0x808200a0, 0x0, 25, 0x180000001700000000000000000000000000000000000000160000001500000000000000000000000000140000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000001211000000000000000000000000000000000000000000000000001000000000000f000000000e00000000000000000d000000000000000000000000000000000000000000000c00000000000000000b000000000a0000000000090000000000000000000000000000000000000000000000000008070000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000500000000000000000000000000040000000300000000000000000000000000000000000000020000000100, 0x389dc2eb05d750eb83762c00a4e5996589a14a6259665b1a017b11ec930ac3a0c63b44ed409c803bbddd300c777eec02360d98a271b245c3518e4d8a2670597bed0622c00388907bed650265b8099d8cd73276602e59807c9db69087b00ed2069e763d0b1ad22d195328c5647887a4e0090d421ec4228813b48170600c33ac55ba241418ae553acc30d85050d022800288070505275e4a0a0e0114001440b0a0a1bac335caa751828245daa35cc30060e812dc81144237842b0900725e11e26a314ca98b44b58d0bc6e79604b700de1096db93e019a74066e4ceb31b9901da640a6b7de0911c0034460b7de9a0e6451b2718ac3a24d8e4519b06c40377eee300cbbbddc013902b722dc6305c350c93788de8058da669a46528591a699a72500346ec1d70aeba0d743b91c0000000000000c3000000000000⟩
def t24_337 : Rule := ⟨337, 14, 0, 336, 0xa08a0820, 0x0, 25, 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000160000000000000000000000001500000000000000000000140000000000000000000000000000130000000000120000000000000000000011100000000000000000000000000000000000000f000000000000000e00000000000000000d0000000000000c00000000000000000b000000000000000a00000000000000000000000000000000000009080000000000000000000007000000000006000000000000000000000000000005000000000000000000000400000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, 0x68b1e7854c63c93152db4e290803b1d2122bd7e884874ec020d50208075f07d0f5d0208057a1d4e487267eaabd98d21b1740e1026274bd28287e1d89804b07b8840b4513d7c451e0122ed084077dfa38e41b2caf7dd0120317422ce69814269b3881d4c02436d356e42eb81b95c79c180a4f7b1892077dd08624edf1a06d0e45e8478142d12b51b07905b7c8b21e71824db48e23de50a7bc4712db2418e784d13eda09e0d8ad48b4281e217a270b6058fb724610bbee04918def2501839e3a9d81d74276acb6c24032b811cd9642819673442e8c0480bbef534d8271c5fbee0210b7448078a23ebc8a2d0211de0d20191b87e1414bd2e46408702e8d84b19bd557e64e1272b80ea01040baf0be0fae01040ab540372e12117ebd4484b8dc0109472db4a8c93c632a1e78d16000c0000000000000000003000⟩
def t24_41 : Rule := ⟨41, 5, 0, 40, 0x200a2888, 0x0, 15, 0x0, 0xb0e0349000061c000000000000000070d0386000092c0000000000000000a0a0b7500005de04010e0b0000e0ba9060cb400001e300000000000000000000000000000000000000000000000000000000000006090c7800002d308020d070000d07550507ba0000aed0000003000000c00⟩
def t24_433 : Rule := ⟨433, 18, 0, 432, 0xa08800a0, 0x0, 25, 0x180000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000150000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000120000000000001100000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000e0d000000000000000000000000000000000000000000000000000000000000000000000c0b0000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000000000080000000000000700000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000400000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100, 0xef2f13f127f69fd84fc4f8fb0f86b164657cbe3d59194e92f04675ccefb84c312efb335d910fd3740ab385d752cea01dc7f011a269dd8fbc3ef277698a44056a09817e7dff7dbd4260a950f2ecb1686317d4c9294e3b8f016fdb78623c143c892de7f94043d58e64f3b82ecf19b257c107788f7555802802555df22ddafa23db1ad01eb407a4e7c8af06dabaf7184e00b124dfaea7909e575fb248d007218ef5d5b60f513e725e02d780b58dbc45f0bb44fbaaa401401aaaef11ee583ea4d98f3741dcf2671abc2029fe7b4913c283c461edbf680f1dc7294932be8c6168d374f0a950642bdbeffbe7e819056a0225196ee4f7c3df1bb9645880fe3b805734aeba1cd502ecbf089baccdf748c321df733ae620f4972989abc7d3ea6268d61f0df1f23f21bf96fe48fc8f4f70000000000c000030000000000⟩
def t24_409 : Rule := ⟨409, 17, 0, 408, 0xa0082880, 0x0, 25, 0x180000000000170000000000000000000000000000000000000000000000160000000000001500000000000000000000140000001312000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0000000000000000000000000000000000000000000000000c00000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000007060000000500000000000000000000040000000000000300000000000000000000000000000000000000000000000200000000000100, 0xb3b14013e9f28f6bc4014ece0a90f94d9f0e14b0f6716f06a0b0bab4a04b4411e10a1eae0ea8f300e5738fc3f2cd5b00cf2049b047bef4ed7b1fbed10e6100447ebcedf1eb4f7b3ebd11008d3cb5472b7ebde8d15e3c720a90e77e0d53bec570bddb06a07f4afd2d48fbef21787fa1fd090b14fbc1b2698e43ef14e060f74f78eaf247d18fab2df1df02845d77bb6e96b9eedd751280148aebb779d6976ddeeba2140fb8fb4d5f18be24f571ef2ef060728f7c271964d83df28d090bf85fe1e84f7df12b4bf52fe0560dbbd0ea37dcab07ee709504e3c7a8b17bd7ed4e2ad3cb10088bd7cdef2d78fb73d7e220086708b7df8deb72f7de20d9204f300dab34fc3f1cea700cf1070757850878822d2052d5d0d5560f68e6f0d2870f9b29f095073728023d6f14f97c8028dcd0003000000000000000000c000⟩
def t24_457 : Rule := ⟨457, 19, 0, 456, 0x80802820, 0x0, 25, 0x180000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000150014000000000000000000000000000000130000000000121100000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000d000000000000000000000000000000000000000000000c0000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000080700000000000600000000000000000000000000000005000400000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x27ca7debcdfd7f73eb7da3d80e9cbdf4614bbee1491f7e36b0552ad36a1a5be5a4a9c7a85503b30bd94c2dc3783167e0cec0eddb2bdf07f96fd0f7e8e77b0dfadb99727b7ded8d66e7af707469d99e03b28ec0b667691d0b634fe74cee41bb31dbf1c9e0588502052727d8d8508052255d432eea7eddd777bdabb8c170fbcdfbb72d07d078deef73ef0dbb59e24eded7b7b18b65ee70e77a6d18dedeb7b72479addb0f7cef77b1e0be0b4eddfb3df0e831dd5bdeeebbb7e5774c2b0a44a010a1b1be4e4a040a11aa7938fdb8cdd827732e7f2c6d0b896e66d03714dc0799b962e0ef5e766b1b7bede4e99db5fb0dee717ef0bf69fe0fbd4dbb7037307e68c1ec3b4329bd0cdc0aa15e39525a7da5856cb54aa0d6c7ef892877dd2862fbd39701bc5bed7cefebfb3d7be53e4000000000c0000003000000000⟩
def t24_577 : Rule := ⟨577, 24, 0, 576, 0x200020a0, 0x0, 25, 0x18000000000000001700000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000001500000000000014000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000001100000000000000001000000000000000000000000000000000000f0e000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000b0a000000000000000000000000000000000009000000000000000008000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000500000000000004000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000002000000000000000100, 0x6ff5eead30dbe70c7abb5ff90f67fb75d6bcff3e975defd9f0f7166ede9ed3c7b6b7b994df03f61cf366f2ff8f99cf349fc0ed6a17353dfd7f7c5cd4a97b0e7ef773c931eb4c63cddfbdb0c3b555033deffb7cc0555ec30bbe63a5f792be86df5ac9bee056965957ef0be0fbd565969500defb5b9f7caa3df6e5efb700bab4f1e40afaafa01b4f1eae5df5fbefddcc693377fbef5f70efaf7dfeecc9633bbf7dfafb07578f2d805f55f50278f2d5da0edf7a76fbc553ef9dadf7b00a969a6abdf07d0f7ea9a696a077d935afb617d49efa5c67dd0c37aaa033edff7bcc0aaadc30dbdfbb3c632d78c93ceef7e70de952b3a3efebfbcace856b703f92cf399f1ff4f66cf386fc0fb299ded6de3cb797b7668ef0f9bf7bae97cff3d6baedfe6f09ffadd5e30e7db0cb577aff600000000000300c00000000000⟩
def t24_601 : Rule := ⟨601, 25, 0, 600, 0xa00a0880, 0x0, 25, 0x1800000017000000000000000000000000000000000000161500000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000012000000000000110000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000d000000000000000000000c0000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000008000000000000070000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000403000000000000000000000000000000000000020000000100, 0xff323fd9efb14efb67fc8cff0f29e7ffed17aad47bffdb68f0a96b7e1d7dffff7d74bde96a027bb4e5f3ffd7ffcf5b1eed80aee4b5faafebebfaaf5e1bbaaff77cdd1ceaebab34773ddff0df8cfd9fb64ff19ef67f32f7097df38fbbfdff7feef2cf7d607dea35bb97deb7d6ee5cab7d0f8dff76feb1be4ebf9dff72f0beff734dd8ffff2771cdffbe083fdb7ff7bf96fedffde7fc2043fe7bffb7f69fdeffedbfc107dffb38ee4ffff1bb2ceff7d0f4effb9fd727d8d7f6effb1f0bed53a776bed7be9ddac57be06bef34f77feffbfddf1cfbe90ef4cfe6f798ff26df9bf31fb0ffbbcee2cd5d75738bb3eeff05dd87af55fd7d7f55fad277551b778daf3ffebffcfa72dde405697bd2ebeffffbeb87ed6950f16dbffde2b55e8b7ffe794f0ff313fe6df728df79bfc4cff00000300000000000000c00000⟩
def t24_89 : Rule := ⟨89, 11, 0, 88, 0xa0882088, 0x0, 14, 0x0, 0xf30ff0cf0f00f0ab0550ea0f00fa00000000000000fc06903f0f00f0fc09603f0f00f000000000000000570aa0d50f00f5f30ff0cf0f00f000000000000000ff0ff0ff0900600000000000000000000000000000ff0ff0ff060090030000c0000000⟩
def t24_113 : Rule := ⟨113, 14, 0, 112, 0x208a0028, 0x0, 12, 0x0, 0xf0ff0f0febf0000000000000f07d0f0ffff0f0be0f0ffff0000000000000f0ff0f0fd7f0000000000000f0ff0f07ebd0e0ff0b0eebb5d0ff070dd77af0ff0f0bd7e0000000003c00⟩
def t24_137 : Rule := ⟨137, 17, 0, 136, 0xa0802028, 0x0, 22, 0x0, 0xd0f0f00f0f07000e00b0000000000000000000000000f0b0f00f0e0f000d0070000000000000000000000000f0f0f00f0f0f000f00f00000000000000000000000000000000000000000000000f0f0f00f0f0f000f00f0000000000000000000000000f070f00f0d0f000e00b0000000000000000000000000e0f0f00f0f0b000d00700000000000000000000000000000000000000000000000000000000000000000000070d0f00f070d000d00750000000000000000000000000000000000000000000000b0e0f00f0b0e000e00ba00000000000000000c0030⟩
def t24_257 : Rule := ⟨257, 32, 0, 256, 0x800a8, 0x0, 13, 0x0, 0xff0e0ff0ff0b5ff0d0ff0ff07a0000000000000eb0f0ff0ff0f00000000000000ff0f07f0fd0f0ff0f0ff0ff0f00000000000000ff0f0ff0ff0f0ff0f0bf0fe0f00000000000000d70f0ff0ff0f03c00000000000⟩
def t24_233 : Rule := ⟨233, 29, 0, 232, 0x20828, 0x0, 14, 0x0, 0xffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f000000000000000ffff0f00ff00f00000000000000000000000000000ffff0f00be00faffff0f007d00f50000000000000000000000000000ffff0f00ff00f0000000003c0000⟩

def stage24 : List Rule := [t24_32, t24_73, t24_97, t24_17, t24_193, t24_241, t24_313, t24_337, t24_41, t24_433, t24_409, t24_457, t24_577, t24_601, t24_89, t24_113, t24_137, t24_257, t24_233]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass24 : ∀ r ∈ stage24, Rule.Good data 12 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate24 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t24_32)) (rightSide 2 us vs t24_32.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_32.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 32) 32) (Nat.mod b 32)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_73.mark) (rightSide 2 us vs t24_73.mark)) (Nat.mul n (shortCode t24_73 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_97.mark) (rightSide 2 us vs t24_97.mark)) (Nat.mul n (shortCode t24_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_17.mark) (rightSide 2 us vs t24_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 2) 17) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 2) 17) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_193.mark) (rightSide 2 us vs t24_193.mark)) (Nat.mul n (shortCode t24_193 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_241.mark) (rightSide 2 us vs t24_241.mark)) (Nat.mul n (shortCode t24_241 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_313.mark) (rightSide 2 us vs t24_313.mark)) (Nat.mul n (shortCode t24_313 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_337.mark) (rightSide 2 us vs t24_337.mark)) (Nat.mul n (shortCode t24_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_41.mark) (rightSide 2 us vs t24_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 5) 41) 15) 15) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 5) 41) 15)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_433.mark) (rightSide 2 us vs t24_433.mark)) (Nat.mul n (shortCode t24_433 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_409.mark) (rightSide 2 us vs t24_409.mark)) (Nat.mul n (shortCode t24_409 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_457.mark) (rightSide 2 us vs t24_457.mark)) (Nat.mul n (shortCode t24_457 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_577.mark) (rightSide 2 us vs t24_577.mark)) (Nat.mul n (shortCode t24_577 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_601.mark) (rightSide 2 us vs t24_601.mark)) (Nat.mul n (shortCode t24_601 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_89.mark) (rightSide 2 us vs t24_89.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_89.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 89) 11) 89) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 89) 11) 89) 14)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_113.mark) (rightSide 2 us vs t24_113.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_113.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 113) 14) 113) 12) 12) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 113) 14) 113) 12)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_137.mark) (rightSide 2 us vs t24_137.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_137.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 137) 17) 137) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 137) 17) 137) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_257.mark) (rightSide 2 us vs t24_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 32) 257) 13) 13) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 32) 257) 13)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_233.mark) (rightSide 2 us vs t24_233.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_233.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 233) 29) 233) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 233) 29) 233) 14)))) 16)))
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric24 : Keeps data 12 2 gate24 := by
  have e : gate24 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage24 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass24 he hu hv hx hy hc

def t48_64 : Rule := ⟨64, 1, 2, 33, 0x20082828, 0x0, 64, 0x0, 0x200000000000000000000000000000001000000000000000000000000000000c0400000000000000000000000000000301000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000c0004000000000000000000000000000300010000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000c0000040000000000000000000000000300000100000000000000000000000000000000200000000000000000000000000000001000000000000000000000000c0000000400000000000000000000000300000001000000000000000000000000000000002000000000000000000000000000000010000000000000000000000c0000000004000000000000000000000300000000010000000000000000000000000000000020000000000000000000000000000000100000000000000000000c0000000000040000000000000000000300000000000100000000000000000000000000000000200000000000000000000000000000001000000000000000000c0000000000000400000000000000000300000000000001000000000000000000000000000000002000000000000000000000000000000010000000000000000c0000000000000004000000000000000300000000000000010000000000000000000000000000000020000000000000000000000000000000100000000000000c0000000000000000040000000000000300000000000000000100000000000000000000000000000000200000000000000000000000000000001000000000000c0000000000000000000400000000000300000000000000000001000000000000000000000000000000002000000000000000000000000000000010000000000c0000000000000000000004000000000300000000000000000000010000000000000000000000000000000020000000000000000000000000000000100000000c0000000000000000000000040000000300000000000000000000000100000000000000000000000000000000200000000000000000000000000000001000000c0000000000000000000000000400000300000000000000000000000001005050505050505050505050505050507050505050505050505050505050505051000c0000000000000000000000000004000300000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000010c0000000000000000000000000000040300000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000000d0000000000000000000000000000000700000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000c0100000000000000000000000000000304000000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000c0001000000000000000000000000000300040000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000c0000010000000000000000000000000300000400000000000000000000000000000000100000000000000000000000000000002000000000000000000000000c0000000100000000000000000000000300000004000000000000000000000000000000001000000000000000000000000000000020000000000000000000000c0000000001000000000000000000000300000000040000000000000000000000000000000010000000000000000000000000000000200000000000000000000c0000000000010000000000000000000300000000000400000000000000000000000000000000100000000000000000000000000000002000000000000000000c0000000000000100000000000000000300000000000004000000000000000000000000000000001000000000000000000000000000000020000000000000000c0000000000000001000000000000000300000000000000040000000000000000000000000000000010000000000000000000000000000000200000000000000c0000000000000000010000000000000300000000000000000400000000000000000000000000000000100000000000000000000000000000002000000000000c0000000000000000000100000000000300000000000000000004000000000000000000000000000000001000000000000000000000000000000020000000000c0000000000000000000001000000000300000000000000000000040000000000000000000000000000000010000000000000000000000000000000200000000c0000000000000000000000010000000300000000000000000000000400000000000000000000000000000000100000000000000000000000000000002000000c000000000000000000000000010000030000000000000000000000000400a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a4000c0000000000000000000000000001000300000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000040c0000000000000000000000000000010300000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000c00000000000000000000000000000003000000000000000000000000000⟩
def t48_17 : Rule := ⟨17, 1, 0, 16, 0xa08008a8, 0x0, 17, 0x0, 0x42810000000000004200810000000000420000810000000042000000810000004200000000810000420000000000810042000000000000810200000000000000851000000000000004a810000000000004200810000000000420000810000000042000000810000004200000000810000420000000000810042000000000000814200000000000000c300000000⟩
def t48_97 : Rule := ⟨97, 2, 0, 96, 0x208a20a0, 0x0, 49, 0x302f2e2d002c002b2a00292800000027002600000025002423002200000021201f001e1d0000000000001c1b00001a191817000016150000000000001413001211100000000f000e0d000c0000000b000a00000009080007060005000403020100, 0x800040040000800000000000000200001001000200000000008010000000080004000000100020000000040200000000000000200000001010200000080404000000080000000000006000000004000000000082000000000010000000090000800000100000000004000080020000100000000004000002008000000000000000100012008400040000000000000002000000100020004002000000000000000080010008000400000010000000400080008000000000000200020001000000040020400040000000000002000000008000000000000100010800000000200340000000000000000000000001c00800000000000000000500020000000000000000000080005000000000a20000000020004000100000000000040001000800000000800002002000000000000400014000100000000000080080000000000080042000010000000000000040000810020000000000000000000000000040848002120100000000000000000000000004000000000001000282800040000000000010000000881000000000010000000000000000000040000000000422000002108000100000000000000000000000040002048000000010000000000021000800000000200048000000000004000000000004000200000800001400002000008000100000000002400000000000800000040000100000020000000000018000000010000000020000021000048000008000000004000000000084000000008400000000000000001200000000120000000080000000010080001000000004000200400000000200000004000000002004000200000000800010080000000010000000048000000004800000000000000002100000000210000000000200000000100000120000840000040000000080000000180000000000040000008000020000001000000000002400000000008000100000400002800001000004000200000000000200000000000120004000000001000840000000000080000000120400020000000000000000000000008000108400000442000000000020000000000000000000080000000000811000000080000000000020001414000800000000000200000000000000000000000008048400121020000000000000000000000000040081000020000000000000080000420010000000000010010000000000008000280002000000000000400400001000000001000800020000000000008000200040000000040000000000a0001000000000000000000004000a00000000050000000100380000000000000000000000002c004000000001080008000000000000100000000400000000000020002040020000000800040004000000000000100010002000000080000002000100080010000000000000000400200040008000000400000000000000020002100480008000000000000000100400000200000000008000040010000200000000008000001000090000000080000000000410000000000200000000600000000000010000000202010000004080800000004000000000000004020000000040008000000200010000000080100000000004000800800004000000000000001000020020001000000000000000c00000000000000000000000000300000000000⟩
def t48_193 : Rule := ⟨193, 4, 0, 192, 0x200a2820, 0x0, 49, 0x30002f2e00002d002c00002b0000002a0000000029000000000028270000000000000026000000000000250000240023222100000000200000001f00001e1d1c000000000000000000000000000000001b00001a19000000000000000000000000000000000000000000001817000016000000000000000000000000000000001514130000120000001100000000100f0e000d00000c0000000000000b000000000000000a09000000000008000000000700000006000005000400000302000100, 0x6000000009000802000010014004000080200060000000090008008000000204000081011440420000108000000200200008000000803c0401000000000000000040103c020000002000000110020200900004080000002010000600808004400000000102200000402042000040010000810801000008804000008014000000000804000281004280001020000000001402000000400028c00804400000000000000110200328000100000000000002081800800100004100004002002420800000000000840044000020000840020000800120000800001100120009000008006000020100100000000400408000090020000060005400a8000000200004000000001000080000002a001500000a000010000000000000a4001a000000000000040000a005040020084000000000a0050000500a000000000120080010080290080000000400000401004010000010000000200680200200480004400200100800000000200400800110002100800401000280000000000201408201408000000000028000401000002220010000100101000820004040040000400888000000000400080000000180002114480002400000002000100000000200012000c0040000804001020000100300084000800000800000001200080100180014002400402000840000000200110804000000020100880000000022004080000000102044000000800400c30020400000000000010800c3001002000000010021000002010001200008200008400040800000480040011000002000000088101008002004042200000008000004402200000100000004420200400100808110000000400000880020012000001020002100004100004800080400000840080000000400800c30010800000000000020400c300200100000022040800000001020044000000001100804000000020108800400000002100040200240028001800801000480000000100000100021000c00800004080020100002003000480004000000008000400000002400012288400018000000010002000000000111002000020020200041000808008000080044400000802000140000000000102804102804000000000014000802001008400088001002004000000001008004002200012004004016004000000080000080200802000002000000010094010080010048000000000500a0000a0050000000002100400200005000020000000000000580025000000000000080000500a00a800540000001000080000000020000400000015002a0006000004009000010200200000000800804000060010000090004800880000100004800100004002100004000022002100000000000104240040020000820000800100181040000000000000800014c0040880000000000000022010031400020000004028000000000408000142008140002010000000002801000002011000008010810000800200004204020000044080000000022001010060000804000000102000090040400880000004000000403c0802000000000000000080203c0100000010000400400000010800004202288081000020400000010010009000000006000401000020028008000040100090000000060000000000003000000000000000000000000c000000000000⟩
def t48_241 : Rule := ⟨241, 5, 0, 240, 0x808a2880, 0x0, 49, 0x302f002e0000002d00002c0000002b2a00002900002800000000000000270026000000000025000000000024000000000000000000000000000000230000222120000000000000000000001f00000000000000000000001e1d0000000000000000000000000000000000000000001c001b001a00000000191800000000170016001500000000000000000000000000000000000000000014130000000000000000000000120000000000000000000011100f00000e0000000000000000000000000000000d00000000000c00000000000b000a000000000000000900000800000706000000050000040000000300020100, 0x88000010410402010200800002008040801041040000220010000035210200020000080000200000800080485c0000040100100800010040001800a0820a00240001004000200400400080200404025020000080400102000008058010100802000000208610001000400200090060008001000400049208000000001280880000000111000000004440000000220284000000a10610000004000024020000008018000010000004904a008c048000002000001c400000000001340000080000021032002000100000044000220821414820880001100000040008004804010004000020000280000002800008000010004010210808000020000221110000041410000044488000080000202002028000000000c0004c10100404310003000000000280800400c0040402002100002008002008000048008010100300100040000040202004902000069000080610080801000001000200200000285800000001500005400000002528000008008002004000008004000c8c100000043230001002000001008008000000800800900240044014011001800600200200000020008008252000000540000002800000015000000858200200020102844200402010000000000000000408010081128040800000080002052005000000000000000050085080002000005000100201108008840000210048000012200204408004000011300000200000c040002008200800010300000800000c440000490008048100000008090060200000004210200061000000100000408006008200010960400082009002010000040000020000080400900410002069080004100600102000008000000860004084200000004060090100000008120100092000022300000100000c080001004100400020300000400000c880000200102204004480000120084000021100108804008000000000400010a100a0000000000000000a004a04000100000a10201488100801020000000000000000804020042214080400040041a1000000a8000000140000002a0000004a41001000400000040040060018008802802200240090010010000001001008000004008000c4c2000000831300020010000020040010010000014a400000002a0000a800000001a1400000400400080000080101008601000096000040920040402000002000800c00808010012000010040010040000840040202003002001014000000000c0008c202008083200030000000001404004040000100001122200000828200000888440000400001010840802000800001000014000000140000400002000802012001000200000088000110412828410440002200000080004004c084000001000002c8000000000023800000400000120310052092000000800001801000000402400002000000860850000002140440000000222000000008880000000110148000000001049200020008001000600900040020008000861040000004010080801a0100000408002010000040a402020040100020020040002008000240050410500180002008000100800802000003a12010001000004000010000040004084ac000008004400002082080102010040000100408040208208000011000000000000000000000c00000000300000000000000000000⟩
def t48_337 : Rule := ⟨337, 7, 0, 336, 0xa08a0820, 0x0, 49, 0x30000000000000000000000000000000000000000000000000000000002f000000000000002e002d000000000000000000000000002c000000002b00000000002a00000000000029000000000000000000000000280000000000000000000027000000000000000026000000000025000000000024000000000000000000002322000000210000000020001f00000000001e001d000000001c00001b0000000000001a00190000000000001800170000000000001600001500000000140013000000000012001100000000100000000f0e000000000000000000000d00000000000c00000000000b00000000000000000a000000000000000000000900000000000000000000000008000000000000070000000000060000000005000000000000000000000000000400030000000000000002000000000000000000000000000000000000000000000000000000000100, 0x4200080811000004c060c0820309031000004420200081004030802100020184400800300c0020011240800048020c0102a01208450400a01000400000000100040a00105120840a8000802004120400000281214001484280000010841008020000122480004200108041080000002041020400810002188400000010100800000403690220088069c010000020040400000121008062602000012400040010001840000809890200484008440069000088018004000c300010024022000069001120010c8002002c00810400201041040800104200380080023040800241602420211000009000000600000448081809418002080402000520408b0000000d0070000000e2010850008010200204002000402004214012028084014810080100080010800000000010202008050810c782d30420502008080400000000083080011810008402100003c00004801200042440020c2000100000088b011900001a001400a400006440e220000004000480140800040402082000841200082080101000201402100440000814002c00000480c82823021000003800142000011050024a200008020100105002800504004080200008a1800500001864000041802489080000002062180241000019240000614809042000808010002001400800040202000810602149000021000090800300c124000000184300c00206000048000050080200800250005000000000000005000580020080200550a04024000d0e0011000000820000004400b0700018010a001000000540021a84220800100400208812a480015000000402000000a80012548110400200800104421584002a000000800508018000e0d002200000041000000880070b00024020500a00401004001a000a00000000000000a000a40010040100aa00012000060400300c218000000248300c00109000084000092840608100040402000100280040008010100042090128600002498000082401846040000001091240182000026180000a0018510000401020020a001400a0800804010000452400a0880000428001c00000840c41413012000003400281000022008402804000808010410004821000410402020001028012000200000044702260000250028005800009880d11000000800043040022420004801200003c00008402100081880010c1000000000201010040a0420cb41e30810a01004040800000000010800100080100812802101404802842004020004002040040801000a1080470000000e00b0000000d10204a000402010400182901810122000006000000900000884042406824001020c4001001c0042080010208208040020810034004001308004880096000044024008000c30002001801100009600221002120040919010000218000800200024800004064601008480000020200400000803960110044096c0200000100808000000211840008100204082040000001082010800420001244800004010082108000001421280028481400000204820040100015021048a080050200080000000020008050020a2104805408030401200010248800400300c0010022180400084010c02008100040422000008c090c041030603200000881010004200000000000000000000000c000030000000000000000000000⟩
def t48_433 : Rule := ⟨433, 9, 0, 432, 0xa08800a0, 0x0, 49, 0x300000000000002f0000000000000000000000002e00000000000000000000000000000000000000000000002d00000000000000002c0000000000000000002b00000000000000002a000000290028000000000000000000000027000000000000000000000000000000000000000000000026000000000000000000000000000000000025000000002400230000000000000022000021000000000000000000000000002000001f0000001e0000000000001d0000001c00000000000000000000001b00001a19000000000000000000000000000000000000000000000000000000000000000000001817000016000000000000000000000015000000140000000000001300000012000011000000000000000000000000001000000f000000000000000e000d000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000a00000000000000000000000900080000000700000000000000000600000000000000000005000000000000000004000000000000000000000000000000000000000000000003000000000000000000000000020000000000000100, 0x4420402900a98014200400814200100814026a0068010811040220582c0040002805300000000c502800010038250880102242a400000800401005005aa500500401002000001a81880022020000201082040520159654085010820408000080880040320201c0200020008143341cc142000800080340808c0100c402008041802006c041809602410390080241020080130021000001010040a341a1088002204a41ca01004040000048092008180026000900001461004914000060009800242008600500500028005000050808800220205000050028000500505000204821000a8041a505000000505a4102a000482108000030002806002200040505290000685050100088009028000c0941801000029100992040088220010866004680000402416010000040c3080812004232341c8c8100842020c301000004000010200010019841400a09aa60a001412640040008040000804220390000810608443400001c1120904200006c0881020420000a0044924699040800000020106691861100a0000810218406400809080994200004100008166020602001901248000000580c3c204104020830820c20801041083c30250000000c0c10300c0040442200080280200088110100300c04303004ac2848810c42040000004014010000001081304221283a10000048040c20a3a101004001400100404aca08301021000000008a116109020400a140000000014a001080604944a2000010cca0181001a9000000000140000000006a4004240a330408039490000014300412880800202284100c1400000616c0204036860000028300821440400101148200c2800000929c01020cc5024200256000000000280000000009580081805330800004522920601080052800000000285002040908688510000000084080c105352020080028002008085c5043020120000085c1484420c810800000080280200000020423081121435200c0c20300c0080881100040140100044220200300c083030000000a40c3c108208010430410c10402082043c301a00000012480980040604066810000820000429901090100260218408100005008861896608040000001020996249220050000420408110360000420904883800002c2210608100009c0442010000201000200264828005065590500282198008000408000020000080c3040421008131382c4c4200481010c3020000080682402000016200661080044110020499008940000801829030001409001100080a0a16000094a0a0200044006014000c0000108412000540825a0a000000a0a58201500084120400000a00a0001400a0000a040440011010a0000a0014000a00a0a610042400190006000028920086280000900064001810049012000002020080538252044001108582c50200808000008400c801004082401009c082406901820360040182010040230080310102c0100010004283382cc281000400040380404c020011010000102041080a102a69a804a02041080400004044001181580000040080200a00a55a00a0080200100000254244080110a41c008000140a300000000ca014000200341a044020881080160056402810080042810020042801950094020422000000000c0000000000000000000000000000003000000000⟩
def t48_577 : Rule := ⟨577, 12, 0, 576, 0x200020a0, 0x0, 49, 0x30002f000000002e2d0000000000000000002c000000002b00002a00000000000000000000000000000000000000000000000000000000002900000000280027260000000000252400000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000002000000000000000000000000000001f00000000001e00001d00000000000000000000000000000000001c1b001a00000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000017001615000000000000000000000000000000000014000013000000000012000000000000000000000000000011000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0c00000000000b0a00090000000008000000000000000000000000000000000000000000000000000000000007000006000000000500000000000000000004030000000002000100, 0x2a81850401265460430008002000c109159840105242a80040704a0824202250011608a00a2094400588081820a10d010c7000a00860609400601c440011340900160909200a000d308000180a028c5072041c0024180034108d053280a02400020120108c08412884446280c0690302891112284120320408408cc88000a9101601480cd000000730214094046a0002233203000a000c00049cc5600c30000c3009533610003000a000c0080c000e2109210150420c996630810540486048b0003020024808ca401320000344002555580011c00008c401a320218002642901100220301a00da4001a700a40c0880044068198001408110050802024544824a00a18211518080205004420140406a4009440055204822098002608821085500116001a9010640381240443081888240046910018222420c1101842c019034908691000386410230c20000830c804192c0004692061c0232720a0054412000024024aa1801800008411500a08d8c80600421a100208100e01502169480540b004208004a4810090000022335132800e60c0000960000309b0028c45cc8800000216268602c2884000100c10000430040001228380929894805101400220244541a08024200818020a41511808800140450061a8a04008420230007044c3110d000c808120010a2a490000a00ba00b400a000a401010040401a000a001e00ae00a0050820a05a4c29044401220003c000884011106831a50a082008c24000932c8202100421060090481004808238c60001832000026009300060c6900a05069050a0069309000c60098000000019006300090c960050a0960a050096306000c9006400004c18000631c4101200812090060842008404134c900024310041050a58c16088802110003c0004480222094325a050410000500750078005000580202008080250005002d005d00500a0925450800481013000b088c3220e000c4042100205158600a202800110188a82504018100424010582a224044002808a0129194901c1448000200c200008300800021143406164684000001133a231400d90c000069000030670014c8acc44000009008125200104200d02a01296840a80700810400858420060131b10500a8821000018018552402400004822a00504e4c4038604962000349820130c10000430c408261c0008961092c0980342180883042444180089620024111810c2202481c0260809580068800aa10841106400190441204aa002290025602028042200a0401018a88418500524122a2404010a00881028001981602200110302500e580025b00580c04400880942640018404c5802310000388001aaaa40022c00004c80253101240040c000d12061202a0810c669930420a8084908470003010030005000c00086cca900c30000c3006a339200030005000c04cc4400056202902840ce000000b301280680895000113310210204c04821448889140c09603014622211482103108048040002405014ca0b1082c0018240038204e0a3140501800010cb000500490906800902c8800223806002906061005000e3080b08504181011a002290450051068800a44042410520e020015424a080219a890830004001000c2062a648020a1815400000000000000000000003000000c000000000000000000000⟩
def t48_673 : Rule := ⟨673, 14, 0, 672, 0x800a0820, 0x0, 49, 0x302f002e0000002d000000000000002c000000002b000000000000002a00002900000000000000000028000000000000000000000000000000270000000000260000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000002400000000000000000000002300000000000000000000000000000000000000000000000000000000000000002200210000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000001a00000000000000000019180000000000000000001700000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015140000000000000000000000000000000000000000000013000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000110000000010000f00000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000d000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000b00000000000a00000000000000000000000000000009000000000000000000080000070000000000000006000000000500000000000000040000000300020100, 0x62c8206b0564020420506aa9050810801950e90823890000140c0026422924118843881422c1224418688198003014006215088088a42254000a05614950a00015881a2202205489040301259a18a40280090cf0000f306002801a24a65840c010aa010a000a10110a0004005aa5001000a04404a000a040aa58084c880801212484c4c184001243131218484020223120204083080f06302940e84129000068412b01680c90f020c2010040900f1853a1290ac4008200820013a0684ac524f0060100668c080864592204904e01182440b10610886519202032990d281c063203141c024a03180024c0a1803414c08c9034287004c81155350220202220a0a41a0a08880808805c554423100342c040c91400888f7004009600100df222001463010381c0694211414240681282010022880040828429018141448169024401494410886280103822c3882c04028922041161401180023402290a4814607160004aa100094d091421a068801c8004128c8002008480080105e5be5b5040200212008002328410010002ec944f807800415202808541002d02f1163b800040028000a8a024741100610474001d104900441d180a2a000280480902222c4000612196031414c096484900013888806021002c02a10e00015001061d808202749040054000b04a803800350a014005c20803320b60228809e08cc02083500140a05c0083f08981100040e47580042810025d1b01000442620fc2006860320418c044230210420c30810480c8110324108c09290c110c00080294acd402844a00a11280173a16802000304430c220c000401685ce8014885005221402b35294010003088309490310824c088130120810c30420840c4220318204c06160043f04642200080d8ba4008142001ae2702000881910fc1003a0502800ac10403310790114406d04cc01043a0028050ac001c01520d0002a002092e404101b860800a80007085403400840601111c8000921269032828c069848600023444409012014000545018b822009208b8002e208600882e240515000140020001dc688f40b40082a101404a82001e01f2293740008008214c400100484004020ada7da7a0801001210040013148200138011605842890b29000855200068e0628125094402c40018802868820449140203411c3441c080146110822928022409681228281809421410200114400804148160242828842960381c080c62800444fb008006900200ef111002893020342c008c422aa3a0110101110505825050444040440acaa8813200e142c093103282c018503240018c052403828c04c603814b0994c040498a61108608d02241880720920449a26101031660080600f24a3521605c8004100410023509485ca18f00902008043040f09301680d48216000094821702940c60f010c10204048c440402121848c8c248002183232124848010113210105502050005202205000800a55a0020005088085000508055a803021a6524580140060cf0000f30900140251859a480c020912a0440445811a800050a9286a050002a4425110110a84600280c0019811618224483442811c2118824944264003028000091c410970a98010810a095560a04204026a0d60413460000000300000000000000000000000000000000000000c00000⟩
def t48_769 : Rule := ⟨769, 16, 0, 768, 0x20802880, 0x0, 49, 0x30002f00000000002e0000000000000000002d000000000000002c0000000000000000000000002b000000000000000000000000000000002a0000000029000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000000000000000000000000000000025000000000000240023000000000000000000000000220000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000200000000000001f00000000001e00000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000001c00001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000015000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000130000000000120000000000001100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000f0000000000000000000000000e000d0000000000000c0000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000080000000007000000000000000000000000000000000600000000000000000000000005000000000000000400000000000000000003000000000002000100, 0x4084400847b208c136890000629c43208ed12001120100001131093012a005958a8868822922a256500a840c604c44002101524000048b8b0481cd8142734210e2e21000018540480051607132a004c324c84080eb02012318c3100a8c4d094500813012038510e0263488c403c013221c980b0452c0840c420204741032933441a4082920820868201a411cc68c041d1080292100688d42464600c9104aa104630091918172290048680050555805582025000222580025888000580825502555050a000484836019b28860591ad007a46509228e6409c21210000810c39b306808010dc9410600904163704020290ce6c304202400152818820ac45b003051450c00e513a082242854001807c2005449040248803c09b2008e603c0221801061150083d0d082e220d80404a089484011440121620a101027088b8207040da026440c226c08124121964841842039883011980a70100385412381a8ca10c82045200851082304a32a42c84152c0089d46c60802800010e1c0152854034b040002802093917620a30252006b3088a00801c4741d1340200a220ce9008580ca0182a20000ad5918e804300996600c102b24657a00008a82405c8888a4390a2441026000355c0009804118a06c1a2222350681284949200820a15068a1554a29054a082008616128429088a0a91411592120a0081007d004200a08486544146a0a22096b82403c00d0431200c0661499030084c107003c0182e96008800028b63411437951060eb090456dc1441c9e280002200081e58c000101904293371e82b4dcc68106404000325b4200042da4c0002026081633b2d4178ecc9420980800031a781000440001479382283b6a2090d70608a9ec2882c6d14000110069741803c00e0832100c0992866030048c20b003c0241d6904450562822a612105004200be008100504849a8828950511094214868610041052a09452aa85160a850410049292148160ac444458360518820190003aac0006408224509c2511113a02415100005ea624d408300669900c2017189ab500004541805301a100973044500402c8b82e23801005110cd6004a40c5046e89c90401400020d2c02a14a8038708000140106362b910034a82134254c520c4108a1004a2041308531581c482a1c0080e5019880c119c042182126984824810364430226405b020e041d110e408085046848022880212910520201b0447410b0bc100a886080184403c0671004d903c01124020922a0043e018002a14244105c8a70030a28a0c00da2350411814a800240420c367309404020ec6820900608293b08010160cd9c30810000848439026714490a625e00b589a06114d9806c121200000a0aaa40aa4101a000111a4001a444000a4041aa01aaa0a05161200944e81898900c6208552089300626242b1160084940108b82031633882580416104104941025822cc94c082e2040423021034a20d0193844c803c023112c640708a1c0480c8100a290b2315008c318c48040d701021324c320054c8e068a001202a180000847470842ce4281b38120d1d12000024a8084002232063021500a6a45449441161151a9a005480c908c880000804880048b7104c239460000916c83104de2100221020000000000c00000000000000000000000000000000300000000⟩
def t48_1009 : Rule := ⟨1009, 21, 0, 1008, 0x808a2800, 0x0, 49, 0x3000000000000000000000002f00000000002e00000000000000000000000000000000000000000000002d0000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000002a29000000000000000028000000272600000000000000250000000000000000000024230000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001f0000000000000000000000001e1d0000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000001a000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000001700000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000014130000000000000000000000001200000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d000000000000000000000c000000000000000b0a000000090000000000000000080700000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000400000000000000000000000000000000000000000000000300000000000200000000000000000000000100, 0x443a44242011caca80503542815c0502a3a344081811ac1104020c404142a898d582a8d4be172a8257262a814101308010a205b2631f9a0111593d282418287c654440a6f4c98e508a030c22c01c0d9321d0162833c3cc28940748c67034038830c045b20694396008c80fd9a442811a67f02320096c16908e51044256654940888a6580820a82a0820259a22201615995811020609c0c168f3ff4070ec1982643b0d01ffcf29430360908044a84450355a83020aa5a251458a5aa080c2a55c05112a1102885a98a41a4058505605aa41aa5095052501a41a26a5228004f0946c89600eb04f06e061490b90f10eb0096239160f100829d601c36908126008d9994166672009842069c340976820833901f3400901b0f8c68f796df2932f0e406001cf406cc20510a01a10010400aa0aa0a5005a0aa0aa00104004a40a045a398211fac7880055a6184b1c34e1249a550022d3af44826c0518853f01b2b0c90916a7e4281bda9460630e8e40fc5224503d8d1642c0603c097872626829898d2d603c09038194727c01cc00c00040f339e0342f4ebeb1f81c0b6ccf0100030033400198f1e3cf010681a0825d000075820a429040f3cb4f26400c2a6d0036015386e4161acc3c33a4941b92c5409c0079a83003d2917c06d631322289230d70c862888c4c97903d4687c00a1213253c79104e6fc32080000208c3f9b1046d3c58c484a0cd1a4082309f3b724d5a10928604a5718decf60c8201a4730442a439c369ec8467050099aa660050d9123b69c36c1a81102b45211848490521b0ad02341c807a0e48506121244851e80178a122484860a12705e01382c40b50d84a092121884a2d408815836c396dc489b0a0066559900a0e6213796c39c254220ce258041306f37b18ea5206149085ab24edcf90c410258b30521231a3cb6208d9fc31040000104c3f672089e3ca4c8485003e162bc09e932311146130eb0c491444c8c6b603e894bc00c159e003902a349d82925cc3c3358682761ca806c00b654300264f2d3cf0209425041ae0000ba4105816080f3c78f198002cc00c00080f336d0381f8d7d72f42c079ccf0200030033803e4e2981c0903c06b4b1919416464e1e903c06034268b1bc0a244a3f027170c606295bd81427e56890930d4d80fca118a0364122f5cb4400aa5924872c38d21865aa0011e35f88419c0a205025200208005505505a00a505505500208008580508a5433602f380060270f4c94fb69ef1631f0d809002cf809cc10416e902c39604219004e66682999b1006481096c3806b941008f0689c46900d708f09d092860760f20d70069136290f200144a564582580a4a0a90a558255a06a0a1a025825195a1140885488a03aa54301055a51a28a45a55040c15aac0a221522010906c0c294f3ff80b0dc264198370e02ffcf168303906040881a99a868044459a40410541504101a651110292a66a42208a710968369004c40fe6588142259bf01310069c29604da2030c11c02c0e6312e0291433c3cc14680b84c9b038034430c0510a71932f650222a63e14182414bc9a888059f8c64da04508010c8082815464ea4154e87d2b1541ab1915428202304020883588181022c5c540a03a8142ac0a015353880424225c22000000000000030000000000000000000000c0000000000000⟩
def t48_113 : Rule := ⟨113, 7, 0, 112, 0x208a0028, 0x0, 17, 0x10000000000000000000000000000f00000e000000000000000000000000000000000d000000000c000b000a000000090000000000000000000000000000000008000000070006000500000000040000000000000000000000000000000003000002000000000000000000000000000100, 0x63bc8141423ec90064c48b0690e213190a5d818e14b24275a0b41b130280c4e41e0518822cd7388224501b1a29114468a4e408070580d70250d0254682d8d00727829108941e4e00b1b4162040b0a40eb01a0e01a27251622889458d80a24411ceb344118a07827230140c8d82d05ae424d287181ba5098c8470960d1232600937c4282813dc600000000c0030000000⟩
def t48_1153 : Rule := ⟨1153, 24, 0, 1152, 0x800a00a0, 0x0, 49, 0x30000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000002d00002c000000000000002b00000000000000000000002a00000000290000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000250000000000000000000000000000000000240000000000000000230022000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1a0000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000171600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000014000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000f000e00000000000000000d00000000000000000000000000000000000c000000000000000000000000000b0000000000000000000000000000000a0000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000080000000007000000000000000000000006000000000000000500000400000000000000000000030000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x6b90036c50e7caa07062d70be0d7890d0aa3db0539c006e90def06343236c122897505240018505d6288439c8c1c90fb709f60991da40cf8a742192e53c5b86481da2f301a746609f6000014a0a40011511aa0fbaaaaaaef0aa44544001a0a14000506929c43810469255a62221aa48889a558691042c13686900559ca0f28f82633c7e4041b3ce4101bd3cc982f28f0a3655062102f665f70504cec64086eb920193b31050df599f804890a5bc5460b0031c82045f9ad007a6f5108234c00e09153e5a034c2883d69cc4232e16484496112194b8c8133697c22831c005201ff09f54c128e00cc8a00a23300b284315f60ff408500e6000870a368aa4c6f02455d755180f931aa29ca0d20009b07aa12405a2811ca92cd05152854507386a34428a50184aad0a1f166312ac182188545295695685152248243a84c994f4a0c483950a41ca412c0163c2855283c9403841a341a056c2130c4c14528542c148826af6aac3aa9fa982214381528514313008713aa448a98a815870594551650d2542a26a211aac4d200792c37e0ee6480436a5024700d1805a9c10219bb0bdc386d0074ccea210fa3168c0dcf920086f3703294caf048ab331d0063106263600b26c73b641467d91419ecd398e009c98904c90409f402f2a4035f00a20916d794608a00f5c01a8f801f6010b34d42098a234a634f19090be06064f1c9a1c8a2608171ce074ec418c283194c9292198696926486863164c2832413b1d0023c1d6b2c3338c27466060eb090991d832ccc38e9743c800d05cc5e090b463a3007bd9e00b67ed00cac91e060b5335070e0accad06078935300b7e6d0079bde00c5c62d0907a33a0b0013c2e971c3334c1b899090d7060662e431ccc34d6b83c400b8dc824c143268c6161264969619849493298c143182372e0738e8106451385938f260607d09098f2c652c4519042b2cd0806f801f15803af00510629eb68904500fac0254f402f902093209193900719cb3798289be62826dce364d006c64608c600b8ccd5120f53294c0ecf610049f3b03168c5f08457332e00b61c3bd0dd98408395a018b00e240a56c201267707ec349e004b2355884564542a4b0a68aa29a0e1a81519512255c8e100c8c28a14a81c2844195f955c3556f5641128342a14a283230c8436a0582c5821c0293c14aa143c6803482538250a9c123052f2993215c241244a8a16a96a94a2a1184183548c668f850b552180a51422c561ce0a2a14a8a0b3495388145a024855e0d90004b05394558c9f018aaebaa240f6325516c50e10006700a102ff06fa8c214d00cc4500513300714832af90ff804a0038c1443e96cc8131d2984886922126874c423396bc11432c05a7ca89070032c4108af65e00b59fa204138c00d062a3da5091201f99afb0a08cdc98049d76102637320a0efa66f408460aa6c50f14f41933cbd808273cd82027e3cc641f14f0539aa009616c834208961aa59111255844465aa4962081c239496000002850580022a22550f7555555df05588a8800250528000a6f90662e580cf45b81261da3ca749842e51f3025b89906f90edf09383139c21146ba0a180024a0ae9144836c4c2c60f7b09760039ca0dbc550b091eb07d0eb460e0553e70a36c009d6000030000000000000000000000000000000000000000c0000⟩
def t48_1201 : Rule := ⟨1201, 25, 0, 1200, 0xa0822800, 0x0, 49, 0x3000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000002c00000000002b000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000270000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000002300220000000000000000000000000000000000000000000000000000000021000000000000200000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000001b1a000000000000000000000000000019000000000000000000000000000000000000000000000000000000001800000000000000000000000000001716000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000001100000000000010000000000000000000000000000000000000000000000000000000000f000e0000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000a00000000090000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000050000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100, 0xb2d29a25885204d6d10a7673cd9da0479710852258a6878e02938054e4de56b6408391cabea346c2019e95b71b1502c680da041cb286d5464c09560ae82ba09560319157928e3410a702140a73c955d27da08e49ebebeb61b20a7d875563cda01480908325b242e35832ddc381028042c3778c25cb818e58c20603c5ecbd6b53c00a4140ee089620bb0141a003c5e97e3b53c024babd0237056499c9278d200872d863661950dc807eae180c72526207920c127262538782d2c5898d843086d089858d3014194bae4c6c1bea00612443c1184900abe43931bae1641401d6c2ce95d04d0c2250aeb1824eba058830710756b3839740c7dc7a026026b805d049a6d6979a6107502e980980ad37d302ccda5c0546d82a7e848d80d7027212bda827915035a733800642c0658db12eedd052a34961ca85077bb84e725903819004b6e1048b0127076e10c18b96e24304b9d0d840e2104b9e10d64da39275037e0c23292a4411a868c830bdc05d86ca719706453249e32ced650c4bb0a2418a0ee130597b38cb618c5190d000d85202d7d72505d000082000075058d7d7808527000758191d4960c0108a4cb8b57a00ad5e2e31a2040309617464200ac750226044c02bd19cb588225e3647e80311098805d3a003964a7ec8391259b0b54e108204b15e0e65846c23bda196c0e809171a273d38200cb79c855236de30082c7cd8a4d4602b0653780d14b61a1330ec850a28a0523b0cc4a49e14702dc590e37b012e48d04b42031013b96ec404c081e10721b840edcb0ab172901a16d99441011c29be68344041166794a4068d4ea0572b1602529e66882022c167d94388082299b6858094e8d50d3b7021d84e08781032023769dc808c042d20b127480dec709a3b40e2879252330dc4a051450a1370cc8586d28b01eca60d4062b251b3e34100c7b6c4aa139ed30041cbce458e89017036985bdc43621a6707a8d20410872ad0d9a489c137e5269c005cba0119088c017e26c7a4411ad398bd4032206440ae35004262e8690c020458c747ab5005ead1d325108030692b89810e000e4a101ebeb1a0ae0000410000ba0a4ebeb404a1b000ba98a3186d31cde9a0c87705182450dd230a6b734c7924ca260e98e5361ba03bd0c13161588225494c4307ec0ae49c5b26b0879d20847021b0b9d20c24769d1830876e0e480d120876d200981c09a4e721ddee0a1538692c54a0bb7748db1a603426001cce5ac0a89e415bd484e40eb01b1217e541b62a03a5b3340cbecb5019019740ae08659e96b65920ba01d6406405e3be302e9c1cd6ae08e0c11a05d72418d750a4430b20ba973436b802826875d8c9c27d500921883c224860057d8363275d298280cb1a1910b610c21b191a34b41e1ca464e483049e0464a4e3018757e013b0a9866c61b4e1004b1e4939926a0ec40bd5d2403cadc7e97a3c0058280dd0469107702825003cad6bd37a3c060431a7181d3a431eec342014081c3bb4c1ac7424da4c109012805b3c6aae1be504d86d7d7d7927105be4baa93ce502840e5082c7149ea898c06a905d417506a903262ab614d38205b016340a8d8eda979804362c57d5389c1026d6a7b272a01c94071e1651a44a108e9e205b9b3ce6e508b6b204a11a4594b4d00000000000000000c00000000000000300000000000000000⟩
def t48_257 : Rule := ⟨257, 16, 0, 256, 0x800a8, 0x0, 22, 0x0, 0xec7d3b0fd0ff0000ff07f0a8ff2a09307b0410ed0c607f69fd0ee0fd03c07f0bb0bf96fe0dd0fe03c0bf077054ff150630b70820de0c90dcbe370fe0ff0000ff0bf00000000000000000000000f9eb6f08507c04103d0520b5eb5e0360f70be0df09c00000000000000000000000f7ffdf07f0060be0900fd0fdbe7f0a706703c0d90da0000000000000000000000002558002d0d50ff057078a01aa4001e0ea0ff0ab0b450000000000000000000000fe7dbf05b09b03c0e60e50fbffef0bf00907d0600fe000000000000000000000007ad7ad0390fb07d0ef06c0f6d79f04a0bc08203e0a100000000000000c30000000⟩
def t48_353 : Rule := ⟨353, 22, 0, 352, 0x800020a8, 0x0, 17, 0x10000000000000000000000000000000000000000000000000000000000000000000000f00000000000e0000000000000d000000000000000000000c0000000000000000000b00000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000600000000000000000005000000000000000000000400000000000003000000000002000000000000000000000000000000000000000000000000000000000000000000000100, 0xf3ffa5ffff5affcf0577f782ff82dfdd5af71e67f3cfd9b4df0ffeed9dc3767bbff0c76bfdbffe7fe9d303879beffffbe6d2c0f4fbdf8ff2f7ef1f0ff5afff69fffa5ff0ffa5fff96fff5aff0f8f7ef4ff1fbdf2f034b67dffff7d9e1c0cb97fe7ffdbfd6e30ffdde6ec3b9b77ff0fb2d9bf3cfe678ef0abbfb41ff41efeea5f3ff5affffa5ffcf00c000000000000300⟩
def t48_401 : Rule := ⟨401, 25, 0, 400, 0x808a2008, 0x0, 36, 0x0, 0x90f000bf00ffff00fe000f0600007ffd0000000000000000000000000000000000000000f0d000fe00eebb00bf00070f000077dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0f000de00dff700b7000f0e0000ffff0000f070007600ffff009d000d0f0000febf0000000000000000000000000000000000000000000000000000000000000000000000000000f07000df00d55700f7000d0f0000daa75000f07000ff00cff300ff000d0f0000febf0000f0b000ff00cff300ff000e0f0000fd7f0000f0b000ef00eaab00fb000e0f0000e55ba000000000000000000000000000000000000000000000000000000000000000000000000000f0b000b900ffff006e000e0f0000fd7f000070f000ed00effb007b000f0d0000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0e000fd00dd77007f000b0f0000bbee000000000000000000000000000000000000000060f0007f00ffff00fd000f090000bffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e000ff00dff700ff000b0b0000dff70000f0e000f70037dc00df000b0f0000ffff0000f0d000fb003bec00ef00070f0000ffff0000d0d000ff00effb00ff0007070000effb00000000000000c0030000000000000000000⟩
def t48_449 : Rule := ⟨449, 28, 0, 448, 0xa00a2008, 0x0, 36, 0x0, 0x70e0f00f00f00f0b0d0f0ffc0000003ff0f0000000000000000000000000000000000000e070f00f00f00f0d0b0f0f6f000000f9f0f0000000000000000000000000000000000000f0f0f00700d00f0f0f050ffd0000007ff050000000000000000000000000000000000000000000000000000000000000000000000000f0f0700600900d0f0f0f0ffe000000bff0f0000000000000000000000000000000000000000000000000000000000000000000000000f0f0b00900600e0f0f0f0ffd0000007ff0f0000000000000000000000000000000000000000000000000000000000000000000000000f0f0f00b00e00f0f0f0a0ffe000000bff0a0000000000000000000000000000000000000d0b0f00f00f00f0e070f0f9f000000f6f0f0000000000000000000000000000000000000b0d0f00f00f00f070e0f0ffc0000003ff0f0000000000000000000000000000000000000f0f0300f00f00c0f0f0f0bfd0000007fe0f0000000000000000000000000000000000000f0f0f00f00f00f0f0f0d075f000000f5d070f060f00f00f00f090f0f037e000000bdc0f0a0f0b00e00b00e0f0a0b0fee000000bbf0e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050f0700d00700d0f05070fdd00000077f0daf090f00f00f00f060f0f03bd0000007ec0f0f0f0f00f00f00f0f0f0e0baf000000fae0b0000000000000000000000000000000000000f0f0300f00f00c0f0f0f07fe000000bfd0f0000000000000000000000003000000c00000⟩
def t48_1249 : Rule := ⟨1249, 26, 0, 1248, 0x20880880, 0x0, 49, 0x3000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e2d0000002c00002b000000000000000000000000000000000000000000002a00000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000000000000000002500000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000023000000000000000000002200000000002100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000001c00001b0000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000017000000000000000000000000000000000000000000000000000000000000160000150000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000001000000000000f000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000700000000000000000000000000000000000000000000060000050000000403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000100, 0xdf191f403fc602ad52b21a41a48e857a8093fc01f464f700b1304f80af13740498f2a597d65a8f26101dc4fa02f10c4e0f5656110a98c153c65a6cdceb3739a593c54326a0449595f0103edc506312a61c077a54cd7315add0349a84c90537bc040926b08101860737c5885e9baae6b52253dcd09240420e98601f1a866846f164804d4b503c3c05e17102194f912992a4f40f8131683863a4b140cf07145514d0f3014e1ac92c294c42f020000850dd050d0d55d05dd7d77507557070507705200008a0cc6128b7734a645db2b62041089e8e7519a1cdde284933005f95866b7748159202493410041c6180865421dde99256f50f1816f5052e67170894764200819d1620d4d9b8505f9424f0a5a401c32867b96a433d31b00e4c7cc1a96ed928c3401a5a0671c7620c17d00cd60519a3ebca6450973007d43089d34d90023652db631906a2e458c76559d3251b8a9064c9e7859c800405178102976ac04dcb331baae4cce37103a9d68042d45010c2aaa02b340cb427c132f468291f8c43d81e301ce80aaa830b9603203b0826eba72106b2d78e9048daeb9820ec08c096e038378ba3d49502a14e1716782d94d4b14a805617cae2dc2c04fc782fb422533d5110c470000d1304457cc5881ef82d3f10d46c3d00d97b185407a03c96963c0ad01524ed67007c391704ca3e37365659a5f61250c9416305849f5a65959cdcbca31013b2901b4221c712d67aa65d759aad9784d34881e4068ec40c9aad52b014d56d64709930140c660d197957140e857aa63027ebca372000e3c8b8062b1694e8902e23cb0008dca3ebd801bd7c53b1000d3c47409172968d4601d13c70004ec53d7e40c655ea17028ea9e98b06630280c990e26b6ab280d4ab55930237160278112cb21e9b559aeba655e6b48e38442d8094dc808c53d3b39a9a65af921a0c682930a486fa59a6a6cec7c5320e89c3e00e6b724a80b503c69693c05e02a18de9b00bc362b08fcb41f7811a33ea220c8b0000e23088abcca442df41e3f20343b4753e86a01528d2b29b41e68e8728540a92bc5d1ec1c07690310370419d75b120971eb4d6084e5d76410dc04c069d0c1555017380c781bc231f894162f4c83e42d302cd4055543080a2b42016b95c08ec7332755d8ccd3b20356e94081e8a0200139a1e793260951d8a4cb9aa6e31a27456098c6db4a6c4009b2cb910c2be00ce90a2653d7c598a06b300be83046e38e605a5802c3149b7695833e32700d8cbcc2569de614c38025a50f2429fa0a1d9b2b0468b98100426e2910e8e674a0af6818f0af6a4997bb842a6101863820082c924049a812eed661a9fa00cc92147bb38598ae71791082046d4dba2652ceed14863300100004a0ee0a0e0eaae0aeebebba0baab0b0a0bb0a1000045f4232943493587280cf0b28aa28e0f3028d25c61c168c81f02f25499489f298408e87a03c3c0ad2b201268f62166158f80619704202490b3bca44ad6755d97a11a3ece06180810d6490203deca09321592c0bb5a8ceb32a5ee0386548c60a3b7c080fa9a9220564c2a3c9a59cecd73b365a63ca831950886a6af072308f405f23b80864f15a6be9a54f19202ec8f501f20c8d00ef262f803fc9015ea1712582584d4ab54063fc02f898fb000000000c00000000000000000000000000000000300000000⟩
def t48_1297 : Rule := ⟨1297, 27, 0, 1296, 0xa0020820, 0x0, 49, 0x30000000002f00000000000000000000000000000000000000000000000000000000002e0000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000002c00000000000000000000000000000000000000000000000000000000000000000000000000000000002b000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000029000000000000000000000000000000000000002800000000000000000000000000000027000000000000000000260000000000000000000000000025000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000021200000000000000000000000000000000000000000000000000000001f0000001e00000000001d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000130000001200000000000000000000000000000000000000000000000000000011100000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000c000000000000000000000000000b0000000000000000000a0000000000000000000000000000000900000000000000000000000000000000000000080000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000002000000000100, 0xd20ba29de251d80b1c2763355cc9d834e027458b768ae087020d877dc087ca77cf12958abea25684f3dda3d2037dd270800dd7232776529a0b8f1ad86d7927a4f2e0a6859dd8c8d7700b1e4566f164e0a3023651e0690b459c80ca0b194f9951b4e03e2cd16d092c2d0040d4a5e28b5a170100783860794738bc02ea68942737032389dc55252858553762c8c0dcd81629ab809d26640252c692058621c6969693489250869385801998760d5efd22035d9288430d8862c3892270c1228675c0887fb57070e80ecadf0205b5f04a940d7016a10f5e5080f7a3b02b0d021669a2cf093d1859b241646919418e65247c60f38a699480cec42e5d09018876ae95287d7d2856ba9d22406075b813b30852750692a897c3384b6572288d59e12cc3d62a86905d8520d3902a920d1e067b11d8580c30252744ed90b47086a806c701e33d221c815690a225f1af14fa4f588a06954234887ccb400e0a0a01b1eae044ab0001e14b4000ea110bab4e40a0a0b0ab5b001c4cc6ab349cf0125e14b5840f361cea93313400e5e08f12491af9318235061dab2558ea74905c824c6fa46184f2058fa0d600b7482bf6dc4ac44113a1379fe821de00970af2502286d52d429bdc00852327f69fd8c8520037e681785792880e93c4c8134c61f08d4a2c5c283538a1720f4931c42313c6b06cd83c51982cc80233250343c1c058cc80233826453c27390a117c266461e138cb5eca484121a3b5e32c4b4919983d44a0a3607c9204e20f7724f541baae415f18ddf08b10863d09ca0cbd62265d6d25888c462a4341c1a891322258797598897e30c7e9119ae9e1a444c89158382c254623111a4b6ba6446bd305390bc6108d10fbb18fa82755d82af24eef04720493e06c50522bc199892d234c7adc5848212537ad31c878626643e88509ce43ca2641cc401331a0383c2c0a4cc401334198a3c1b360d63c8c4238c92f04e851cac143a3452b10f8632c81323c9701149ea1e8167ec004a131bf96fe4c4a1003bd942b4ab61440a4f50e9007b8417f9ec85c88223523b6fd412ed006b05f1a04f218625f632413a092e571aa4d5b860ac418c9f589248f107a7002c8cc957386cf021ad287a480f392cd563323800dad00d05050272d5d088570002d2878000d52207578d8050507052d33e112c42a960511af25f28f58fa445096a813844bcc780e36015610e2d09b722e4a40c301a1b88de6078b0495409cb04a1ba0961546bc334879ab1144ea6d21cc3e9154960ae4a10cdc81dae060244b95d6a14bebe14a9756e118090ba74237301299651cf063e24a67182989626824d9a18bc90f345966840b0d40dc5ef010a7af085680eb029520fada040fb5370170e0eadfe1103ae6144830e4491c34611b0c21149bac044bf7ab06e199801a1c9610a4912c96969638461a049634a402664b901d594681b3b031346ecaa1a14a4aa3b91c4c0ece4291657403d1ce29e061c1e0080e85ad147a52b0200b43490b68b347c072d8a99f298d0530139a2d096078a6c40c507268f66a278d00eeb131bb9a165074f25e49eb61b58f1d0594a6ee4c4ebb0010e4bbec04bc5bbcf216a457d51a948f3ee53e103bee1b040e107516ed1a2e4072c1b933aacc6e438d01b8a47b945d04b0000000000000003000000000000000000c000000000000000⟩

def stage48 : List Rule := [t48_64, t48_17, t48_97, t48_193, t48_241, t48_337, t48_433, t48_577, t48_673, t48_769, t48_1009, t48_113, t48_1153, t48_1201, t48_257, t48_353, t48_401, t48_449, t48_1249, t48_1297]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem pass48 : ∀ r ∈ stage48, Rule.Good data 24 2 r := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

def gate48 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t48_64)) (rightSide 2 us vs t48_64.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_64.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 64) 64) (Nat.mod b 64)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_17.mark) (rightSide 2 us vs t48_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 17) 17) (Nat.mod b 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_97.mark) (rightSide 2 us vs t48_97.mark)) (Nat.mul n (shortCode t48_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_193.mark) (rightSide 2 us vs t48_193.mark)) (Nat.mul n (shortCode t48_193 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_241.mark) (rightSide 2 us vs t48_241.mark)) (Nat.mul n (shortCode t48_241 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_337.mark) (rightSide 2 us vs t48_337.mark)) (Nat.mul n (shortCode t48_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_433.mark) (rightSide 2 us vs t48_433.mark)) (Nat.mul n (shortCode t48_433 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_577.mark) (rightSide 2 us vs t48_577.mark)) (Nat.mul n (shortCode t48_577 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_673.mark) (rightSide 2 us vs t48_673.mark)) (Nat.mul n (shortCode t48_673 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_769.mark) (rightSide 2 us vs t48_769.mark)) (Nat.mul n (shortCode t48_769 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1009.mark) (rightSide 2 us vs t48_1009.mark)) (Nat.mul n (shortCode t48_1009 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_113.mark) (rightSide 2 us vs t48_113.mark)) (Nat.mul n (shortCode t48_113 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1153.mark) (rightSide 2 us vs t48_1153.mark)) (Nat.mul n (shortCode t48_1153 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1201.mark) (rightSide 2 us vs t48_1201.mark)) (Nat.mul n (shortCode t48_1201 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_257.mark) (rightSide 2 us vs t48_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 16) 257) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 16) 257) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_353.mark) (rightSide 2 us vs t48_353.mark)) (Nat.mul n (shortCode t48_353 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_401.mark) (rightSide 2 us vs t48_401.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_401.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 401) 25) 401) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 401) 25) 401) 36)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_449.mark) (rightSide 2 us vs t48_449.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_449.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 449) 28) 449) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 449) 28) 449) 36)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1249.mark) (rightSide 2 us vs t48_1249.mark)) (Nat.mul n (shortCode t48_1249 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1297.mark) (rightSide 2 us vs t48_1297.mark)) (Nat.mul n (shortCode t48_1297 a b)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric48 : Keeps data 24 2 gate48 := by
  have e : gate48 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage48 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass48 he hu hv hx hy hc

def go48 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate48 us vs a b) 0

theorem safe48 : Solves data 24 go48 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.stop numeric48 he hu hv hx hy hc h

def go24 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 12 us vs a b (gate24 us vs a b) (go48 us vs)

theorem safe24 : Solves data 12 go24 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric24 safe48 he hu hv hx hy hc h

def go12 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 6 us vs a b (gate12 us vs a b) (go24 us vs)

theorem safe12 : Solves data 6 go12 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric12 safe24 he hu hv hx hy hc h

def go6 (us vs : List Nat) (a b : Nat) : Bool :=
  check 3 2 us vs a b (gate6 us vs a b) (go12 us vs)

theorem safe6 : Solves data 2 go6 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inr rfl) numeric6 safe12 he hu hv hx hy hc h

def go4 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate4 us vs a b) 0 || go6 us vs a b

theorem verified : Safe data go4 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.precheck (gate := gate4) (go := go6) numeric4 safe6 he hu hv hx hy hc h

end ElevenNeg

namespace ElevenNeg
open LiftGrid11m

def startSet := first seed (seed.oct.two::odds)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1000 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1001 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1002 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1011120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r13] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1011121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r2] [r13] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1011122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r11] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r5] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case10222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11000 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11001 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11002 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r23, r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1101212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r7] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11021120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11021121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110211220 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r19, r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110211222 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r23, r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102220 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r13, r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1102222 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r11] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111101220 :
    visit data seed go4 [r29, r31] [r13, r7, r5, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111012210 :
    visit data seed go4 [r31] [r23, r13, r7, r5, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111012211 :
    visit data seed go4 [r31] [r29, r23, r13, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111012212 :
    visit data seed go4 [r31] [r23, r13, r7, r5, r3, r2] [r29, r19, r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111101222 :
    visit data seed go4 [r29, r31] [r13, r7, r5, r3, r2] [r23, r19, r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111020 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111022 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r5, r3, r2] [] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r5, r3, r2] [r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112200 :
    visit data seed go4 [r31] [r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r23.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112201 :
    visit data seed go4 [r31] [r29, r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112202 :
    visit data seed go4 [r31] [r13, r11, r7, r5, r3, r2] [r29, r19, r17] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122100 :
    visit data seed go4 [] [r23, r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land (Nat.land startSet (Nat.xor seed.all r29.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122101 :
    visit data seed go4 [] [r31, r23, r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122102 :
    visit data seed go4 [] [r23, r13, r11, r7, r5, r3, r2] [r31, r19, r17] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r7, r5, r3, r2] [r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122120 :
    visit data seed go4 [] [r23, r13, r11, r7, r5, r3, r2] [r29, r19, r17] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122121 :
    visit data seed go4 [] [r31, r23, r13, r11, r7, r5, r3, r2] [r29, r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111122122 :
    visit data seed go4 [] [r23, r13, r11, r7, r5, r3, r2] [r31, r29, r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112220 :
    visit data seed go4 [r31] [r13, r11, r7, r5, r3, r2] [r23, r19, r17] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112221 :
    visit data seed go4 [r31] [r29, r13, r11, r7, r5, r3, r2] [r23, r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111112222 :
    visit data seed go4 [r31] [r13, r11, r7, r5, r3, r2] [r29, r23, r19, r17] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r5, r3, r2] [r13] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r7, r5, r3, r2] [r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r5, r3, r2] [r23, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r19, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r17, r13] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r3, r2] [r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112220 :
    visit data seed go4 [r29, r31] [r11, r7, r5, r3, r2] [r19, r17, r13] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111122210 :
    visit data seed go4 [r31] [r23, r11, r7, r5, r3, r2] [r19, r17, r13] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111122211 :
    visit data seed go4 [r31] [r29, r23, r11, r7, r5, r3, r2] [r19, r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111122212 :
    visit data seed go4 [r31] [r23, r11, r7, r5, r3, r2] [r29, r19, r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111112222 :
    visit data seed go4 [r29, r31] [r11, r7, r5, r3, r2] [r23, r19, r17, r13] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r5, r3, r2] [r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r17, r11] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r3, r2] [r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111121220 :
    visit data seed go4 [r29, r31] [r13, r7, r5, r3, r2] [r19, r17, r11] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111121221 :
    visit data seed go4 [r29, r31] [r23, r13, r7, r5, r3, r2] [r19, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111121222 :
    visit data seed go4 [r29, r31] [r13, r7, r5, r3, r2] [r23, r19, r17, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r13, r11] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r3, r2] [r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r3, r2] [r17, r13, r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112020 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r13, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112022 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121010 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111210110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111210111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111210112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r5, r3, r2] [r23, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121012 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r19, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121020 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121022 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121100 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121102 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r19, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211100 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r5, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211101 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111020 :
    visit data seed go4 [r31] [r17, r13, r11, r5, r3, r2] [r23, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111021 :
    visit data seed go4 [r31] [r29, r17, r13, r11, r5, r3, r2] [r23, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121110220 :
    visit data seed go4 [] [r17, r13, r11, r5, r3, r2] [r29, r23, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121110221 :
    visit data seed go4 [] [r31, r17, r13, r11, r5, r3, r2] [r29, r23, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121110222 :
    visit data seed go4 [] [r17, r13, r11, r5, r3, r2] [r31, r29, r23, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211110 :
    visit data seed go4 [r29, r31] [r19, r17, r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r13, r11, r5, r3, r2] [r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111120 :
    visit data seed go4 [r31] [r19, r17, r13, r11, r5, r3, r2] [r23, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111121 :
    visit data seed go4 [r31] [r29, r19, r17, r13, r11, r5, r3, r2] [r23, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121111220 :
    visit data seed go4 [] [r19, r17, r13, r11, r5, r3, r2] [r29, r23, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121111221 :
    visit data seed go4 [] [r31, r19, r17, r13, r11, r5, r3, r2] [r29, r23, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121111222 :
    visit data seed go4 [] [r19, r17, r13, r11, r5, r3, r2] [r31, r29, r23, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211120 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r5, r3, r2] [r19, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r5, r3, r2] [r19, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111220 :
    visit data seed go4 [r31] [r17, r13, r11, r5, r3, r2] [r23, r19, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112111221 :
    visit data seed go4 [r31] [r29, r17, r13, r11, r5, r3, r2] [r23, r19, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121112220 :
    visit data seed go4 [] [r17, r13, r11, r5, r3, r2] [r29, r23, r19, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121112221 :
    visit data seed go4 [] [r31, r17, r13, r11, r5, r3, r2] [r29, r23, r19, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121112222 :
    visit data seed go4 [] [r17, r13, r11, r5, r3, r2] [r31, r29, r23, r19, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112100 :
    visit data seed go4 [r31] [r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r23.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112101 :
    visit data seed go4 [r31] [r29, r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121020 :
    visit data seed go4 [] [r19, r13, r11, r5, r3, r2] [r29, r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r23.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121021 :
    visit data seed go4 [] [r31, r19, r13, r11, r5, r3, r2] [r29, r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121022 :
    visit data seed go4 [] [r19, r13, r11, r5, r3, r2] [r31, r29, r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r5, r3, r2] [r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112120 :
    visit data seed go4 [r31] [r19, r13, r11, r5, r3, r2] [r23, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112121 :
    visit data seed go4 [r31] [r29, r19, r13, r11, r5, r3, r2] [r23, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121220 :
    visit data seed go4 [] [r19, r13, r11, r5, r3, r2] [r29, r23, r17, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121221 :
    visit data seed go4 [] [r31, r19, r13, r11, r5, r3, r2] [r29, r23, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121121222 :
    visit data seed go4 [] [r19, r13, r11, r5, r3, r2] [r31, r29, r23, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211220 :
    visit data seed go4 [r29, r31] [r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122100 :
    visit data seed go4 [] [r23, r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r29.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122101 :
    visit data seed go4 [] [r31, r23, r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122102 :
    visit data seed go4 [] [r23, r13, r11, r5, r3, r2] [r31, r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112212 :
    visit data seed go4 [r31] [r23, r13, r11, r5, r3, r2] [r29, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112220 :
    visit data seed go4 [r31] [r13, r11, r5, r3, r2] [r23, r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112112221 :
    visit data seed go4 [r31] [r29, r13, r11, r5, r3, r2] [r23, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122220 :
    visit data seed go4 [] [r13, r11, r5, r3, r2] [r29, r23, r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122221 :
    visit data seed go4 [] [r31, r13, r11, r5, r3, r2] [r29, r23, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121122222 :
    visit data seed go4 [] [r13, r11, r5, r3, r2] [r31, r29, r23, r19, r17, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r5, r3, r2] [r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112121120 :
    visit data seed go4 [r31] [r19, r17, r11, r5, r3, r2] [r23, r13, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112121121 :
    visit data seed go4 [r31] [r29, r19, r17, r11, r5, r3, r2] [r23, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121211220 :
    visit data seed go4 [] [r19, r17, r11, r5, r3, r2] [r29, r23, r13, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121211221 :
    visit data seed go4 [] [r31, r19, r17, r11, r5, r3, r2] [r29, r23, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121211222 :
    visit data seed go4 [] [r19, r17, r11, r5, r3, r2] [r31, r29, r23, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r3, r2] [r19, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121220 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r17, r13, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r3, r2] [r17, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11121222 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r3, r2] [r19, r17, r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112200 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122010 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122011 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122012 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112202 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122100 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122102 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221110 :
    visit data seed go4 [r29, r31] [r19, r17, r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r13, r5, r3, r2] [r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221112 :
    visit data seed go4 [r29, r31] [r19, r17, r13, r5, r3, r2] [r23, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221120 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r3, r2] [r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r5, r3, r2] [r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112211220 :
    visit data seed go4 [r31] [r17, r13, r5, r3, r2] [r23, r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112211221 :
    visit data seed go4 [r31] [r29, r17, r13, r5, r3, r2] [r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112220 :
    visit data seed go4 [] [r17, r13, r5, r3, r2] [r29, r23, r19, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112221 :
    visit data seed go4 [] [r31, r17, r13, r5, r3, r2] [r29, r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122112222 :
    visit data seed go4 [] [r17, r13, r5, r3, r2] [r31, r29, r23, r19, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221210 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r3, r2] [r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r5, r3, r2] [r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212120 :
    visit data seed go4 [r31] [r19, r13, r5, r3, r2] [r23, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212121 :
    visit data seed go4 [r31] [r29, r19, r13, r5, r3, r2] [r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121220 :
    visit data seed go4 [] [r19, r13, r5, r3, r2] [r29, r23, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121221 :
    visit data seed go4 [] [r31, r19, r13, r5, r3, r2] [r29, r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122121222 :
    visit data seed go4 [] [r19, r13, r5, r3, r2] [r31, r29, r23, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221220 :
    visit data seed go4 [r29, r31] [r13, r5, r3, r2] [r19, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221221 :
    visit data seed go4 [r29, r31] [r23, r13, r5, r3, r2] [r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212220 :
    visit data seed go4 [r31] [r13, r5, r3, r2] [r23, r19, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112212221 :
    visit data seed go4 [r31] [r29, r13, r5, r3, r2] [r23, r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122122220 :
    visit data seed go4 [] [r13, r5, r3, r2] [r29, r23, r19, r17, r11, r7] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122122221 :
    visit data seed go4 [] [r31, r13, r5, r3, r2] [r29, r23, r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122122222 :
    visit data seed go4 [] [r13, r5, r3, r2] [r31, r29, r23, r19, r17, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122210 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r3, r2] [r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222120 :
    visit data seed go4 [r29, r31] [r17, r5, r3, r2] [r19, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222121 :
    visit data seed go4 [r29, r31] [r23, r17, r5, r3, r2] [r19, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222122 :
    visit data seed go4 [r29, r31] [r17, r5, r3, r2] [r23, r19, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122220 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222210 :
    visit data seed go4 [r29, r31] [r19, r5, r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222110 :
    visit data seed go4 [r31] [r23, r19, r5, r3, r2] [r17, r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222111 :
    visit data seed go4 [r31] [r29, r23, r19, r5, r3, r2] [r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222112 :
    visit data seed go4 [r31] [r23, r19, r5, r3, r2] [r29, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111222212 :
    visit data seed go4 [r29, r31] [r19, r5, r3, r2] [r23, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122222 :
    visit data seed go4 [r23, r29, r31] [r5, r3, r2] [r19, r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r13, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r17, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r13, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r3, r2] [r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r3, r2] [r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121112210 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122120 :
    visit data seed go4 [] [r23, r13, r11, r7, r3, r2] [r29, r19, r17, r5] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122121 :
    visit data seed go4 [] [r31, r23, r13, r11, r7, r3, r2] [r29, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211122122 :
    visit data seed go4 [] [r23, r13, r11, r7, r3, r2] [r31, r29, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r3, r2] [r23, r19, r17, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r7, r3, r2] [r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112112112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r3, r2] [r23, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r3, r2] [r19, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r3, r2] [r17, r13, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r3, r2] [r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11211222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r3, r2] [r19, r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r11, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r3, r2] [r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r17, r11, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r3, r2] [r17, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r3, r2] [r19, r17, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r3, r2] [r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212220 :
    visit data seed go4 [r23, r29, r31] [r7, r3, r2] [r17, r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r3, r2] [r17, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11212222 :
    visit data seed go4 [r23, r29, r31] [r7, r3, r2] [r19, r17, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r3, r2] [r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r3, r2] [r19, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r3, r2] [r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211220 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r19, r17, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r3, r2] [r19, r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112211222 :
    visit data seed go4 [r29, r31] [r13, r11, r3, r2] [r23, r19, r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221200 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r13, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221201 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221202 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r19, r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112212110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112212111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r3, r2] [r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112212112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r3, r2] [r23, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r3, r2] [r19, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221220 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r17, r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r3, r2] [r17, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221222 :
    visit data seed go4 [r23, r29, r31] [r11, r3, r2] [r19, r17, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122200 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r11, r7, r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122202 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r3, r2] [r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r3, r2] [r19, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222120 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r17, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r3, r2] [r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222122 :
    visit data seed go4 [r23, r29, r31] [r13, r3, r2] [r19, r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122220 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r3, r2] [r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222220 :
    visit data seed go4 [r23, r29, r31] [r3, r2] [r17, r13, r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222221 :
    visit data seed go4 [r23, r29, r31] [r19, r3, r2] [r17, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11222222 :
    visit data seed go4 [r23, r29, r31] [r3, r2] [r19, r17, r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12000 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r19, r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r17, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r19, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12012210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12012211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12012212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r19, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202020 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202022 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202200 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r11, r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202202 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022120 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120221210 :
    visit data seed go4 [r29, r31] [r19, r13, r2] [r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120221211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202212120 :
    visit data seed go4 [r31] [r19, r13, r2] [r23, r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202212121 :
    visit data seed go4 [r31] [r29, r19, r13, r2] [r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202212122 :
    visit data seed go4 [r31] [r19, r13, r2] [r29, r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022122 :
    visit data seed go4 [r23, r29, r31] [r13, r2] [r19, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202220 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022210 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120222110 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120222111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202221120 :
    visit data seed go4 [r31] [r19, r17, r2] [r23, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202221121 :
    visit data seed go4 [r31] [r29, r19, r17, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022211220 :
    visit data seed go4 [] [r19, r17, r2] [r29, r23, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022211221 :
    visit data seed go4 [] [r31, r19, r17, r2] [r29, r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022211222 :
    visit data seed go4 [] [r19, r17, r2] [r31, r29, r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022212 :
    visit data seed go4 [r23, r29, r31] [r17, r2] [r19, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022220 :
    visit data seed go4 [r23, r29, r31] [r2] [r17, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120222210 :
    visit data seed go4 [r29, r31] [r19, r2] [r17, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case120222211 :
    visit data seed go4 [r29, r31] [r23, r19, r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202222120 :
    visit data seed go4 [r31] [r19, r2] [r23, r17, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022221210 :
    visit data seed go4 [] [r29, r19, r2] [r23, r17, r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022221211 :
    visit data seed go4 [] [r31, r29, r19, r2] [r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022221212 :
    visit data seed go4 [] [r29, r19, r2] [r31, r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202222122 :
    visit data seed go4 [r31] [r19, r2] [r29, r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022222 :
    visit data seed go4 [r23, r29, r31] [r2] [r19, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121000 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121001 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210020 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210022 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12101200 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r13, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121012010 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r13, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121012011 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121012012 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r23, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12101202 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12101220 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r17, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121012210 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r17, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210122110 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r17, r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210122111 :
    visit data seed go4 [r31] [r29, r23, r19, r11, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210122112 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r29, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121012212 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r23, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12101222 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12102220 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r17, r13, r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12102221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12102222 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r5, r2] [r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r5, r2] [r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r5, r2] [r19, r17, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211112210 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r5, r2] [r19, r17, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211112211 :
    visit data seed go4 [r31] [r29, r23, r13, r11, r7, r5, r2] [r19, r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211112212 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r5, r2] [r29, r19, r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r5, r2] [r23, r19, r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r2] [r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112210 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r7, r5, r2] [r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211122120 :
    visit data seed go4 [r31] [r19, r11, r7, r5, r2] [r23, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111221210 :
    visit data seed go4 [] [r29, r19, r11, r7, r5, r2] [r23, r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111221211 :
    visit data seed go4 [] [r31, r29, r19, r11, r7, r5, r2] [r23, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111221212 :
    visit data seed go4 [] [r29, r19, r11, r7, r5, r2] [r31, r23, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211122122 :
    visit data seed go4 [r31] [r19, r11, r7, r5, r2] [r29, r23, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r2] [r19, r17, r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r5, r2] [r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112120 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r17, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r7, r5, r2] [r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r2] [r19, r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r5, r2] [r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122120 :
    visit data seed go4 [r29, r31] [r17, r7, r5, r2] [r19, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122121 :
    visit data seed go4 [r29, r31] [r23, r17, r7, r5, r2] [r19, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122122 :
    visit data seed go4 [r29, r31] [r17, r7, r5, r2] [r23, r19, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112220 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122210 :
    visit data seed go4 [r29, r31] [r19, r7, r5, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122211 :
    visit data seed go4 [r29, r31] [r23, r19, r7, r5, r2] [r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211222120 :
    visit data seed go4 [r31] [r19, r7, r5, r2] [r23, r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211222121 :
    visit data seed go4 [r31] [r29, r19, r7, r5, r2] [r23, r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211222122 :
    visit data seed go4 [r31] [r19, r7, r5, r2] [r29, r23, r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112222 :
    visit data seed go4 [r23, r29, r31] [r7, r5, r2] [r19, r17, r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212000 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212001 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212002 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212020 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120220 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r17, r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121202210 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r17, r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121202211 :
    visit data seed go4 [r29, r31] [r23, r19, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121202212 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r23, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120222 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121000 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r7, r3] (Nat.land (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121001 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121002 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121020 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121210210 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212102110 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r17, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212102111 :
    visit data seed go4 [r31] [r29, r23, r19, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212102112 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r29, r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121210212 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r23, r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121022 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r5, r2] [r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r5, r2] [r19, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r5, r2] [r17, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r2] [r19, r17, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121200 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212010 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212120110 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212120111 :
    visit data seed go4 [r31] [r29, r23, r19, r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212120112 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r29, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212012 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r23, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121202 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r5, r2] [r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r5, r2] [r19, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121220 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212210 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212122110 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221110 :
    visit data seed go4 [] [r29, r23, r19, r11, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221111 :
    visit data seed go4 [] [r31, r29, r23, r19, r11, r5, r2] [r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221112 :
    visit data seed go4 [] [r29, r23, r19, r11, r5, r2] [r31, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212122112 :
    visit data seed go4 [r31] [r23, r19, r11, r5, r2] [r29, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212122120 :
    visit data seed go4 [r31] [r19, r11, r5, r2] [r23, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221210 :
    visit data seed go4 [] [r29, r19, r11, r5, r2] [r23, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221211 :
    visit data seed go4 [] [r31, r29, r19, r11, r5, r2] [r23, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221212 :
    visit data seed go4 [] [r29, r19, r11, r5, r2] [r31, r23, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221220 :
    visit data seed go4 [] [r19, r11, r5, r2] [r29, r23, r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221221 :
    visit data seed go4 [] [r31, r19, r11, r5, r2] [r29, r23, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121221222 :
    visit data seed go4 [] [r19, r11, r5, r2] [r31, r29, r23, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121222 :
    visit data seed go4 [r23, r29, r31] [r11, r5, r2] [r19, r17, r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212200 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122020 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121220210 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r17, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121220211 :
    visit data seed go4 [r29, r31] [r23, r19, r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121220212 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122022 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122100 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122101 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122102 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r19, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r5, r2] [r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r2] [r19, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122120 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121221210 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121221211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r5, r2] [r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212212120 :
    visit data seed go4 [r31] [r19, r13, r5, r2] [r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212212121 :
    visit data seed go4 [r31] [r29, r19, r13, r5, r2] [r23, r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122121220 :
    visit data seed go4 [] [r19, r13, r5, r2] [r29, r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122121221 :
    visit data seed go4 [] [r31, r19, r13, r5, r2] [r29, r23, r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122121222 :
    visit data seed go4 [] [r19, r13, r5, r2] [r31, r29, r23, r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r2] [r19, r17, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122200 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222010 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r13, r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222011 :
    visit data seed go4 [r29, r31] [r23, r19, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222012 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122202 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122210 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222110 :
    visit data seed go4 [r29, r31] [r19, r17, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r5, r2] [r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212221120 :
    visit data seed go4 [r31] [r19, r17, r5, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212221121 :
    visit data seed go4 [r31] [r29, r19, r17, r5, r2] [r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211220 :
    visit data seed go4 [] [r19, r17, r5, r2] [r29, r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211221 :
    visit data seed go4 [] [r31, r19, r17, r5, r2] [r29, r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211222 :
    visit data seed go4 [] [r19, r17, r5, r2] [r31, r29, r23, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122212 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r2] [r19, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122220 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121222210 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222110 :
    visit data seed go4 [r31] [r23, r19, r5, r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222111 :
    visit data seed go4 [r31] [r29, r23, r19, r5, r2] [r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222112 :
    visit data seed go4 [r31] [r23, r19, r5, r2] [r29, r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222120 :
    visit data seed go4 [r31] [r19, r5, r2] [r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122221210 :
    visit data seed go4 [] [r29, r19, r5, r2] [r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122221211 :
    visit data seed go4 [] [r31, r29, r19, r5, r2] [r23, r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122221212 :
    visit data seed go4 [] [r29, r19, r5, r2] [r31, r23, r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222122 :
    visit data seed go4 [r31] [r19, r5, r2] [r29, r23, r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122222 :
    visit data seed go4 [r23, r29, r31] [r5, r2] [r19, r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12201220 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r17, r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12201221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12201222 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r19, r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122020 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122021 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122100 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221010 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221011 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221020 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221022 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211010 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211011 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211012 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r19, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111100 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r19.col)) (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111101 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111102 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r2] [r23, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r7, r2] [r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111120 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r2] [r19, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r11, r7, r2] [r19, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111122 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r7, r2] [r23, r19, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r2] [r17, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111211 :
    visit data seed go4 [r29, r31] [r23, r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r7, r2] [r23, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r2] [r19, r17, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211200 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r13, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211201 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211202 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112110 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121110 :
    visit data seed go4 [r31] [r23, r19, r17, r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121111 :
    visit data seed go4 [r31] [r29, r23, r19, r17, r11, r7, r2] [r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211211120 :
    visit data seed go4 [] [r23, r19, r17, r11, r7, r2] [r29, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211211121 :
    visit data seed go4 [] [r31, r23, r19, r17, r11, r7, r2] [r29, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211211122 :
    visit data seed go4 [] [r23, r19, r17, r11, r7, r2] [r31, r29, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r7, r2] [r23, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112120 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121210 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r2] [r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221121211 :
    visit data seed go4 [r31] [r29, r23, r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211212120 :
    visit data seed go4 [] [r23, r17, r11, r7, r2] [r29, r19, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r31.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211212121 :
    visit data seed go4 [] [r31, r23, r17, r11, r7, r2] [r29, r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211212122 :
    visit data seed go4 [] [r23, r17, r11, r7, r2] [r31, r29, r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112122 :
    visit data seed go4 [r29, r31] [r17, r11, r7, r2] [r23, r19, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211220 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r2] [r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r2] [r19, r17, r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221200 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221202 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r7, r2] [r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121120 :
    visit data seed go4 [r29, r31] [r17, r13, r7, r2] [r19, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121121 :
    visit data seed go4 [r29, r31] [r23, r17, r13, r7, r2] [r19, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121122 :
    visit data seed go4 [r29, r31] [r17, r13, r7, r2] [r23, r19, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r2] [r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212200 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r13, r11, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212201 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212202 :
    visit data seed go4 [r23, r29, r31] [r7, r2] [r19, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12212210 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122110 :
    visit data seed go4 [r29, r31] [r19, r17, r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r7, r2] [r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122112 :
    visit data seed go4 [r29, r31] [r19, r17, r7, r2] [r23, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122120 :
    visit data seed go4 [r29, r31] [r17, r7, r2] [r19, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122121 :
    visit data seed go4 [r29, r31] [r23, r17, r7, r2] [r19, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221221220 :
    visit data seed go4 [r31] [r17, r7, r2] [r23, r19, r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221221221 :
    visit data seed go4 [r31] [r29, r17, r7, r2] [r23, r19, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221221222 :
    visit data seed go4 [r31] [r17, r7, r2] [r29, r23, r19, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r17, r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r2] [r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r2] [r19, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221120 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r2] [r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r2] [r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211220 :
    visit data seed go4 [r29, r31] [r13, r11, r2] [r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r2] [r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112220 :
    visit data seed go4 [r31] [r13, r11, r2] [r23, r19, r17, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112221 :
    visit data seed go4 [r31] [r29, r13, r11, r2] [r23, r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112222 :
    visit data seed go4 [r31] [r13, r11, r2] [r29, r23, r19, r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221200 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r13, r7, r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r17.col)) (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221201 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221202 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221210 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r2] [r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212120 :
    visit data seed go4 [r29, r31] [r17, r11, r2] [r19, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r2] [r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212122 :
    visit data seed go4 [r29, r31] [r17, r11, r2] [r23, r19, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221220 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r17, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212210 :
    visit data seed go4 [r29, r31] [r19, r11, r2] [r17, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r2] [r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222122120 :
    visit data seed go4 [r31] [r19, r11, r2] [r23, r17, r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222122121 :
    visit data seed go4 [r31] [r29, r19, r11, r2] [r23, r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222122122 :
    visit data seed go4 [r31] [r19, r11, r2] [r29, r23, r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12221222 :
    visit data seed go4 [r23, r29, r31] [r11, r2] [r19, r17, r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r2] [r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r17, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r7, r5, r3] startSet = true := by decide +kernel

theorem case100 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := 
  branch case1000 case1001 case1002

theorem case1010 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case10100 case10101 case10102

theorem case101112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r13] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case1011120 case1011121 case1011122

theorem case10111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case101110 case101111 case101112

theorem case1011 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case10110 case10111 case10112

theorem case1012 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case10120 case10121 case10122

theorem case101 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case1010 case1011 case1012

theorem case1020 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case10200 case10201 case10202

theorem case10212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case102120 case102121 case102122

theorem case1021 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case10210 case10211 case10212

theorem case1022 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case10220 case10221 case10222

theorem case102 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case1020 case1021 case1022

theorem case10 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case100 case101 case102

theorem case1100 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case11000 case11001 case11002

theorem case11011122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110111220 case110111221 case110111222

theorem case1101112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11011120 case11011121 case11011122

theorem case110111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1101110 case1101111 case1101112

theorem case11011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110110 case110111 case110112

theorem case110121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1101210 case1101211 case1101212

theorem case11012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110120 case110121 case110122

theorem case1101 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11010 case11011 case11012

theorem case11020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case110200 case110201 case110202

theorem case110210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := 
  branch case1102100 case1102101 case1102102

theorem case11021122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110211220 case110211221 case110211222

theorem case1102112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11021120 case11021121 case11021122

theorem case110211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1102110 case1102111 case1102112

theorem case110212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1102120 case1102121 case1102122

theorem case11021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110210 case110211 case110212

theorem case110221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1102210 case1102211 case1102212

theorem case110222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1102220 case1102221 case1102222

theorem case11022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110220 case110221 case110222

theorem case1102 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11020 case11021 case11022

theorem case110 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1100 case1101 case1102

theorem case111011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1110110 case1110111 case1110112

theorem case11101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case111010 case111011 case111012

theorem case11102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case111020 case111021 case111022

theorem case1110 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case11100 case11101 case11102

theorem case111101221 :
    visit data seed go4 [r29, r31] [r23, r13, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1111012210 case1111012211 case1111012212

theorem case11110122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case111101220 case111101221 case111101222

theorem case1111012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case11110120 case11110121 case11110122

theorem case111101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1111010 case1111011 case1111012

theorem case11110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case111100 case111101 case111102

theorem case1111102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r17] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case11111020 case11111021 case11111022

theorem case111110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1111100 case1111101 case1111102

theorem case111111220 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := 
  branch case1111112200 case1111112201 case1111112202

theorem case1111112210 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r5, r3, r2] [r19, r17] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := 
  branch case11111122100 case11111122101 case11111122102

theorem case1111112212 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r5, r3, r2] [r29, r19, r17] startSet = true := 
  branch case11111122120 case11111122121 case11111122122

theorem case111111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r5, r3, r2] [r19, r17] startSet = true := 
  branch case1111112210 case1111112211 case1111112212

theorem case111111222 :
    visit data seed go4 [r29, r31] [r13, r11, r7, r5, r3, r2] [r23, r19, r17] startSet = true := 
  branch case1111112220 case1111112221 case1111112222

theorem case11111122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r19, r17] startSet = true := 
  branch case111111220 case111111221 case111111222

theorem case1111112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [r17] startSet = true := 
  branch case11111120 case11111121 case11111122

theorem case111111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r3, r2] [] startSet = true := 
  branch case1111110 case1111111 case1111112

theorem case11111211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r5, r3, r2] [r13] startSet = true := 
  branch case111112110 case111112111 case111112112

theorem case1111121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r5, r3, r2] [r13] startSet = true := 
  branch case11111210 case11111211 case11111212

theorem case111112221 :
    visit data seed go4 [r29, r31] [r23, r11, r7, r5, r3, r2] [r19, r17, r13] startSet = true := 
  branch case1111122210 case1111122211 case1111122212

theorem case11111222 :
    visit data seed go4 [r23, r29, r31] [r11, r7, r5, r3, r2] [r19, r17, r13] startSet = true := 
  branch case111112220 case111112221 case111112222

theorem case1111122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r17, r13] startSet = true := 
  branch case11111220 case11111221 case11111222

theorem case111112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [r13] startSet = true := 
  branch case1111120 case1111121 case1111122

theorem case11111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r3, r2] [] startSet = true := 
  branch case111110 case111111 case111112

theorem case11112122 :
    visit data seed go4 [r23, r29, r31] [r13, r7, r5, r3, r2] [r19, r17, r11] startSet = true := 
  branch case111121220 case111121221 case111121222

theorem case1111212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r17, r11] startSet = true := 
  branch case11112120 case11112121 case11112122

theorem case111121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r3, r2] [r11] startSet = true := 
  branch case1111210 case1111211 case1111212

theorem case111122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r13, r11] startSet = true := 
  branch case1111220 case1111221 case1111222

theorem case11112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [r11] startSet = true := 
  branch case111120 case111121 case111122

theorem case1111 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r3, r2] [] startSet = true := 
  branch case11110 case11111 case11112

theorem case1112012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case11120120 case11120121 case11120122

theorem case111201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1112010 case1112011 case1112012

theorem case111202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1112020 case1112021 case1112022

theorem case11120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case111200 case111201 case111202

theorem case11121011 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case111210110 case111210111 case111210112

theorem case1112101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case11121010 case11121011 case11121012

theorem case1112102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case11121020 case11121021 case11121022

theorem case111210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1112100 case1112101 case1112102

theorem case1112110 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case11121100 case11121101 case11121102

theorem case1112111022 :
    visit data seed go4 [r31] [r17, r13, r11, r5, r3, r2] [r29, r23, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := 
  branch case11121110220 case11121110221 case11121110222

theorem case111211102 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r5, r3, r2] [r23, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := 
  branch case1112111020 case1112111021 case1112111022

theorem case11121110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := 
  branch case111211100 case111211101 case111211102

theorem case1112111122 :
    visit data seed go4 [r31] [r19, r17, r13, r11, r5, r3, r2] [r29, r23, r7] startSet = true := 
  branch case11121111220 case11121111221 case11121111222

theorem case111211112 :
    visit data seed go4 [r29, r31] [r19, r17, r13, r11, r5, r3, r2] [r23, r7] startSet = true := 
  branch case1112111120 case1112111121 case1112111122

theorem case11121111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r11, r5, r3, r2] [r7] startSet = true := 
  branch case111211110 case111211111 case111211112

theorem case1112111222 :
    visit data seed go4 [r31] [r17, r13, r11, r5, r3, r2] [r29, r23, r19, r7] startSet = true := 
  branch case11121112220 case11121112221 case11121112222

theorem case111211122 :
    visit data seed go4 [r29, r31] [r17, r13, r11, r5, r3, r2] [r23, r19, r7] startSet = true := 
  branch case1112111220 case1112111221 case1112111222

theorem case11121112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r5, r3, r2] [r19, r7] startSet = true := 
  branch case111211120 case111211121 case111211122

theorem case1112111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r5, r3, r2] [r7] startSet = true := 
  branch case11121110 case11121111 case11121112

theorem case1112112102 :
    visit data seed go4 [r31] [r19, r13, r11, r5, r3, r2] [r29, r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := 
  branch case11121121020 case11121121021 case11121121022

theorem case111211210 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r5, r3, r2] [r17, r7] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := 
  branch case1112112100 case1112112101 case1112112102

theorem case1112112122 :
    visit data seed go4 [r31] [r19, r13, r11, r5, r3, r2] [r29, r23, r17, r7] startSet = true := 
  branch case11121121220 case11121121221 case11121121222

theorem case111211212 :
    visit data seed go4 [r29, r31] [r19, r13, r11, r5, r3, r2] [r23, r17, r7] startSet = true := 
  branch case1112112120 case1112112121 case1112112122

theorem case11121121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r5, r3, r2] [r17, r7] startSet = true := 
  branch case111211210 case111211211 case111211212

theorem case1112112210 :
    visit data seed go4 [r31] [r23, r13, r11, r5, r3, r2] [r19, r17, r7] (Nat.land startSet (Nat.xor seed.all r29.col)) = true := 
  branch case11121122100 case11121122101 case11121122102

theorem case111211221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true := 
  branch case1112112210 case1112112211 case1112112212

theorem case1112112222 :
    visit data seed go4 [r31] [r13, r11, r5, r3, r2] [r29, r23, r19, r17, r7] startSet = true := 
  branch case11121122220 case11121122221 case11121122222

theorem case111211222 :
    visit data seed go4 [r29, r31] [r13, r11, r5, r3, r2] [r23, r19, r17, r7] startSet = true := 
  branch case1112112220 case1112112221 case1112112222

theorem case11121122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r5, r3, r2] [r19, r17, r7] startSet = true := 
  branch case111211220 case111211221 case111211222

theorem case1112112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r17, r7] startSet = true := 
  branch case11121120 case11121121 case11121122

theorem case111211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r3, r2] [r7] startSet = true := 
  branch case1112110 case1112111 case1112112

theorem case1112121122 :
    visit data seed go4 [r31] [r19, r17, r11, r5, r3, r2] [r29, r23, r13, r7] startSet = true := 
  branch case11121211220 case11121211221 case11121211222

theorem case111212112 :
    visit data seed go4 [r29, r31] [r19, r17, r11, r5, r3, r2] [r23, r13, r7] startSet = true := 
  branch case1112121120 case1112121121 case1112121122

theorem case11121211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r5, r3, r2] [r13, r7] startSet = true := 
  branch case111212110 case111212111 case111212112

theorem case1112121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r3, r2] [r13, r7] startSet = true := 
  branch case11121210 case11121211 case11121212

theorem case1112122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r3, r2] [r17, r13, r7] startSet = true := 
  branch case11121220 case11121221 case11121222

theorem case111212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r13, r7] startSet = true := 
  branch case1112120 case1112121 case1112122

theorem case11121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r3, r2] [r7] startSet = true := 
  branch case111210 case111211 case111212

theorem case1112201 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case11122010 case11122011 case11122012

theorem case111220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1112200 case1112201 case1112202

theorem case1112210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case11122100 case11122101 case11122102

theorem case11122111 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r13, r5, r3, r2] [r11, r7] startSet = true := 
  branch case111221110 case111221111 case111221112

theorem case1112211222 :
    visit data seed go4 [r31] [r17, r13, r5, r3, r2] [r29, r23, r19, r11, r7] startSet = true := 
  branch case11122112220 case11122112221 case11122112222

theorem case111221122 :
    visit data seed go4 [r29, r31] [r17, r13, r5, r3, r2] [r23, r19, r11, r7] startSet = true := 
  branch case1112211220 case1112211221 case1112211222

theorem case11122112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r5, r3, r2] [r19, r11, r7] startSet = true := 
  branch case111221120 case111221121 case111221122

theorem case1112211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r3, r2] [r11, r7] startSet = true := 
  branch case11122110 case11122111 case11122112

theorem case1112212122 :
    visit data seed go4 [r31] [r19, r13, r5, r3, r2] [r29, r23, r17, r11, r7] startSet = true := 
  branch case11122121220 case11122121221 case11122121222

theorem case111221212 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r3, r2] [r23, r17, r11, r7] startSet = true := 
  branch case1112212120 case1112212121 case1112212122

theorem case11122121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r3, r2] [r17, r11, r7] startSet = true := 
  branch case111221210 case111221211 case111221212

theorem case1112212222 :
    visit data seed go4 [r31] [r13, r5, r3, r2] [r29, r23, r19, r17, r11, r7] startSet = true := 
  branch case11122122220 case11122122221 case11122122222

theorem case111221222 :
    visit data seed go4 [r29, r31] [r13, r5, r3, r2] [r23, r19, r17, r11, r7] startSet = true := 
  branch case1112212220 case1112212221 case1112212222

theorem case11122122 :
    visit data seed go4 [r23, r29, r31] [r13, r5, r3, r2] [r19, r17, r11, r7] startSet = true := 
  branch case111221220 case111221221 case111221222

theorem case1112212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r3, r2] [r17, r11, r7] startSet = true := 
  branch case11122120 case11122121 case11122122

theorem case111221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r3, r2] [r11, r7] startSet = true := 
  branch case1112210 case1112211 case1112212

theorem case11122212 :
    visit data seed go4 [r23, r29, r31] [r17, r5, r3, r2] [r19, r13, r11, r7] startSet = true := 
  branch case111222120 case111222121 case111222122

theorem case1112221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r3, r2] [r13, r11, r7] startSet = true := 
  branch case11122210 case11122211 case11122212

theorem case111222211 :
    visit data seed go4 [r29, r31] [r23, r19, r5, r3, r2] [r17, r13, r11, r7] startSet = true := 
  branch case1112222110 case1112222111 case1112222112

theorem case11122221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r3, r2] [r17, r13, r11, r7] startSet = true := 
  branch case111222210 case111222211 case111222212

theorem case1112222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r3, r2] [r17, r13, r11, r7] startSet = true := 
  branch case11122220 case11122221 case11122222

theorem case111222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r3, r2] [r13, r11, r7] startSet = true := 
  branch case1112220 case1112221 case1112222

theorem case11122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r11, r7] startSet = true := 
  branch case111220 case111221 case111222

theorem case1112 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [r7] startSet = true := 
  branch case11120 case11121 case11122

theorem case111 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r3, r2] [] startSet = true := 
  branch case1110 case1111 case1112

theorem case112012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1120120 case1120121 case1120122

theorem case11201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case112010 case112011 case112012

theorem case11202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case112020 case112021 case112022

theorem case1120 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case11200 case11201 case11202

theorem case1121012 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r17, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case11210120 case11210121 case11210122

theorem case112101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1121010 case1121011 case1121012

theorem case112102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1121020 case1121021 case1121022

theorem case11210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case112100 case112101 case112102

theorem case112110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1121100 case1121101 case1121102

theorem case1121112212 :
    visit data seed go4 [r31] [r23, r13, r11, r7, r3, r2] [r29, r19, r17, r5] startSet = true := 
  branch case11211122120 case11211122121 case11211122122

theorem case112111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true := 
  branch case1121112210 case1121112211 case1121112212

theorem case11211122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r3, r2] [r19, r17, r5] startSet = true := 
  branch case112111220 case112111221 case112111222

theorem case1121112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r17, r5] startSet = true := 
  branch case11211120 case11211121 case11211122

theorem case112111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r3, r2] [r5] startSet = true := 
  branch case1121110 case1121111 case1121112

theorem case11211211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r3, r2] [r13, r5] startSet = true := 
  branch case112112110 case112112111 case112112112

theorem case1121121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r3, r2] [r13, r5] startSet = true := 
  branch case11211210 case11211211 case11211212

theorem case1121122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r3, r2] [r17, r13, r5] startSet = true := 
  branch case11211220 case11211221 case11211222

theorem case112112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r13, r5] startSet = true := 
  branch case1121120 case1121121 case1121122

theorem case11211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r3, r2] [r5] startSet = true := 
  branch case112110 case112111 case112112

theorem case112120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1121200 case1121201 case1121202

theorem case1121212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r3, r2] [r17, r11, r5] startSet = true := 
  branch case11212120 case11212121 case11212122

theorem case112121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r3, r2] [r11, r5] startSet = true := 
  branch case1121210 case1121211 case1121212

theorem case1121222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r3, r2] [r17, r13, r11, r5] startSet = true := 
  branch case11212220 case11212221 case11212222

theorem case112122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r3, r2] [r13, r11, r5] startSet = true := 
  branch case1121220 case1121221 case1121222

theorem case11212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r11, r5] startSet = true := 
  branch case112120 case112121 case112122

theorem case1121 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r3, r2] [r5] startSet = true := 
  branch case11210 case11211 case11212

theorem case112201 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1122010 case1122011 case1122012

theorem case11220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case112200 case112201 case112202

theorem case112210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1122100 case1122101 case1122102

theorem case1122111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r3, r2] [r7, r5] startSet = true := 
  branch case11221110 case11221111 case11221112

theorem case11221122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r3, r2] [r19, r17, r7, r5] startSet = true := 
  branch case112211220 case112211221 case112211222

theorem case1122112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r3, r2] [r17, r7, r5] startSet = true := 
  branch case11221120 case11221121 case11221122

theorem case112211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r3, r2] [r7, r5] startSet = true := 
  branch case1122110 case1122111 case1122112

theorem case1122120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case11221200 case11221201 case11221202

theorem case11221211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r3, r2] [r13, r7, r5] startSet = true := 
  branch case112212110 case112212111 case112212112

theorem case1122121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r3, r2] [r13, r7, r5] startSet = true := 
  branch case11221210 case11221211 case11221212

theorem case1122122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r3, r2] [r17, r13, r7, r5] startSet = true := 
  branch case11221220 case11221221 case11221222

theorem case112212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r3, r2] [r13, r7, r5] startSet = true := 
  branch case1122120 case1122121 case1122122

theorem case11221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r3, r2] [r7, r5] startSet = true := 
  branch case112210 case112211 case112212

theorem case112220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1122200 case1122201 case1122202

theorem case1122211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r3, r2] [r11, r7, r5] startSet = true := 
  branch case11222110 case11222111 case11222112

theorem case1122212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r3, r2] [r17, r11, r7, r5] startSet = true := 
  branch case11222120 case11222121 case11222122

theorem case112221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r3, r2] [r11, r7, r5] startSet = true := 
  branch case1122210 case1122211 case1122212

theorem case1122222 :
    visit data seed go4 [r19, r23, r29, r31] [r3, r2] [r17, r13, r11, r7, r5] startSet = true := 
  branch case11222220 case11222221 case11222222

theorem case112222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r3, r2] [r13, r11, r7, r5] startSet = true := 
  branch case1122220 case1122221 case1122222

theorem case11222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r3, r2] [r11, r7, r5] startSet = true := 
  branch case112220 case112221 case112222

theorem case1122 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r7, r5] startSet = true := 
  branch case11220 case11221 case11222

theorem case112 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [r5] startSet = true := 
  branch case1120 case1121 case1122

theorem case11 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r3, r2] [] startSet = true := 
  branch case110 case111 case112

theorem case12001 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case120010 case120011 case120012

theorem case12002 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case120020 case120021 case120022

theorem case1200 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := 
  branch case12000 case12001 case12002

theorem case12010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case120100 case120101 case120102

theorem case1201121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12011210 case12011211 case12011212

theorem case1201122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12011220 case12011221 case12011222

theorem case120112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1201120 case1201121 case1201122

theorem case12011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120110 case120111 case120112

theorem case120121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1201210 case1201211 case1201212

theorem case1201221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12012210 case12012211 case12012212

theorem case120122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1201220 case1201221 case1201222

theorem case12012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120120 case120121 case120122

theorem case1201 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12010 case12011 case12012

theorem case120202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case1202020 case1202021 case1202022

theorem case12020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case120200 case120201 case120202

theorem case120211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202110 case1202111 case1202112

theorem case120212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202120 case1202121 case1202122

theorem case12021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120210 case120211 case120212

theorem case120220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r11, r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := 
  branch case1202200 case1202201 case1202202

theorem case120221212 :
    visit data seed go4 [r29, r31] [r19, r13, r2] [r23, r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202212120 case1202212121 case1202212122

theorem case12022121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120221210 case120221211 case120221212

theorem case1202212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12022120 case12022121 case12022122

theorem case120221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202210 case1202211 case1202212

theorem case1202221122 :
    visit data seed go4 [r31] [r19, r17, r2] [r29, r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12022211220 case12022211221 case12022211222

theorem case120222112 :
    visit data seed go4 [r29, r31] [r19, r17, r2] [r23, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202221120 case1202221121 case1202221122

theorem case12022211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120222110 case120222111 case120222112

theorem case1202221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12022210 case12022211 case12022212

theorem case1202222121 :
    visit data seed go4 [r31] [r29, r19, r2] [r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12022221210 case12022221211 case12022221212

theorem case120222212 :
    visit data seed go4 [r29, r31] [r19, r2] [r23, r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202222120 case1202222121 case1202222122

theorem case12022221 :
    visit data seed go4 [r23, r29, r31] [r19, r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120222210 case120222211 case120222212

theorem case1202222 :
    visit data seed go4 [r19, r23, r29, r31] [r2] [r17, r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12022220 case12022221 case12022222

theorem case120222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1202220 case1202221 case1202222

theorem case12022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case120220 case120221 case120222

theorem case1202 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12020 case12021 case12022

theorem case120 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1200 case1201 case1202

theorem case121002 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case1210020 case1210021 case1210022

theorem case12100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := 
  branch case121000 case121001 case121002

theorem case121010 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r13.col)) = true := 
  branch case1210100 case1210101 case1210102

theorem case12101201 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := 
  branch case121012010 case121012011 case121012012

theorem case1210120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r13, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r17.col)) = true := 
  branch case12101200 case12101201 case12101202

theorem case121012211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1210122110 case1210122111 case1210122112

theorem case12101221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case121012210 case121012211 case121012212

theorem case1210122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12101220 case12101221 case12101222

theorem case121012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1210120 case1210121 case1210122

theorem case12101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case121010 case121011 case121012

theorem case1210222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12102220 case12102221 case12102222

theorem case121022 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1210220 case1210221 case1210222

theorem case12102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case121020 case121021 case121022

theorem case1210 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12100 case12101 case12102

theorem case121102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r13, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1211020 case1211021 case1211022

theorem case12110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case121100 case121101 case121102

theorem case121111221 :
    visit data seed go4 [r29, r31] [r23, r13, r11, r7, r5, r2] [r19, r17, r3] startSet = true := 
  branch case1211112210 case1211112211 case1211112212

theorem case12111122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r7, r5, r2] [r19, r17, r3] startSet = true := 
  branch case121111220 case121111221 case121111222

theorem case1211112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r17, r3] startSet = true := 
  branch case12111120 case12111121 case12111122

theorem case121111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r5, r2] [r3] startSet = true := 
  branch case1211110 case1211111 case1211112

theorem case1211122121 :
    visit data seed go4 [r31] [r29, r19, r11, r7, r5, r2] [r23, r17, r13, r3] startSet = true := 
  branch case12111221210 case12111221211 case12111221212

theorem case121112212 :
    visit data seed go4 [r29, r31] [r19, r11, r7, r5, r2] [r23, r17, r13, r3] startSet = true := 
  branch case1211122120 case1211122121 case1211122122

theorem case12111221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r7, r5, r2] [r17, r13, r3] startSet = true := 
  branch case121112210 case121112211 case121112212

theorem case1211122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r5, r2] [r17, r13, r3] startSet = true := 
  branch case12111220 case12111221 case12111222

theorem case121112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r13, r3] startSet = true := 
  branch case1211120 case1211121 case1211122

theorem case12111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r5, r2] [r3] startSet = true := 
  branch case121110 case121111 case121112

theorem case121120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1211200 case1211201 case1211202

theorem case1211212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r7, r5, r2] [r17, r11, r3] startSet = true := 
  branch case12112120 case12112121 case12112122

theorem case121121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r5, r2] [r11, r3] startSet = true := 
  branch case1211210 case1211211 case1211212

theorem case12112212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r5, r2] [r19, r13, r11, r3] startSet = true := 
  branch case121122120 case121122121 case121122122

theorem case1211221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r5, r2] [r13, r11, r3] startSet = true := 
  branch case12112210 case12112211 case12112212

theorem case121122212 :
    visit data seed go4 [r29, r31] [r19, r7, r5, r2] [r23, r17, r13, r11, r3] startSet = true := 
  branch case1211222120 case1211222121 case1211222122

theorem case12112221 :
    visit data seed go4 [r23, r29, r31] [r19, r7, r5, r2] [r17, r13, r11, r3] startSet = true := 
  branch case121122210 case121122211 case121122212

theorem case1211222 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r5, r2] [r17, r13, r11, r3] startSet = true := 
  branch case12112220 case12112221 case12112222

theorem case121122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r5, r2] [r13, r11, r3] startSet = true := 
  branch case1211220 case1211221 case1211222

theorem case12112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r11, r3] startSet = true := 
  branch case121120 case121121 case121122

theorem case1211 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r5, r2] [r3] startSet = true := 
  branch case12110 case12111 case12112

theorem case121200 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r11.col)) (Nat.xor seed.all r13.col)) = true := 
  branch case1212000 case1212001 case1212002

theorem case12120221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case121202210 case121202211 case121202212

theorem case1212022 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case12120220 case12120221 case12120222

theorem case121202 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1212020 case1212021 case1212022

theorem case12120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case121200 case121201 case121202

theorem case1212100 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r13.col)) (Nat.xor seed.all r17.col)) = true := 
  branch case12121000 case12121001 case12121002

theorem case121210211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1212102110 case1212102111 case1212102112

theorem case12121021 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case121210210 case121210211 case121210212

theorem case1212102 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case12121020 case12121021 case12121022

theorem case121210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1212100 case1212101 case1212102

theorem case1212111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r5, r2] [r7, r3] startSet = true := 
  branch case12121110 case12121111 case12121112

theorem case1212112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r5, r2] [r17, r7, r3] startSet = true := 
  branch case12121120 case12121121 case12121122

theorem case121211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r5, r2] [r7, r3] startSet = true := 
  branch case1212110 case1212111 case1212112

theorem case121212011 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case1212120110 case1212120111 case1212120112

theorem case12121201 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case121212010 case121212011 case121212012

theorem case1212120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r13, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12121200 case12121201 case12121202

theorem case1212121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r5, r2] [r13, r7, r3] startSet = true := 
  branch case12121210 case12121211 case12121212

theorem case1212122111 :
    visit data seed go4 [r31] [r29, r23, r19, r11, r5, r2] [r17, r13, r7, r3] startSet = true := 
  branch case12121221110 case12121221111 case12121221112

theorem case121212211 :
    visit data seed go4 [r29, r31] [r23, r19, r11, r5, r2] [r17, r13, r7, r3] startSet = true := 
  branch case1212122110 case1212122111 case1212122112

theorem case1212122121 :
    visit data seed go4 [r31] [r29, r19, r11, r5, r2] [r23, r17, r13, r7, r3] startSet = true := 
  branch case12121221210 case12121221211 case12121221212

theorem case1212122122 :
    visit data seed go4 [r31] [r19, r11, r5, r2] [r29, r23, r17, r13, r7, r3] startSet = true := 
  branch case12121221220 case12121221221 case12121221222

theorem case121212212 :
    visit data seed go4 [r29, r31] [r19, r11, r5, r2] [r23, r17, r13, r7, r3] startSet = true := 
  branch case1212122120 case1212122121 case1212122122

theorem case12121221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r5, r2] [r17, r13, r7, r3] startSet = true := 
  branch case121212210 case121212211 case121212212

theorem case1212122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r5, r2] [r17, r13, r7, r3] startSet = true := 
  branch case12121220 case12121221 case12121222

theorem case121212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r5, r2] [r13, r7, r3] startSet = true := 
  branch case1212120 case1212121 case1212122

theorem case12121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r5, r2] [r7, r3] startSet = true := 
  branch case121210 case121211 case121212

theorem case12122021 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case121220210 case121220211 case121220212

theorem case1212202 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case12122020 case12122021 case12122022

theorem case121220 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1212200 case1212201 case1212202

theorem case1212210 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12122100 case12122101 case12122102

theorem case1212211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r5, r2] [r11, r7, r3] startSet = true := 
  branch case12122110 case12122111 case12122112

theorem case1212212122 :
    visit data seed go4 [r31] [r19, r13, r5, r2] [r29, r23, r17, r11, r7, r3] startSet = true := 
  branch case12122121220 case12122121221 case12122121222

theorem case121221212 :
    visit data seed go4 [r29, r31] [r19, r13, r5, r2] [r23, r17, r11, r7, r3] startSet = true := 
  branch case1212212120 case1212212121 case1212212122

theorem case12122121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r5, r2] [r17, r11, r7, r3] startSet = true := 
  branch case121221210 case121221211 case121221212

theorem case1212212 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r5, r2] [r17, r11, r7, r3] startSet = true := 
  branch case12122120 case12122121 case12122122

theorem case121221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r5, r2] [r11, r7, r3] startSet = true := 
  branch case1212210 case1212211 case1212212

theorem case12122201 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case121222010 case121222011 case121222012

theorem case1212220 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12122200 case12122201 case12122202

theorem case1212221122 :
    visit data seed go4 [r31] [r19, r17, r5, r2] [r29, r23, r13, r11, r7, r3] startSet = true := 
  branch case12122211220 case12122211221 case12122211222

theorem case121222112 :
    visit data seed go4 [r29, r31] [r19, r17, r5, r2] [r23, r13, r11, r7, r3] startSet = true := 
  branch case1212221120 case1212221121 case1212221122

theorem case12122211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r5, r2] [r13, r11, r7, r3] startSet = true := 
  branch case121222110 case121222111 case121222112

theorem case1212221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r5, r2] [r13, r11, r7, r3] startSet = true := 
  branch case12122210 case12122211 case12122212

theorem case121222211 :
    visit data seed go4 [r29, r31] [r23, r19, r5, r2] [r17, r13, r11, r7, r3] startSet = true := 
  branch case1212222110 case1212222111 case1212222112

theorem case1212222121 :
    visit data seed go4 [r31] [r29, r19, r5, r2] [r23, r17, r13, r11, r7, r3] startSet = true := 
  branch case12122221210 case12122221211 case12122221212

theorem case121222212 :
    visit data seed go4 [r29, r31] [r19, r5, r2] [r23, r17, r13, r11, r7, r3] startSet = true := 
  branch case1212222120 case1212222121 case1212222122

theorem case12122221 :
    visit data seed go4 [r23, r29, r31] [r19, r5, r2] [r17, r13, r11, r7, r3] startSet = true := 
  branch case121222210 case121222211 case121222212

theorem case1212222 :
    visit data seed go4 [r19, r23, r29, r31] [r5, r2] [r17, r13, r11, r7, r3] startSet = true := 
  branch case12122220 case12122221 case12122222

theorem case121222 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r5, r2] [r13, r11, r7, r3] startSet = true := 
  branch case1212220 case1212221 case1212222

theorem case12122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r5, r2] [r11, r7, r3] startSet = true := 
  branch case121220 case121221 case121222

theorem case1212 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r7, r3] startSet = true := 
  branch case12120 case12121 case12122

theorem case121 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r5, r2] [r3] startSet = true := 
  branch case1210 case1211 case1212

theorem case122011 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1220110 case1220111 case1220112

theorem case1220122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12201220 case12201221 case12201222

theorem case122012 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case1220120 case1220121 case1220122

theorem case12201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case122010 case122011 case122012

theorem case12202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case122020 case122021 case122022

theorem case1220 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12200 case12201 case12202

theorem case122101 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1221010 case1221011 case1221012

theorem case1221021 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case12210210 case12210211 case12210212

theorem case122102 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case1221020 case1221021 case1221022

theorem case12210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case122100 case122101 case122102

theorem case1221101 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case12211010 case12211011 case12211012

theorem case122110 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1221100 case1221101 case1221102

theorem case12211110 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := 
  branch case122111100 case122111101 case122111102

theorem case12211112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r11, r7, r2] [r19, r5, r3] startSet = true := 
  branch case122111120 case122111121 case122111122

theorem case1221111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r7, r2] [r5, r3] startSet = true := 
  branch case12211110 case12211111 case12211112

theorem case12211121 :
    visit data seed go4 [r23, r29, r31] [r19, r13, r11, r7, r2] [r17, r5, r3] startSet = true := 
  branch case122111210 case122111211 case122111212

theorem case1221112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r7, r2] [r17, r5, r3] startSet = true := 
  branch case12211120 case12211121 case12211122

theorem case122111 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r7, r2] [r5, r3] startSet = true := 
  branch case1221110 case1221111 case1221112

theorem case1221120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r13, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12211200 case12211201 case12211202

theorem case1221121112 :
    visit data seed go4 [r31] [r23, r19, r17, r11, r7, r2] [r29, r13, r5, r3] startSet = true := 
  branch case12211211120 case12211211121 case12211211122

theorem case122112111 :
    visit data seed go4 [r29, r31] [r23, r19, r17, r11, r7, r2] [r13, r5, r3] startSet = true := 
  branch case1221121110 case1221121111 case1221121112

theorem case12211211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r11, r7, r2] [r13, r5, r3] startSet = true := 
  branch case122112110 case122112111 case122112112

theorem case1221121212 :
    visit data seed go4 [r31] [r23, r17, r11, r7, r2] [r29, r19, r13, r5, r3] startSet = true := 
  branch case12211212120 case12211212121 case12211212122

theorem case122112121 :
    visit data seed go4 [r29, r31] [r23, r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true := 
  branch case1221121210 case1221121211 case1221121212

theorem case12211212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r7, r2] [r19, r13, r5, r3] startSet = true := 
  branch case122112120 case122112121 case122112122

theorem case1221121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r7, r2] [r13, r5, r3] startSet = true := 
  branch case12211210 case12211211 case12211212

theorem case1221122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r7, r2] [r17, r13, r5, r3] startSet = true := 
  branch case12211220 case12211221 case12211222

theorem case122112 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r7, r2] [r13, r5, r3] startSet = true := 
  branch case1221120 case1221121 case1221122

theorem case12211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r7, r2] [r5, r3] startSet = true := 
  branch case122110 case122111 case122112

theorem case122120 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1221200 case1221201 case1221202

theorem case12212112 :
    visit data seed go4 [r23, r29, r31] [r17, r13, r7, r2] [r19, r11, r5, r3] startSet = true := 
  branch case122121120 case122121121 case122121122

theorem case1221211 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r7, r2] [r11, r5, r3] startSet = true := 
  branch case12212110 case12212111 case12212112

theorem case122121 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r7, r2] [r11, r5, r3] startSet = true := 
  branch case1221210 case1221211 case1221212

theorem case1221220 :
    visit data seed go4 [r19, r23, r29, r31] [r7, r2] [r13, r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12212200 case12212201 case12212202

theorem case12212211 :
    visit data seed go4 [r23, r29, r31] [r19, r17, r7, r2] [r13, r11, r5, r3] startSet = true := 
  branch case122122110 case122122111 case122122112

theorem case122122122 :
    visit data seed go4 [r29, r31] [r17, r7, r2] [r23, r19, r13, r11, r5, r3] startSet = true := 
  branch case1221221220 case1221221221 case1221221222

theorem case12212212 :
    visit data seed go4 [r23, r29, r31] [r17, r7, r2] [r19, r13, r11, r5, r3] startSet = true := 
  branch case122122120 case122122121 case122122122

theorem case1221221 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r7, r2] [r13, r11, r5, r3] startSet = true := 
  branch case12212210 case12212211 case12212212

theorem case122122 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r7, r2] [r13, r11, r5, r3] startSet = true := 
  branch case1221220 case1221221 case1221222

theorem case12212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r7, r2] [r11, r5, r3] startSet = true := 
  branch case122120 case122121 case122122

theorem case1221 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r7, r2] [r5, r3] startSet = true := 
  branch case12210 case12211 case12212

theorem case12220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := 
  branch case122200 case122201 case122202

theorem case122210 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := 
  branch case1222100 case1222101 case1222102

theorem case1222111 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r13, r11, r2] [r7, r5, r3] startSet = true := 
  branch case12221110 case12221111 case12221112

theorem case122211222 :
    visit data seed go4 [r29, r31] [r13, r11, r2] [r23, r19, r17, r7, r5, r3] startSet = true := 
  branch case1222112220 case1222112221 case1222112222

theorem case12221122 :
    visit data seed go4 [r23, r29, r31] [r13, r11, r2] [r19, r17, r7, r5, r3] startSet = true := 
  branch case122211220 case122211221 case122211222

theorem case1222112 :
    visit data seed go4 [r19, r23, r29, r31] [r13, r11, r2] [r17, r7, r5, r3] startSet = true := 
  branch case12221120 case12221121 case12221122

theorem case122211 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r11, r2] [r7, r5, r3] startSet = true := 
  branch case1222110 case1222111 case1222112

theorem case1222120 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r13, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := 
  branch case12221200 case12221201 case12221202

theorem case12221212 :
    visit data seed go4 [r23, r29, r31] [r17, r11, r2] [r19, r13, r7, r5, r3] startSet = true := 
  branch case122212120 case122212121 case122212122

theorem case1222121 :
    visit data seed go4 [r19, r23, r29, r31] [r17, r11, r2] [r13, r7, r5, r3] startSet = true := 
  branch case12221210 case12221211 case12221212

theorem case122212212 :
    visit data seed go4 [r29, r31] [r19, r11, r2] [r23, r17, r13, r7, r5, r3] startSet = true := 
  branch case1222122120 case1222122121 case1222122122

theorem case12221221 :
    visit data seed go4 [r23, r29, r31] [r19, r11, r2] [r17, r13, r7, r5, r3] startSet = true := 
  branch case122212210 case122212211 case122212212

theorem case1222122 :
    visit data seed go4 [r19, r23, r29, r31] [r11, r2] [r17, r13, r7, r5, r3] startSet = true := 
  branch case12221220 case12221221 case12221222

theorem case122212 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r11, r2] [r13, r7, r5, r3] startSet = true := 
  branch case1222120 case1222121 case1222122

theorem case12221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r11, r2] [r7, r5, r3] startSet = true := 
  branch case122210 case122211 case122212

theorem case122221 :
    visit data seed go4 [r17, r19, r23, r29, r31] [r13, r2] [r11, r7, r5, r3] startSet = true := 
  branch case1222210 case1222211 case1222212

theorem case12222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31] [r2] [r11, r7, r5, r3] startSet = true := 
  branch case122220 case122221 case122222

theorem case1222 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31] [r2] [r7, r5, r3] startSet = true := 
  branch case12220 case12221 case12222

theorem case122 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r5, r3] startSet = true := 
  branch case1220 case1221 case1222

theorem case12 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [r3] startSet = true := 
  branch case120 case121 case122

theorem case1 :
    visit data seed go4 [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31] [r2] [] startSet = true := 
  branch case10 case11 case12

end ElevenNeg

namespace ElevenNeg
open LiftGrid11m

theorem excluded {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 32)
    (hy : y ∈ Nat.smoothNumbers 32) (ht : 2 ∣ x) :
    ¬ x ≡ y + data.gap [MOD data.base] := by
  apply universal (s := seed) (go := go4) (rs := odds)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime_list prepared verified case1 hx hy ht

end ElevenNeg

theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  refine ⟨ElevenNeg.data.base,by decide +kernel,by decide +kernel,?_⟩
  intro x hx y hy _ _ ht h
  exact ElevenNeg.excluded hy hx ht (LiftGrid11m.reverse_gap (D := 51292187) (by decide +kernel) h)
