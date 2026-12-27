import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H4 := ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧     ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,     x ≤ 37^(m-1) → y ≤ 37^(m-1) → 2 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the Lean statement
-- Credit: @evelyn-pearce3 for the computational solution and reduction
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in case 7
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean
-- Source: my earlier proof of the 29-smooth case, https://lefttosolve.com/r/147824
-- Source: my reduction of these cases, https://lefttosolve.com/r/147831

/-!
# The obstruction for 37-smooth numbers with the second operand even

We exhibit a modulus ruling out the difference 186323681 even without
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

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

variable {d : Data} {us vs : List Nat}
  {m k a b x y : Nat} {f g : Nat → Nat}

theorem Based.next (ha : Based d us a) : Based d us (nextVal a k m us f) :=
  fun p hp => ⟨(ha p hp).1,dvd_mul_of_dvd_left (ha p hp).2 _⟩

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace LiftGrid12m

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

end LiftGrid12m

namespace TwelveNeg
open LiftGrid12m

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37], 37015717931572634155657345461869145520424307262006184456070386749277400503532318242936031096738409340513122649161931359,
  37015717931572634155657345461869145520424307262006184456070386749277400503532318242936031096738409340513122649348255040⟩

def r2 : Row := ⟨2, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  ⟨2, 2, 0x0, 0x2, 0x0⟩, false, false⟩

def r3 : Row := ⟨3, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  ⟨3, 3, 0x20820824, 0x2, 0x4⟩, false, true⟩

def r5 : Row := ⟨5, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  ⟨5, 5, 0x200082208c, 0x12, 0xc⟩, false, false⟩

def r7 : Row := ⟨7, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  ⟨7, 7, 0x800a2028, 0x16, 0x68⟩, false, true⟩

def r11 : Row := ⟨11, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  ⟨11, 11, 0x200a2084, 0x23a, 0x5c4⟩, true, false⟩

def r13 : Row := ⟨13, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  ⟨13, 13, 0x20800808a4, 0x161a, 0x9e4⟩, true, true⟩

def r17 : Row := ⟨17, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  ⟨17, 17, 0x20a08008a8, 0x1a316, 0x5ce8⟩, false, false⟩

def r19 : Row := ⟨19, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  ⟨19, 19, 0x20a000200c, 0x30af2, 0x4f50c⟩, false, true⟩

def r23 : Row := ⟨23, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  ⟨23, 23, 0x20000a08a0, 0x5335e, 0x7acca0⟩, false, true⟩

def r29 : Row := ⟨29, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨29, 29, 0x20800a080c, 0x13d122f2, 0xc2edd0c⟩, true, true⟩

def r31 : Row := ⟨31, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨31, 31, 0x2020822808, 0x121d47b6, 0x6de2b848⟩, true, false⟩

def r37 : Row := ⟨37, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨37, 37, 0xa08a2024, 0x165e211e9a, 0x9a1dee164⟩, true, true⟩

def odds : List Row := [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31, r37]

def seed : Seed :=
  ⟨⟨r2, ⟨8, 2, 0x80880888, 0x22, 0x88⟩, ⟨8, 2, 0x2020082828, 0x82, 0x28⟩⟩,
   r3, r5, ⟨293, 293, 0x208828ac, 0x1298f1b857e491ff37511e6cf2a50416835373b2b05a082953cd9e22bb3fe249fa8763c652, 0xd670e47a81b6e00c8aee1930d5afbe97cac8c4d4fa5f7d6ac3261dd44c01db605789c39ac⟩,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩

theorem prime_list : primes (seed.oct.two::odds) = data.ps := by rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem prepared : Prepared data seed odds := by
  unfold Prepared Seed.Good
  decide +kernel

theorem evenData : EvenData data := by unfold EvenData; decide +kernel

theorem roots16 : ∀ p ∈ data.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16] := by
  decide +kernel

def t4_5 : Rule := ⟨5, 1, 0, 4, 0x200082208c, 0x0, 5, 0x0, 0x820512840214800410ac0030⟩
def t4_13 : Rule := ⟨13, 3, 0, 12, 0x20800808a4, 0x0, 9, 0x0, 0x20080d07500000000000000000010040e0ba000000000d0070b0e0000000000e00b070d0c00300000⟩
def t4_17 : Rule := ⟨17, 4, 0, 16, 0x20a08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t4_29 : Rule := ⟨29, 7, 0, 28, 0x20800a080c, 0x0, 10, 0x0, 0xff0000ff00fb0000efa00000000000000000000000000000000000000000f70000df50ff0000ff00030000c00⟩
def t4_37 : Rule := ⟨37, 9, 0, 36, 0xa08a2024, 0x0, 8, 0x0, 0xff0f00f5ff0f00fa00000000ff0f00f00000000000000000ff0f00f0c3000000⟩
def t4_293 : Rule := ⟨293, 73, 0, 292, 0x208828ac, 0x0, 8, 0x0, 0x900600000960000006900000600900000000f⟩
def t4_635917 : Rule := ⟨635917, 158979, 0, 635916, 0x2000000824, 0x0, 0, 0x0, 0x0⟩
def t4_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0x7ffda0ffff00ffff00bffe50c0030⟩

def stage4 : List Rule := [t4_5, t4_13, t4_17, t4_29, t4_37, t4_293, t4_635917, t4_41]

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
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_37.mark) (rightSide 2 us vs t4_37.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_37.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 9) 37) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 9) 37) 8)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_293.mark) (rightSide 2 us vs t4_293.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_293.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 293) 73) 293) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 293) 73) 293) 8)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_635917.mark) (rightSide 2 us vs t4_635917.mark)) (Nat.mul n (shortCode t4_635917 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_41.mark) (rightSide 2 us vs t4_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric4 : Keeps data 2 2 gate4 := by
  have e : gate4 = fun us vs a b => sweep 2 us vs a b (screen16 data us vs a b) stage4 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact four_gate evenData roots16 pass4 he hu hv hx hy hc

def t6_7 : Rule := ⟨7, 1, 0, 4, 0x2000880024, 0x80020808, 7, 0x0, 0x20802040850050001040810054014000104008800048092082008802840840002080810004801240208081000480927000e001c0000000⟩
def t6_9 : Rule := ⟨9, 1, 3, 4, 0x20000884, 0x80802020, 9, 0x0, 0x850000054000014200000009a000012c000024f0400003c000000f0000000a10000214000015000000024c00004b0000092e40000039000008e0000000a8000028400008500000009300001250000249c00000070000001c0000⟩
def t6_635917 : Rule := ⟨635917, 105986, 0, 375995, 0x20, 0x2080020000, 0, 0x0, 0x0⟩
def t6_13 : Rule := ⟨13, 2, 0, 3, 0x202080080c, 0xa0080, 13, 0x0, 0xa00207020000000005007000e1240000000000000000000000000000008400446200000000042046008c24a42003206800000000218d00020c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140040a84000000000a00a801504925001123400000000028e800106000000000000000000000000000000012800890a400000000145480011401c0000e00000000000007000000000⟩
def t6_19 : Rule := ⟨19, 3, 0, 7, 0x2002c, 0x20802000, 13, 0x0, 0x1a2a500000b42a8022c00000015200388780000273c001890000001839200000000000000000000000000000000000000000000000000000000000d1d0800005a87001160000000e800550d400004aea001520000001462480000000000000000000000000000298d40000252a300194000000468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002382b0000247580039000000031524070000001c0000007000000000000⟩
def t6_31 : Rule := ⟨31, 5, 0, 25, 0x20000a0088, 0x2820, 9, 0x0, 0x16beb5777400768016f248f2f5e9570068c01ea0037bcaf3be003360097925567ead63c00d5007c40000000000000000000000daf2f5cf9005d8005f49000000000000000000000eb3bd4b9c014e007700000038038000000007000⟩
def t6_37 : Rule := ⟨37, 6, 0, 26, 0x20004, 0x820a8, 14, 0x0, 0x8d5f5a96f0028c0000000000000f6a4baeef5ff7401fa00000000000002f6003a3ef42df004380000000000000edc939f773ffb801f9000000000000037a000000000000000000000000000000000153bea56dc005500000000000003ec49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3e7e7ff3007f000000000000007f0007000e00000007000000000000000000⟩
def t6_43 : Rule := ⟨43, 7, 0, 36, 0x2080880028, 0x20022080, 8, 0x0, 0xf6eaefb5e005bdea00bbfebddd7006f57e49fb3d77dab006debc0077ff3bbe7005ee7e92000000000000000000edd79f6f50037f5600cffe7e7cf003f8ff241c0000e00007000000⟩
def t6_73 : Rule := ⟨73, 12, 0, 64, 0xa0082004, 0x2000800820, 10, 0x0, 0xdddfc00007bff401def7a4bbfef00003f77f003fffa000000000000000000000000000000000000000000000007eefc0000afff801ebfb927efdf00003fcff006fff60000000000000000000000002fcff000035ffb007d7bf24f7fdc0000feefc017fff0007000000000e00007000000⟩
def t6_61 : Rule := ⟨61, 10, 0, 47, 0x20a4, 0xa00a0000, 9, 0x0, 0xe5ae7fe57ffffa480000ab6abfeb5ffffc9200007ffffffffffffe000000316f1ff97bffff9200001fffffffffffff8000000fffffffffffffc0000000e00e00e00000000⟩
def t6_109 : Rule := ⟨109, 18, 0, 63, 0x200020a8, 0x2080000800, 10, 0x0, 0x1ff007ffdfffbf803fa920000000000000000000000001ff007ffefffdf803fc49007bc01fdff5ffee00df80001ff007ffbfff7f803f7240077c01fbfebffde00bf8000000000000000000000000007dc01fefdeffbe007f80000380001c01c0000000000⟩
def t6_67 : Rule := ⟨67, 11, 0, 37, 0x20008a2004, 0xa0000880, 16, 0x0, 0x7ff7e00000000000007fffc00007ffee00007fffe00000000000007fffe00007ffff24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdfe00000000000007fff600007ffbe00007fffe00000000000007fffe00007fffe49000000000000000000000000000000000000000000000000000000000000000000000000007fefe00000000000007fffa00007ffde00007fffe00000000000007fffe00007fffe920001c0000000000000007000000000e00000⟩
def t6_79 : Rule := ⟨79, 13, 0, 23, 0x200000200c, 0xa08808a0, 10, 0x0, 0x1ff007fefffffe803de000000000000000000000000001ff007ff7fffff003ee00007fc01ffffffffe00ffc9001ff007fdfffffd803be00007fc01ffffffffe00ff9240000000000000000000000007fc01ffffffffe00ffa4800380001c01c0000000000⟩
def t6_97 : Rule := ⟨97, 16, 0, 35, 0x20a00020ac, 0x820800, 11, 0x0, 0x1fedfffc0000fbffffe4900003f6ffff80001dfffffe4800007ffffff00003ffffff800000000000000000000000000000000000000000000000000000003fb7fff80001efffffd2400007ffffff00003ffffff8000000ffffffe00007ffffff000000007e000000001c0000000⟩
def t6_139 : Rule := ⟨139, 23, 0, 96, 0x20082804, 0x20800200a8, 10, 0x0, 0x1fffff7c0000fffedfe00007fffff700003fffedf80001ffffffc0000ffffffe92000000000000000000000000000000000000000000000007ffffef00003fffdbf80001ffffffc0000ffffffe49007ffffff00003ffffffc9001c00380000001c0000000⟩
def t6_157 : Rule := ⟨157, 26, 0, 12, 0xa0828, 0x2080002000, 10, 0x0, 0x3ffbffffdfffff2400000017ff7ffffbffffa480000007ffffffffffffe000000001bffbffffdffff9240000007ffffffffffffe000000001fffffffffffff8000000007007000038000000⟩
def t6_223 : Rule := ⟨223, 37, 0, 183, 0x80880008, 0x2020000820, 15, 0x0, 0x1ff007fff6000000001ffef801fe00000000000000000000000000000000000000007fc01fffe8000000007ffde00bf8000000ff803ffff000000000ffffc01ff2480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff007fffc000000001fffb8037e0000003fe00ffffc000000003ffff007fd2400000000000000000000000000000000000000ff803ffff000000000ffffc01ff9200001c0000e00000000000007000000000⟩
def t6_277 : Rule := ⟨277, 46, 0, 160, 0xa0000008, 0x8208a0, 14, 0x0, 0x7fc0000fffffffff00003fe000000000000000000000000000000000000000000000000000000000000000000000001ff00003ffffffffc0000ff8000000007fc0000ffffbffbf00003ee490000001ff00003ffffffffc0000ff8000000007fc0000fffeffeff00003bf240000000000000000000000000000000000000000000000000000000000000000000001ff00003fffdffdfc0000f7a4800000000000000001c01c0000007000⟩

def stage6 : List Rule := [t6_7, t6_9, t6_635917, t6_13, t6_19, t6_31, t6_37, t6_43, t6_73, t6_61, t6_109, t6_67, t6_79, t6_97, t6_139, t6_157, t6_223, t6_277]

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
  let z := Nat.land z (board 3 us vs a b t6_635917)
  let z := Nat.land z (board 3 us vs a b t6_13)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_19)
  let z := Nat.land z (board 3 us vs a b t6_31)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_37)
  let z := Nat.land z (board 3 us vs a b t6_43)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_73)
  let z := Nat.land z (board 3 us vs a b t6_61)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_109)
  let z := Nat.land z (board 3 us vs a b t6_67)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_79)
  let z := Nat.land z (board 3 us vs a b t6_97)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_139)
  let z := Nat.land z (board 3 us vs a b t6_157)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (board 3 us vs a b t6_223)
  let z := Nat.land z (board 3 us vs a b t6_277)
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric6 : Keeps data 2 3 gate6 := by
  have e : gate6 = fun us vs a b => sweep 3 us vs a b (full (width 3 us vs)) stage6 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inr rfl) pass6 he hu hv hx hy hc

def t12_16 : Rule := ⟨16, 1, 2, 9, 0x2020082828, 0x0, 16, 0x0, 0x505050705050505100000c0400000300100000002000000001000c0004000300001000000020000000010c0000040300000010000000200000000d0000000700a0a0a0b0a0a0a0a400000c0100000300200000001000000004000c0001000300002000000010000000040c0000010300000020000000100000000c000000030⟩
def t12_5 : Rule := ⟨5, 1, 0, 4, 0x200082208c, 0x0, 5, 0x0, 0x820512840214800410ac0030⟩
def t12_13 : Rule := ⟨13, 1, 0, 12, 0x20800808a4, 0x0, 13, 0x0, 0x2010000004080000100004000a80001004000200800014000200008004100200000084001200000004800210000004008200100004000280001004000200800010000200008000510200000080400300000000c00⟩
def t12_293 : Rule := ⟨293, 73, 0, 292, 0x208828ac, 0x0, 8, 0x0, 0x900600000960000006900000600900000000f⟩
def t12_635917 : Rule := ⟨635917, 52993, 0, 635916, 0x2000000824, 0x0, 0, 0x0, 0x0⟩
def t12_37 : Rule := ⟨37, 3, 0, 36, 0xa08a2024, 0x0, 24, 0x0, 0x90000000060624000000189000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000090918000000246000000000000000000000000060000000090083040010c200200000000801010a41a0404040000000010a8401004012a000000000000000000000000000000000000438003c002c10000000000000400a41a0010a00000000000080058250020500000000000834003c001c2000000000000000000000000080000000020548020080215010000000040202058250808090000000060043080020c10000000000000000003c000000⟩
def t12_17 : Rule := ⟨17, 4, 0, 16, 0x20a08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t12_29 : Rule := ⟨29, 7, 0, 28, 0x20800a080c, 0x0, 10, 0x0, 0xff0000ff00fb0000efa00000000000000000000000000000000000000000f70000df50ff0000ff00030000c00⟩
def t12_61 : Rule := ⟨61, 5, 0, 60, 0x20a0820884, 0x0, 22, 0x0, 0x501a00a00a00a405a0000000000000000000000000000000000000000000000000a02500500500580a50000000000000000000000c00304048032008c02101000000000000000000000008002040660810042099010300c0106908c0032069040000000000000000000000000000a01109f00f60440a0300c020850f0000f05208000000000000000000000000000000000000000000000300c0104a0f0000f0a104000000502206f00f90880500000000000000000000000300c0209604c003109608040010809904200810660200000000000000000000000c00308084031004c012020300c000000000000000000⟩
def t12_73 : Rule := ⟨73, 6, 0, 72, 0xa00228a0, 0x0, 17, 0x0, 0x8085052020057d5a0063e0bc9000741d00851401452008aa2003e270d8bc00900600000000000000000003d1b0e47c006009004a28028a100455100093d07c6000b82e00404a0a10100abea5000000000000000000000000000000000003789062dc000eb00072c00038d00e69b00b1c00034e00d967003b46091ec000d7000c000000030000000⟩
def t12_97 : Rule := ⟨97, 8, 0, 96, 0x20208a20a0, 0x0, 33, 0x0, 0x73400900b000002800000e006001cd0005e6008003000003c00000c002009b500026600c00b000005500000e0030099800000000000000000000000000000000000000000000000000000000000000000000098a00700400000ff00000100d00a26000000000000000000000000000000000000000000000000000000000000000000000d5d00200000000d700000000800757a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045300f00b000008200000e00f00c510008a300f007000004100000d00f00ca2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eae00100000000eb00000000400bab50000000000000000000000000000000000000000000000000000000000000000000064500b00800000ff00000200e0051900000000000000000000000000000000000000000000000000000000000000000000019900c00700000aa00000d00300664000ad9004003000003c00000c0010067a000b38006007000001400000d009002ce00000000000c0000000000003000000000⟩
def t12_109 : Rule := ⟨109, 9, 0, 108, 0x20008a2804, 0x0, 24, 0x0, 0xcb00e3000b007d007d00e005480021500b00da00a700e00b140014e00000ea00ab000a00000000000000000000000000000000000000000000000007280028d00000d5005700050a840012a00700e5005b00d000c700d3000700be00be00d00000000000000000000000000000000000000000000000000bb0000ee00d006700d900700000000000000000000000000000000000000000000000000ed700d7b006009b00e600900d3300cc700e00bd007e00b00000000000000000000000000000000000000000000000000e3300ccb00d007e00bd00700deb00eb7009006700d900600000000000000000000000000000000000000000000000000770000dd00e009b00e600b0000300c00000000000000000⟩
def t12_157 : Rule := ⟨157, 13, 0, 156, 0x208000a4, 0x0, 20, 0x0, 0x9f0f70febf0df0f60000f00ab05be50ea00fa00000000000000000000000f30fd0bffe07f0cf0000eb0dd0e7db0770eb000000000000000000000000fc0b70b41e0de03f00007b0fe046910bf0ed0000b70fd0896207f0de0000fc07b0782d0ed03f000000000000000000000000d70ee0dbe70bb0d70000f30fe07ffd0bf0cf000000000000000000000000f00570a7da0d500f50006f0fb0fd7f0ef0f9000003000000000000c00⟩
def t12_181 : Rule := ⟨181, 15, 0, 180, 0x808a0084, 0x0, 32, 0x0, 0xbe00000eb0fd01000000407f0eb000007d00000d70fe0200000080bf0d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d00000dd0bf0e000000b0fe07700000be00000d40ef0e000000b0fb0170000000000000000000000000000000000000ff00000b70db0e000000b0e70de00000d700000ff0bb0d00000070ee0ff000000000000000000000000000000000000082000007707d02000000807d0dd500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000bb0be0100000040be0eea000000000000000000000000000000000000eb00000ff0770e000000b0dd0ff00000ff000007b0e70d00000070db0ed00000000000000000000000000000000000007d00000e80df0d00000070f702b00000be00000ee07f0d00000070fd0bb000000000000000000c00000030000000⟩
def t12_193 : Rule := ⟨193, 16, 0, 192, 0x20200a2820, 0x0, 29, 0x0, 0xecb70de3b0b000f00000000f000e0a7770ddda0a0005000000005000aad79e0b6d70f000f00000000f000f077e906bdd0f000d000000007000f000000000000000000000000000000bbd6097ee0f000e00000000b000f0eb6d079eb0f000f00000000f000f05bbb0eee505000a00000000a00055dc7b0ed3707000f00000000f000d000000000000000000000000000000dcff0ff370e000b00000000e000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3fb0efcf0d0006000000009000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3f70dfcf0e0009000000006000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecff0ff3b0d000700000000d000700c000003000000000000000000000⟩
def t12_229 : Rule := ⟨229, 19, 0, 228, 0xa0802084, 0x0, 16, 0x0, 0xbf0dff70fe0effb0fd0febf07f0dff700000000000000000df0dff70f702ff80f70fd7f0df0ebeb0fb0febf0ef0d7d70ef0effb0fb01ff400000000000000000fe0fd7f0bf0effb07f0effb0fd0dff7000000000000000007d027d807d0d7d75ff0fbef0ff0e41b0ff0f7df0ff0d8270be01be40be0ebeba00000000000c0030⟩
def t12_241 : Rule := ⟨241, 20, 0, 240, 0x20808a2880, 0x0, 26, 0x0, 0x7000d00d7d7007000d0f07d0fa000000000000000000000000000000000000000000000000000000000000000000000000000000b000700b7de00d000e0f0ff0f00000000000000000000000000000000000000000000000000000b000d00ffff007000e0e07d0b07000700febf00d000d0e0ff0b0b000b00fd7f00e000e0d0ff0707000e00ffff00b000d0d0be07000000000000000000000000000000000000000000000000000007000b007bed00e000d0f0ff0f0000000000000000000000000000000000000000000000000000000000000000000000000000000b000e00ebeb00b000e0f0be0f500000000000000000000000000f000f00eebb00f000f070d70d0000000000000000000000000007000f007ffd00f000d0b0eb0e0b000f00bffe00f000e070d70d000000000000000000000000000f000f00dd7700f000f0b0eb0e0c0000000000000000300000000⟩
def t12_277 : Rule := ⟨277, 23, 0, 276, 0x2080020824, 0x0, 37, 0x0, 0xff0d0000000070ff00b000ff00000ff000e00fb0f00000000f0ef00f000fd000007f000f000000000000000000000000000000000000000df0f00000000f0f700f000ef00000fb000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef0f00000000f0fb00f000df00000f7000f000000000000000000000000000000000000000f70f00000000f0df00f000fe00000bf000f00ff0e00000000b0ff007000ff00000ff000d0000000000000000000000000000000000000000000000000000000000000000000000000000bf0f00000000f0fe00d000ff00000ff000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0700000000d0ff00f0000700000d0000f50fd0f00000000f07f00f000ef00000fb000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0f00000000f0bf00f000df00000f7000f00ff0b00000000e0ff00f0000b00000e0000fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0f00000000f0fd00e000ff00000ff000b000000000000000000000000c0000000300000⟩
def t12_313 : Rule := ⟨313, 26, 0, 312, 0x20808200a0, 0x0, 30, 0x0, 0xe000ff0000ff000b0b00a5005a00e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000ff0000ff000707005a00a500da000000000000000000000000000000d000ff0000ff00070900ff00ff0060000000000000000000000000000000000000000000000000000000000000c000ff0000ff00030f006f00f900f03000ff0000ff000c0f00f700df00f00000000000000000000000000000000000000000000000000000000000003000ff0000ff000c0f00fb00ef00f0c000ff0000ff00030f009f00f600f0000000000000000000000000000000000000000000000000000000000000e000ff0000ff000b0600ff00ff0090300000000000000c00000000000000⟩
def t12_349 : Rule := ⟨349, 29, 0, 348, 0x2884, 0x0, 31, 0x0, 0xff0f00f00000000f00f0ff0f0f0f0f0fb0f00c00000000300f0ef0f0f0f0f00000000000000000000000000000000ff0b00f00000000f00e0ff0f0f0f0f000000000000000000000000000000000000000000000000000000000000000f50f00b00000000e00f05f0b0b0e0ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0f00700000000d00f0af07070d0d500000000000000000000000000000000000000000000000000000000000000ff0700f00000000f00d0ff0f0f0f0f00000000000000000000000000000000f70f00c00000000300f0df0f0f0f0f0ff0f00f00000000f00f0ff0f0f0f0f00000000000000000000000000000000ff0f00b00000000e00f0ff060f0f0900000000000000000000000000000000ff0f00b00000000e00f0ff0f0f0f0f00000000000000000000000000000000ff0f00700000000d00f0ff0f0f0f0f00000000000000000000000000000000ff0f00700000000d00f0ff090f0f060000000300000000c000000000000000⟩
def t12_409 : Rule := ⟨409, 34, 0, 408, 0x20a0082880, 0x0, 22, 0x0, 0xf00f000ffffb00effff00000000000000000000000000000000000000000000000f00f000ffff700dffff000000000000000000000000000000000000000000000000000000000000000000000f00f000ebfff00fffeb000f00f000dffff00ffff7000f00f000ff1bf00fe4ff500f00f000ffdfd007f7ff000d007000fffbf00fefff00000000000000000000000000000000000000000000000e00b000fff7f00fdfff000f00f000ffefe00bfbff000f00f000ff27f00fd8ffa00f00f000effff00ffffb000f00f000d7fff00fffd70000000000003000000c000⟩
def t12_337 : Rule := ⟨337, 28, 0, 336, 0xa08a0820, 0x0, 25, 0x0, 0xef0b00e0fb00b0fe000bf0e50fe0f00f0bf00f0ff000ff0f000000000000000000000000000df0f00f0f700f0ff000ff0f0000000000000000000000000000000000000000000000000000ef0f00f0fb00f0ff000ff0f000000000000000000000000000fd0f00f07f00f0ff000ff0f00df0700d0f70070fd0007f0da000000000000000000000000000000000000000000000000000df0f00f0f700e0ff000ff0b000000000000000000000000000ff0f00f0ff00f0ef000fb0f00ef0f00f0fb00f0ff000ff0f00000000000000000000000000000000000000000000000000000000000000000000000000000df0f00f0f700f0ff000ff0f00ff0f00f0ff00f0df000f70f000000000000000000000000000ef0f00f0fb00d0ff000ff0700300000000c00000000000000⟩
def t12_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0x7ffda0ffff00ffff00bffe50c0030⟩
def t12_373 : Rule := ⟨373, 31, 0, 372, 0x880824, 0x0, 41, 0x0, 0xbf0f0000000f0000ff0000f0000000f0fe00f0f00ff0f0000000f0000ff0000f0000000f0ff00f0f0000000000000000000000000000000000000000000ff0f000000070000ff0000d0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0e000000040000ff000010000000b0ff00e0ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000f0000be0000f0000000f0ff00f0f00ff0f0000000f00007d0000f0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0d000000080000ff00002000000070ff00d075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000b0000ff0000e0000000f0ff00f0f0000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff00f0f007f0f0000000f0000ff0000f0000000f0fd00f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f000000070000ff0000d0000000f0ff00f0f0000000000000000000000000000000000000000000ff0f0000000b0000ff0000e0000000f0ff00f0f000000000000030000000000c00000000000000000⟩
def t12_397 : Rule := ⟨397, 33, 0, 396, 0x220a4, 0x0, 27, 0x0, 0xf0f000f00f00ffffff00f00f000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00bf7dfe00f00f000f0f000f00f00fdbe7f00f00f000f0f000f00f00ebffeb00f00fa00f0f000f00f00d7ffd700f00f500f0f000f00f00fe7dbf00f00f000f0f000f00f007fbefd00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000003c000000000⟩
def t12_457 : Rule := ⟨457, 38, 0, 456, 0x2080802820, 0x0, 16, 0x0, 0xf0ff0f0febffebf50000000000000000f07d0f0ffffffff0f0be0f0ffffffff00000000000000000f0ff0f0fd7ffd7fa0000000000000000f0ff0f0effffffb0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0ffffffff0f0ff0f0ffffffff0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0dffffff7030000c0000000000⟩
def t12_433 : Rule := ⟨433, 36, 0, 432, 0xa08800a0, 0x0, 31, 0x0, 0xff000f0f000ff000ff000f0f000ff00ff000d0f000ff000ff000f07000ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb000f0d000ff000ff00070f000ef000000000000000000000000000000000ff000b07000ff000ff000d0e000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00070b000ff000ff000e0d000ff000000000000000000000000000000000f7000f0e000ff000ff000b0f000df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000e0f000ff000ff000f0b000ff50ff000f0f000ff000ff000f0f000ff000c0000000000000000000000000300⟩
def t12_421 : Rule := ⟨421, 35, 0, 420, 0x2020882004, 0x0, 18, 0x0, 0xf0ff00ff0f0ffffff0000000000000000000f0ff00ff0f0ffffff0f0fb00ef0f0dffff70000000000000000000000000000000000000f0f700df0f0effffb0f0ff00ff0f0ffffff0000000000000000000f0ff00ff0f0ffffff0000000000000000000f0fd007f0f0dffff75f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0fe00bf0f0effffba00000000000c000030⟩

def stage12 : List Rule := [t12_16, t12_5, t12_13, t12_293, t12_635917, t12_37, t12_17, t12_29, t12_61, t12_73, t12_97, t12_109, t12_157, t12_181, t12_193, t12_229, t12_241, t12_277, t12_313, t12_349, t12_409, t12_337, t12_41, t12_373, t12_397, t12_457, t12_433, t12_421]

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
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_293.mark) (rightSide 2 us vs t12_293.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_293.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 293) 73) 293) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 293) 73) 293) 8)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_635917.mark) (rightSide 2 us vs t12_635917.mark)) (Nat.mul n (shortCode t12_635917 a b)))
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

def t24_32 : Rule := ⟨32, 1, 2, 17, 0x2020082828, 0x0, 32, 0x0, 0x505050505050507050505050505050510000000000000c040000000000000300100000000000000020000000000000000100000000000c000400000000000300001000000000000000200000000000000001000000000c000004000000000300000010000000000000002000000000000000010000000c000000040000000300000000100000000000000020000000000000000100000c000000000400000300000000001000000000000000200000000000000001000c000000000004000300000000000010000000000000002000000000000000010c000000000000040300000000000000100000000000000020000000000000000d000000000000000700a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a40000000000000c010000000000000300200000000000000010000000000000000400000000000c000100000000000300002000000000000000100000000000000004000000000c000001000000000300000020000000000000001000000000000000040000000c000000010000000300000000200000000000000010000000000000000400000c000000000100000300000000002000000000000000100000000000000004000c000000000001000300000000000020000000000000001000000000000000040c000000000000010300000000000000200000000000000010000000000000000c00000000000000030⟩
def t24_73 : Rule := ⟨73, 3, 0, 72, 0xa00228a0, 0x0, 25, 0x18001700000016151413000000000000120000001110000f00000e00000d0000000000000000000000000c00000b00000a000908000000070000000000000605040300000002000100, 0x1400282010000408280014008000001c0003c0003400000204000081810200804242000010000992000100004000866000000090400284001280010600002012400084000012000184080188000010840012040000224025100080000820000200045800080210020500508004802000800814100020080004142002000204040c20000830101080000a00000100041000400000a0a050000020008200080000050500108080c100004302020400040042820001004000828100100040120010a00a040084010001a20004000041000010008a40244000020480021080000118010218000480000210002480400006080014800214002090000000661000200008000499000080000424201004081810000204000002c0003c0003800000100280014102000080414002800000000000003c000000000000⟩
def t24_97 : Rule := ⟨97, 4, 0, 96, 0x20208a20a0, 0x0, 25, 0x18000017001600001500000000000014000000000013001200000000000000001100100f0000000000000e0000000d00000c0000000b0000000000000a090008000000000000000007000600000000000500000000000004000003000200000100, 0x4003801002c3800402c001002000c01412800284140300080000084088091460220120000000010021302c380c4800400005a80010201000040804002a50802016940000000016940802001040960002288000960104001281420012000084008142840018500010a8002a040005240004001004c88002231004001004894004088000022010016210a01a0040000000000100a40a5502500800000000002005805a846800804400001102002912008002008c4400113200800200024a0002054001508000a1800214281002100004800428148002080690001144000690208004010296800000000296804010a5400201020000804080015a000020012301c340c84008000000004804406289011021000001000c0282140014828030004008003402001c3400801c00200000000000003c000000000000⟩
def t24_17 : Rule := ⟨17, 2, 0, 16, 0x20a08008a8, 0x0, 10, 0x0, 0x6902400180960180024000000000004101282840280403c010000850052a0004a00a15140803c020820214148000000c3000⟩
def t24_193 : Rule := ⟨193, 8, 0, 192, 0x20200a2820, 0x0, 25, 0x18000000000017001600001500000014000000000000000000000000000000000000000000000000000013000000000012000000000011000000000000001000000000000000000000000000000000000f00000e0d000000000000000000000000000000000000000000000c0b00000a000000000000000000000000000000000009000000000000000800000000000700000000000600000000000000000000000000000000000000000000000000000500000004000003000200000000000100, 0x64d04201a2328c8a4081071902609440162482189401160980b08410c0270410d80304120e00920d40b04841210e01708600221b0a65100d700459a0e48804202c13844300c112c438081000a0658380414102c2590a000110d3850ea0280ab052c70440c640128e7900006db284019304472020c90b3ce0630808d110520805200d05507008502085a4822b01405369c50140e88210841170280a396ca0280d44120a1040a100e0aa0b004a0104a588b1010c6073cd0930404e220c980214db600009e714802630220e34a0d50140570a1cb088000509a4340828201c1a6050008101c23488300c221c83404201127059a200eb008a650d84400610e80708482120d02b04900704820c01b0820e40308210d0190688029184124680229064098e0810251314c4580420b2600000000000c00300000000000⟩
def t24_241 : Rule := ⟨241, 10, 0, 240, 0x20808a2880, 0x0, 25, 0x1817001600000015000000000000141300000000000000000000000000120011000000000000000000000000000000000000000000000000000000100000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000d0c0000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000009000000000000000000000000000000000000000000000000000000080007000000000000000000000000000605000000000000040000000300020100, 0x79812b3459651ce8426d000007544fb42282881ef115d0007760122084a14a12088409dd093007a449192864611ad00c6082170713a084120ac4d0d4820124c780b59082065e02d318404f4210e0275825d80b0481f10dd025d000805502000758077a5289c340e0d1470b01c362850242109780e355cb02d604818034c98030b582825e0c02631c098142883134691c4c2281426064281443238962c8c1142819038c640307a4141ad0c01932c0181206b40d3aac701e9084240a146c380d0e28b0702c3914a0ee01ae00040aa01000ba40bb58f8120d01ba41ae4070842f20218cb407a604109ad01e32480412b0b2350482105c8e0e84106300b58862614989225e00c90bb90211048528521044806ee000ba88f781141442df22ae00000b6421738a69a2cd4819e0000000000c00000000300000000⟩
def t24_313 : Rule := ⟨313, 13, 0, 312, 0x20808200a0, 0x0, 25, 0x180000001700000000000000000000000000000000000000160000001500000000000000000000000000140000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000001211000000000000000000000000000000000000000000000000001000000000000f000000000e00000000000000000d000000000000000000000000000000000000000000000c00000000000000000b000000000a0000000000090000000000000000000000000000000000000000000000000008070000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000500000000000000000000000000040000000300000000000000000000000000000000000000020000000100, 0xdb0526e73809602cdb9850e70b42e8754a4c6931a15d2b81e0029289e537d697dc5b6286800c7200e685ed3c7b529b008d3021104e70832968c20db1044806e977079e20c308b6d0dd6b907c76ee04cb0c30e310bb9d3d0e4c1094bacc7d33ae160431b0a3ac17532523c858c5d43aca014e7a2b5c91284635e8adb14005dd200528082028500877505966a955ea214148ab556a996069956aad512828457aa9566900aee100a14041014a004bba0a28db517ac6214893ad45e7280535c2ba31a13c4a4cae835c50d8c206875ccbe335d29083270bcb9dd08c70c30d320776e3e09d6bb0b6d10c30479e0ee976012208db0431694c10e7208840cb100d94ade3cb7a167004e30016146da3be96beca79149400781d4ba858c963252ae1742d0e70a19db3406901ce764a0db00000000000c00300000000000⟩
def t24_337 : Rule := ⟨337, 14, 0, 336, 0xa08a0820, 0x0, 25, 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000160000000000000000000000001500000000000000000000140000000000000000000000000000130000000000120000000000000000000011100000000000000000000000000000000000000f000000000000000e00000000000000000d0000000000000c00000000000000000b000000000000000a00000000000000000000000000000000000009080000000000000000000007000000000006000000000000000000000000000005000000000000000000000400000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, 0x6b20712281deb742884d08e90deb35932944281168c65ceb704d1b187237baaedc8d24e471005d00d8085fd7f5202700750a7310faded4882217b7af04cd0198bc7142263c98814d3e26404578b1032b17d4e8c04e2d5104440e258bd769d7e258b011108958b44d7eb28ebd711e25620127324dbe028280be718cd840b2df8617d40aa017d492f78e0e4cb857648c693219d52e31b0d8c74ab984c963126ea1d327071ef492be805502be861fb4d021b318e7d0141407db24ce48046a4788ebd714d7eb22d1a9108880d1a47eb96ebd1a47022208ab47203172be8d4c08d1ea202647cb281193c64428e3d1980b320f5ede844112b7b5f08ce00ae00e404afebfa101b00ba058e2724b13b755dec4e18d8b20ed73a631688142294c9acd7b09710b21142ed7b81448e04d60000c000000000000000030000⟩
def t24_41 : Rule := ⟨41, 5, 0, 40, 0x200a2888, 0x0, 15, 0x0, 0x2080dc6000093700000000000000001040ec9000063b0000000000000000d0700d8000027055050dba0000ae70609013b0000ec4000000000000000000000000000000000000000000000000000000000000090602370000dc80a0a0e7500005db0e0b00e400001b0a0000c0000000030⟩
def t24_433 : Rule := ⟨433, 18, 0, 432, 0xa08800a0, 0x0, 25, 0x180000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000150000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000120000000000001100000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000e0d000000000000000000000000000000000000000000000000000000000000000000000c0b0000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000000000080000000000000700000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000400000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100, 0x6c123b177f6289fdd4ec84390a11a0fbb11baae44eef0a44a5110dba6fead827abf9ae704404cb687f2371964dc8fd29e31050d88ef7c45eb513dfb227050dfc7e6198a1824a2649bd3f701d6ff1e3f8f28f2fcb4ff97407df479580a6eb9a0256d1f7d071e5a8f0ece3cb3b0f2a5b4d0f1c72c8cae97d6ba3238d34f06db131f6e985526b9f4c4e7904c89e84e573ffcd5b12b623108c46d48dab3ffcea7217913209e7232f9d64aa1976f8c8db60f2cb1c4c5d6be9753134e38f0b2da54f0dcd3c7370f15a78e0bef8b6a4059d76501a9e2fbe02e9ff2d3f4f14f1fc78ff6b80efcbd926452418519867e3fb0a0e44dfbc8ad7a23ef711b0a08c794bf13b2698ec4fe16d320220e759fd5e41b57f65db088052250f7722755d88ddf05885a9c21372bbf9146fee8dc483600300000000000000000000c00⟩
def t24_409 : Rule := ⟨409, 17, 0, 408, 0x20a0082880, 0x0, 25, 0x180000000000170000000000000000000000000000000000000000000000160000000000001500000000000000000000140000001312000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0000000000000000000000000000000000000000000000000c00000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000007060000000500000000000000000000040000000000000300000000000000000000000000000000000000000000000200000000000100, 0x4787fdffba8142aeff7fd2d10eb4033f1249eb6184fcc01eb0142aebbdd37c3dc77eeba8140e03d8d27def28fb7d8727c0b0fa7199e61f0000f49b664daf0dabd903dbb5005ee7c067ea70ffb27a4d7f2148fd71ad8eff0f8de6dd2e08d720b8779b72f0b2dd8be795614956dbe2778e034a7fbf0c04c31030fefda1c019ef0c2164bebe194830fb6408752008d857d7d52720085d254ba1004e4abebea1b1004ae1a26df0c12987d7d268430f7980385bf7f0c08c32030fdfe52c071ee47db6a9286a9e7d1bb4d0f4ed9ee1d04eb1074bb67b1f0ff71b58ebf1284feb25e4dff0e57e603e77a00addbc09bd5b0f5b266d92f0000f867998e5f0d03e4e1bedf14f7be4b1bc0702815d77ee3bc3ecbbdd754280d78033f2186d79248fcc02d708b4bfeff7542815dffbfe1e2000000000000c3000000000000⟩
def t24_457 : Rule := ⟨457, 19, 0, 456, 0x2080802820, 0x0, 25, 0x180000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000150014000000000000000000000000000000130000000000121100000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000d000000000000000000000000000000000000000000000c0000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000080700000000000600000000000000000000000000000005000400000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x4e35eb7d3bfbefec7deb5cb10793dbf2682dd778298fe7c6d0aa45bc6585ad7a52593e51aa0cdc0db9234b3ce1c86e7037307bbd4dbf0ef96fb0fe717eed0bf5bd99e4edeb7b1b667e5fe0e269b9970cd41730d66e698b0d6c2f7e237728ddc8bdf83970a11a040a4e4eb1b1a010a44aab2c4775e7bbbeeedb5dd138e0fd3bfdde4b0eb0e1b77fec7f0bdda97427b7beded81d6a77e07ee56b81b7b7dede42e95bbd0fe37feed870d70d27bbfdcbf071c8bbadb777ddde7aee234d0522508058d8d7272502058855e9c1fbd13bb14eec47ef436b0d196766b0ce82b30e99d964707fa7e66d8ded7b72799bdafd0b77e8e7f0df69f70fdb2bdde0cec0e7613873cd2c49db03b30558a7c9a4a5eb5a1a63da2550b63e7f1941eebb4164fdbc9e08d3ad7be37f7dfdcbed7ac720000000003000000c000000000⟩
def t24_577 : Rule := ⟨577, 24, 0, 576, 0x20200020a0, 0x0, 25, 0x18000000000000001700000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000001500000000000014000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000001100000000000000001000000000000000000000000000000000000f0e000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000b0a000000000000000000000000000000000009000000000000000008000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000500000000000004000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000002000000000000000100, 0x79aa0df699eaab669f70aa6d0986bec7d9b7ffde67d3be9260c68cfbbb5ead7ab5eeef32930cda0dfbaa3cc33caaef70a7300efbfaa14a1be4a14aafefb05badfc63dffbebeff7c93f7ae0f7ddc5eafe9006bfab5377df06bdc1bc7f73ebcdfd3e437e90993c2fff1f93c6f4fff83c6609de5cfe7f67ffd9fdbf35b760e7ca1d9597f7dfd65674a3db0cfbade0e5f769df5b0b7aef30cf75ed0dafb96efa707b5df30dbc52e6a6bfbefe9a9b853e706edacfdbf9bffe6fe7f3a7b90663c1fff2f63c9f8fff43c99097ec27cbfb3d7cefe3d83bd60fbeecad5fd60097f57a3bbef075efc93eff7d7dffbc63fb5d00df7f5528527d852855fdf70ace50ef7553cc33c55dfb05b30c94cf777ad5eb57adddf316306497dcbe67bffed9be37d6190b6550ef966d557996fb0559e00000300000000000000c00000⟩
def t24_601 : Rule := ⟨601, 25, 0, 600, 0xa00a0880, 0x0, 25, 0x1800000017000000000000000000000000000000000000161500000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000012000000000000110000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000d000000000000000000000c0000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000008000000000000070000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000403000000000000000000000000000000000000020000000100, 0x47ff5f9e8dbebe72b6f5ffd10ed7ab1d2ffcff3ff874ead7b0febb7fe372355c8dcbfdeebf0f3b9fe1f6fd287f9f4bf6ecf0cbef94fddfeffbf77f16fbe30f8f74fccf9bebe6f33f1df2f09d78f56ebeeffbbeb95f2d76072afd57df557d55f7d57fa8d51fe6dfbfdf782df7fef79bf40df2ff97cfbe7dbef3d6ff8f70b5ad7b7ce79be6db3ded7a5e07fc2f7fe1ebffeb4bfdf83fd0bfc1fbfd2d7ffd787fef43fe07a5eb7bcdb67d9e73edeb5ad0ef1ff6bcf7dbe7df3e9ff4fb02fd9ef7fefb41efbfdfb67f80b15feabefaabeaafbeabf54ea6eb4fa9d7ddff77d76af1eb90f4fb8fccf67d7d9f33f2ef1f0c7df68feefdff7fbbf29f7d30f376fd2f9fe14bf6f87f9dcf0fd77bfd3b13aac4ec7fedd7f0deb572e1ffcff3ff4b8d5eb708bffaf6d4e7d7db179faffe200000000c00000000300000000⟩
def t24_89 : Rule := ⟨89, 11, 0, 88, 0x20a0882088, 0x0, 14, 0x0, 0x6f0ff0f90300c0ff0ff0ff0c003000000000000000ff0960ff0f00f0ff0690ff0f00f000000000000000ff0ff0ff0c00309f0ff0f60300c000000000000000a50ff05a0d007500000000000000000000000000005a0ff0a50e00ba000000000c0030⟩
def t24_113 : Rule := ⟨113, 14, 0, 112, 0x20208a0028, 0x0, 12, 0x0, 0xe0ff0b0ffff0000000000000f0ff0f0effb0f0ff0f0dff70000000000000d0ff070ffff0000000000000f0eb0f0ebeb5f0ff0f0deb70f0ff0f0ed7b0f0d70f0d7d7a0000000300c0⟩
def t24_137 : Rule := ⟨137, 17, 0, 136, 0xa0802028, 0x0, 22, 0x0, 0xd0f0f00f0f07000e00b0000000000000000000000000f0b0f00f0e0f000d0070000000000000000000000000f0f0f00f0f0f000f00f00000000000000000000000000000000000000000000000f0f0f00f0f0f000f00f0000000000000000000000000f070f00f0d0f000e00b0000000000000000000000000e0f0f00f0f0b000d00700000000000000000000000000000000000000000000000000000000000000000000070d0f00f070d000d00750000000000000000000000000000000000000000000000b0e0f00f0b0e000e00ba00000000000000000c0030⟩
def t24_257 : Rule := ⟨257, 32, 0, 256, 0x20000800a8, 0x0, 13, 0x0, 0x7d0f0ff0ff0f0be0f0ff0ff0f00000000000000ff0f0f70df0fa0000000000000ff0f0ff0ff0f0ff070ff0ff0d00000000000000ff0b0ff0ff0e0ff0f0ff0ff0f00000000000000ff0f0fb0ef0f5000c000000030⟩
def t24_233 : Rule := ⟨233, 29, 0, 232, 0x20828, 0x0, 14, 0x0, 0xffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f000000000000000ffff0b00ff00ea0000000000000000000000000000ffff0f00ff00f0ffff0f00ff00f00000000000000000000000000000ffff0700ff00d5000003000000c0⟩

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

def t48_64 : Rule := ⟨64, 1, 2, 33, 0x2020082828, 0x0, 64, 0x0, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a40000000000000000000000000000030100000000000000000000000000000c0020000000000000000000000000000000100000000000000000000000000000000400000000000000000000000000030001000000000000000000000000000c0000200000000000000000000000000000001000000000000000000000000000000004000000000000000000000000030000010000000000000000000000000c0000002000000000000000000000000000000010000000000000000000000000000000040000000000000000000000030000000100000000000000000000000c0000000020000000000000000000000000000000100000000000000000000000000000000400000000000000000000030000000001000000000000000000000c0000000000200000000000000000000000000000001000000000000000000000000000000004000000000000000000030000000000010000000000000000000c0000000000002000000000000000000000000000000010000000000000000000000000000000040000000000000000030000000000000100000000000000000c0000000000000020000000000000000000000000000000100000000000000000000000000000000400000000000000030000000000000001000000000000000c0000000000000000200000000000000000000000000000001000000000000000000000000000000004000000000000030000000000000000010000000000000c0000000000000000002000000000000000000000000000000010000000000000000000000000000000040000000000030000000000000000000100000000000c0000000000000000000020000000000000000000000000000000100000000000000000000000000000000400000000030000000000000000000001000000000c0000000000000000000000200000000000000000000000000000001000000000000000000000000000000004000000030000000000000000000000010000000c0000000000000000000000002000000000000000000000000000000010000000000000000000000000000000040000030000000000000000000000000100000c0000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000400030000000000000000000000000001000c0000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000004030000000000000000000000000000010c0000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000070000000000000000000000000000000d0050505050505050505050505050505070505050505050505050505050505050510000000000000000000000000000030400000000000000000000000000000c0010000000000000000000000000000000200000000000000000000000000000000100000000000000000000000000030004000000000000000000000000000c0000100000000000000000000000000000002000000000000000000000000000000001000000000000000000000000030000040000000000000000000000000c0000001000000000000000000000000000000020000000000000000000000000000000010000000000000000000000030000000400000000000000000000000c0000000010000000000000000000000000000000200000000000000000000000000000000100000000000000000000030000000004000000000000000000000c0000000000100000000000000000000000000000002000000000000000000000000000000001000000000000000000030000000000040000000000000000000c0000000000001000000000000000000000000000000020000000000000000000000000000000010000000000000000030000000000000400000000000000000c0000000000000010000000000000000000000000000000200000000000000000000000000000000100000000000000030000000000000004000000000000000c0000000000000000100000000000000000000000000000002000000000000000000000000000000001000000000000030000000000000000040000000000000c0000000000000000001000000000000000000000000000000020000000000000000000000000000000010000000000030000000000000000000400000000000c0000000000000000000010000000000000000000000000000000200000000000000000000000000000000100000000030000000000000000000004000000000c0000000000000000000000100000000000000000000000000000002000000000000000000000000000000001000000030000000000000000000000040000000c0000000000000000000000001000000000000000000000000000000020000000000000000000000000000000010000030000000000000000000000000400000c0000000000000000000000000010000000000000000000000000000000200000000000000000000000000000000100030000000000000000000000000004000c0000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000001030000000000000000000000000000040c0000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000030000000000000000000000000000000c0⟩
def t48_17 : Rule := ⟨17, 1, 0, 16, 0x20a08008a8, 0x0, 17, 0x0, 0x241800000000000024001800000000002400001800000000240000001800000024000000001800002400000000001800240000000000001804000000000000001a800000000000000251800000000000024001800000000002400001800000000240000001800000024000000001800002400000000001800240000000000001824000000000000003c00000000⟩
def t48_97 : Rule := ⟨97, 2, 0, 96, 0x20208a20a0, 0x0, 49, 0x302f2e2d002c002b2a00292800000027002600000025002423002200000021201f001e1d0000000000001c1b00001a191817000016150000000000001413001211100000000f000e0d000c0000000b000a00000009080007060005000403020100, 0x201000000021000000000000480000000408000000000020000000101000020000000000800004040000000800000000000084000000400000082000000100000012000000000040008000000000000002400001800000000000000200010000006000000002000004000000001000008000000009000000008000004040002000000000000000080001010000020000400000000008000000400020080001000000200000000001000000000000000801100000280000044020000000000000001080000000020004000000000000000010008000000002040002002000000000100000100004000004000000000800800000000000000000000010818002420400000000000000000000100028040000000000000000000000000000001028000400000000000000003084000000000000120c0000000000000000100400000000000000280000002800000000000000100400000000080000500000000000000000000005000020000000a000004002100000800000000000000002000004800100000040200001000080000000000000000000000200004000080101000000100002000000000800200000000080000400000040040000200010000000080000000020000000040008000010000002000000004000080100000040200001000000008000000004000000800800000100000000400000200200000010000000200000110000000000002800000000000044000008000000000040008000000800000410000020000002000100000000080000400000000000004200810000000000000100002000004000080000000000000810042000000000000020000100000000080004000000400000820000010000001000200000000001000002200000000000014000000000000880000040000000800000040040000020000000080000010010000002000000001000000008000040200000080100002000000004000000800001000200000000400000000100000000800040000200200000020000100000000040010000000004000080000008080100002000040000000000000000000000100008000040200000080012000004000000000000000010000084002000000000000040000a0000000000000000000000a00001000000050200800000000000000140000001400000000000000200800000000000000003048000000000000210c00000000000000002000140800000000000000000000000000000020140008000000000000000000002042400181080000000000000000000001001000000000200000200008000008000000000400400020400000000100080000000000000000200040000000010800000000000000040220000014000008801000000000000000800000000004000000800010040002000000100000000002000040000080800010000000000000000400020200000100000000900000000100000800000000200000400000000600000080004000000000000001800002400000000000000100020000000000480000008000000410000002000000210000000000001000000020200001000000000040000808000000040000000000102000000012000000000000840000000804000000000000000000000c0000000000000000003000000000000000⟩
def t48_193 : Rule := ⟨193, 4, 0, 192, 0x20200a2820, 0x0, 49, 0x30002f2e00002d002c00002b0000002a0000000029000000000028270000000000000026000000000000250000240023222100000000200000001f00001e1d1c000000000000000000000000000000001b00001a19000000000000000000000000000000000000000000001817000016000000000000000000000000000000001514130000120000001100000000100f0e000d00000c0000000000000b000000000000000a09000000000008000000000700000006000005000400000302000100, 0x400002040010000400802800280200100004001080000100260900000001000080000400001000020000400000006098000000200220041100000240000180000044100880080000000906008000100004008000000000020010000400020090600000000188000040200040081420010008010000224000000000400000102000000000302c380c00000000080400000100040081008804010008000000000000002000401022004200100000808001080000108010100404020400002040020200000204081801000000000020000000080000000000402420108000400001002000080c00000c300000302000080040000100000010420040088000040020000800100002200100810400001100000800000002210100200800404880000000200000440002000100080040002008001400200800010020004000800000102000008020400010c0000003040001080200000804000001000000000020604180080020024109080000000000400000024000080400600010080000200400090010200001800002800008100040000841000000000041200001000420000280000000000a0140202000050000500008080140a0000000000000800080020011110000020080000044440080020002000080002000400100800000814001420000020040010008000200040050100008a00000800000000200000a20000405001000422000000040000803010000000040c020000100000008810800084010004008000420000000081000200100040120002000001a000a0010000000000000000000000400a000a400005000025000500200000000000000000000008005000580000a4000480200080040008100000000420001002000802100010811000000080000403020000000080c01000020000000442000800a020000450000040000000010000051000080a00200040001000800200400000428002810000010080020004000100004000400100222200000100400000888800400100010000000000000502801010000a0000a000040402805000000000014000042000800004820000000000821000020008100001400001800004080090002004000010080006002010000240000002000000000010908240040010018206040000000000800000201000004010800020c000000308000204010000040800000100020004008000100400280010040002001000800040002200000400000001120200100400808440000000100000880000208100800440000800100004002000011002004208000000800002001000040c00000c300000301000040080000200010804240200000000001000000004000000000080181020400000404002040000204020200808010800001080010100000800420044080200040000000000000010008020110081002000800000201000000000301c340c00000000040800000200000000024400008010008004281002000402000011800000000609004000200008004000000000010020000800010060900000001001100822000001800002400000882004400400000019060000000200004000080000200001000080000000906400800001080020000800401400140100200008002040000200000000000000000000000003c000000000000000000000000⟩
def t48_241 : Rule := ⟨241, 5, 0, 240, 0x20808a2880, 0x0, 49, 0x302f002e0000002d00002c0000002b2a00002900002800000000000000270026000000000025000000000024000000000000000000000000000000230000222120000000000000000000001f00000000000000000000001e1d0000000000000000000000000000000000000000001c001b001a00000000191800000000170016001500000000000000000000000000000000000000000014130000000000000000000000120000000000000000000011100f00000e0000000000000000000000000000000d00000000000c00000000000b000a000000000000000900000800000706000000050000040000000300020100, 0x440000300000c2024281808300000c000011000000000000c0000410028c0000240018000032800410000300000000280001000842000014000000001400008120004000280000014000001000001202008200820080840000040000014000000000040200308100020c0410308000420c00801000000000500008008408108000100082000400020420120020000500400001000064006002080008200020800900190000400001040804000480009000008900000062000006000210001020100000000404000000c0c22180024883030000001010000000000082101400000001a008010040200a40000000140482000004000460009480200000000280000000080216000910001000810004000408000040812200884201000020100010004200a040a10000110420000000000000000008104400004a010a0002008090000400008020540015080200001000060200800002001060002020410000002148000000410808000904008000108810000000080180404082010102402000000004220400050200005800000808000042810000202000002500008050000000020030401011020800820020804404010c00800000005082000050000000020000000000008000000005000082055204028112001020400000000000000001080400844280108000000009210800000100902148060040000020486000000002201500080020c0400000000000000001030800200054088044020000180204204000200000080001081080240000801102000411000200081210080000002004842000800044100080100082200010004212004000000100848100040008820004088010000240108108000100000040002042040180000402201102a00040010c08000000000000000020304001000a8044000000006120400000200601284090080000010849000000001080142210020108000000000000000020408004881402040a0410000a000000001000000000000400000000a0000410aa00000010030802022010400410010408808020c00400000000a010000a400000404000081420000101000001a000040a0002044200000000402408080410202018010000000081108000100209000101082000000128400000082040400060800400001004060000800004010a8002a040100002000090100400050805200002208100000000000000000042088000085020500420008000804000080421100448102000010200020008100080008900068401000000001400000000401290006200020000041202800000002500402008010058000000028084100000000000808000000c0c112400184430300000020200000000804080008400060000046000000910000090001200020102080000200009800900104000410001040060026000080000200a00004004804204000200041000800010810210010000a00000000080100304200010c0820304000810c00402000000000028000002000002101004100410040480000080000028000001400020004810000280000000028000042100080001400000000c0000820014c00001800240000314008200003000000000000880000300000c1018142404300000c0000220000000000000000000000000c000000000030000000000000000000⟩
def t48_337 : Rule := ⟨337, 7, 0, 336, 0xa08a0820, 0x0, 49, 0x30000000000000000000000000000000000000000000000000000000002f000000000000002e002d000000000000000000000000002c000000002b00000000002a00000000000029000000000000000000000000280000000000000000000027000000000000000026000000000025000000000024000000000000000000002322000000210000000020001f00000000001e001d000000001c00001b0000000000001a00190000000000001800170000000000001600001500000000140013000000000012001100000000100000000f0e000000000000000000000d00000000000c00000000000b00000000000000000a000000000000000000000900000000000000000000000008000000000000070000000000060000000005000000000000000000000000000400030000000000000002000000000000000000000000000000000000000000000000000000000100, 0xa00100808008110150a41a05404420020200400a0000009841400000000a0400e80100402b0010a000000001412600014008020410606200082010040820008909041080200140004000810400800081a008452851200a42000200104200010038000020002c20012400011144400018400838000800002c004110010000e040088c00a0000a003220010b0000400441000008280440002440002108014020480001180001102820000802000408081088041101000000404410220420201000802000040041052012aa0000001824000000aa84085041001000000400000c084290090100002800004060068120300000100010802001212002100004002148001000048008484008020400001570804008000000b08082020e0000002001020d54000010602020820104040900240000180060101040820808090400000044129204920000001882240000008610868411000000036000413080022040000000000000010880020c410009c00102180003000400060c84200008123090001000c000248040840821040900004602001800002400809100006010482012080034108000090002900014821400068000600002041c0020000005280800000500008500005200005000002028500000587100080004b00010000a040010a00004000e100020004d20c121000800002004801301800240c40210080000200048430000483100001480218c08000000203248021400004c210000388c8000802001000404100140041010004008020002322c040028080128101000100008412000040004042840202800108001404021420200020000482100008000808148010140020344c4000401002000808200280082020008004010001311c0000843200002840124c04000000103184012800008c120000c212000400001008402302400180c801200400001000848304b2000400087000200005080020500008000d200010008e1000000a140400000a00004a0000a10000a000001014a00000a40038204000060001600028412800094000900001082c00104804120806000089010024000018004062000090208410210201240003000800090c48100004213060002000c000184080039000823040011080000000000000020440010c820006c00000008821610861000000244118000000492049482200000020901010410208080600180000240090202080410404060800002ab0408004000000704041010d0000001002010ea80000204010021210012000080012840020000840048480040108000800000c0481600602000014000080900942103000002000000800820a1021550000002418000000554804a08200200004010008040420440822020000008088201108101020004010000414088000188000120402801084000224000220141000008220020000d080044c00500005003110020700008008820034000010001c10021800022288800024800434000400001c00800042080040004250048a14a2100581000100208100020002800401082090910004102008041000460608204010028000648280000000050800d4020080170020500000000282190000005002004040042202a058250a808810010100800500000000000000000000000c000000000030000000000000000000⟩
def t48_433 : Rule := ⟨433, 9, 0, 432, 0xa08800a0, 0x0, 49, 0x300000000000002f0000000000000000000000002e00000000000000000000000000000000000000000000002d00000000000000002c0000000000000000002b00000000000000002a000000290028000000000000000000000027000000000000000000000000000000000000000000000026000000000000000000000000000000000025000000002400230000000000000022000021000000000000000000000000002000001f0000001e0000000000001d0000001c00000000000000000000001b00001a19000000000000000000000000000000000000000000000000000000000000000000001817000016000000000000000000000015000000140000000000001300000012000011000000000000000000000000001000000f000000000000000e000d000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000a00000000000000000000000900080000000700000000000000000600000000000000000005000000000000000004000000000000000000000000000000000000000000000003000000000000000000000000020000000000000100, 0x448000201c0833000c021004803000cc203408000211000009264640102008849000000000000612200804019198600049084321002c020000120094160084000080380048c1206104210382801003000c4010803c0204013000c0040282c04810164a000101844a00060800000000209000a112404000a194004a1040008a004300830014001400c200c100a2000104a100062200221014000215009221488600548000140488008890004818020084180050301220c308840c050024120080242100200000809601012400846468291912001840409602000008008088101600003130420290410680810c4c0000940422020080201384000230c0c040184001240103030c800012c4080205250404880200888100000c00300000422200802210105850000a400100a04a1a1000000000000004a4a10a004001a000a102034008a0130c003804400001102c0030c40a2001c08040a1000a002851850000410020080041000052452800a0004a0a100002c4a0130000001204141084000000c40a13800004a00405008000588000006c820c3082390000022500020050100090461ca04000a00040040200801001000a00010a3491060000800a001240014060910a1004a046090140018400a00200050281008400000885080490280610205220000012004280500000009262800402140494928616101480100289860000000200108224910040020394003c0016c08001004618820400808090042060450024028090900606028018005109081006020004a00851400000850022a0410a88005200000145200a10000085004a28000004a00115082054400a10000028a1005200040600810908a001801406060090901402400a206042009010100204118620080010368003c0029c04002008924410800400000006191400801280868614929202840200146490000000a014200480000044a04086014092010a110000021008140a00040050021800280906205200850890602800248005001000060892c508000500080080100402002000500020538620900080a004000a44000009c410c3041360000011a000100a02005200001c850230000002108282048000000c80523400008505200050014a24a00008200100400820000a18a1400500085020103800450230c003408800002201c0030c8051002c040800005800200508525200000000000000858520500800250005a1a0808440100444200000c0030000081110040112020a4a040102348000130c0c080248002180203030c400021c80401004044202900003230810160820940420c8c000068081101001000004069020218004898941626210024808069010000040084240100482400a0302110c304480c0a001821004018120009110011202800012a006112844900a84000280844004460008520800045008300430028002800c100c20051000208520029850002024885000904000000001060005221808000526808120341402003000c8020403c0108023000c0080141c0842086048312001c010000210068290048000040340084c210920006198980201004486000000000000921100408026264900000884000102c0433000c012008403000cc10380400012200000000000000030000000000000000000000c0000000000000⟩
def t48_577 : Rule := ⟨577, 12, 0, 576, 0x20200020a0, 0x0, 49, 0x30002f000000002e2d0000000000000000002c000000002b00002a00000000000000000000000000000000000000000000000000000000002900000000280027260000000000252400000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000002000000000000000000000000000001f00000000001e00001d00000000000000000000000000000000001c1b001a00000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000017001615000000000000000000000000000000000014000013000000000012000000000000000000000000000011000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0c00000000000b0a00090000000008000000000000000000000000000000000000000000000000000000000007000006000000000500000000000000000004030000000002000100, 0x2043a8001010342a4053808202c501a81c0404002ac10800488910010412004009c91203c08463600100841040046221008689012030210cc09c9041004106360330480c084062920029802602821c4448000c1211448430002111348280980268051940008c04028100ce02c0960380b3004280103200016450c0060699a0256900000000300c0000000069580a669090030801009e829cc15016000080410200009405433682b60040200144898083304464200188828222400819110cc20262114000008ac4874a430001100868002920044000c1a1d213a200001254009520a90418260000814200009824106a08560015840010124a5cc002024800080d827020002180800335a1840400144a03a02900400802052813c4285080200100680ac0a11400012461250420e94400a20000008a00116b08105849184000500289320200e60300033004100cc000c09b00808c628005022a210060140900c150a21200848a0543006014090048a88040a80012082825a140101220088404014a58282084002a010c0000064148020126120cc4411330849840802141900000302990a0001604003010c0071964d003040c001094000a066800aa0e000000000014a1a400eb001a4a140000000000b0aa05399a00010003c5c000c000300c0003000353c0004000a66c05101400880844541a02084800212080a415112022001404508424a08860080014a7002051450800da14002009220a181200011050888b100442105830aa0c2504811004e22205044000850190240185020029e001c003400b68008052401806405204a026018024a010016d002c0038007940040a180240980a1000220a0444720088120a430550c1a08422008d1110a08800048185044900400285b0010a28a0400e528001006110524210a202800440488a82501048400121040582a221011002808a0366500020003cac000c000300c00030003a3c0008000599c00550d000000000028525800d700258528000000000070550a166050002908003020c00b2698e003080c002068000509940c0000098284010219210cc8822330486480401282600000308054002104141a52802021100448080285a41410480015020115120090280600c2a051210048450a830090280600845440a00146310100d90300033008200cc000c06700404c91400a000218921a0810d6880051000000450022970420a4862480002885035016008004010a1423c814a0401002009405c0522800202185acc001018400040e41b01000124040033a5248080021a8006a10560824190000428100006418209504a9002a48000045c84b85830002200494001610088000c252e1235100000288464043308898100244414111800426220cc1019122800402006d416cc2a02900004082010000680a83394179008010c0090966501a9600000000300c0000000096a405996060030a2680004c08014200cd01c0690340730081402031000298a016401901412c8884000c2122884830001222384140640194004946021030120cc06c6082008209390330840c0480916100844620020821008006c62103c0489390020048208008911200108354002020381580a3404101ca02542c08080015c2040000000000000000000030000000000c0000000000000000000⟩
def t48_673 : Rule := ⟨673, 14, 0, 672, 0x800a0820, 0x0, 49, 0x302f002e0000002d000000000000002c000000002b000000000000002a00002900000000000000000028000000000000000000000000000000270000000000260000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000002400000000000000000000002300000000000000000000000000000000000000000000000000000000000000002200210000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000001a00000000000000000019180000000000000000001700000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015140000000000000000000000000000000000000000000013000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000110000000010000f00000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000d000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000b00000000000a00000000000000000000000000000009000000000000000000080000070000000000000006000000000500000000000000040000000300020100, 0x601520099482b0832054048002101508c20e82166008540900062002a10e08483201171f00f4d4408c2120b04a8008900016062004f02ce108640002382c800019204b380f1008909403460432ac11c20884d08001c3400207122083443a8c1091c0404264404081812426268420081298981842420101198101000052000000808a085555520085555520a20200000085000a0404206429059e18868912c00384629224b650681908101009c2c00298041261004424890062181100498410268003836091fa2048853c5010400200600900800104053c522108af4602001009030d1f002239121c1434846c8800f470c0600400808e4180025b6200808101050280504042020089e5800241b2040aa1831a140105c00820845512082003504014a4c24aa010d8e480943f0101000024280550281800004040fc16021b270021018e60000110c50880a07d0a02205304400009b240480088084c111083000616c2c801402383949000c20444312022055882080040a0a61861812500584249249a0a010020822550446248802480031861c212014084834924c00218022189110002b63620510006610a0822558820a049900045089c9e800031004382090848a1ac047001400d103a4a21206082c1004c021086394411428484028800c300228012128144116c92048007008312040040a11878014aa1402d244a01001084c200d002140234801388c84440011882244001112322c4021c8014808f5144a96a02000304002803c0280010c00080a96a1145f20008a000001433710131ac8569523a4c404dcc1400000a20000045000002833b202325c4a96a1358c808ecc2800000510004fa288569501000308001403c0140020c000405695228af101280138402344c48880022441188002221311c8012c4028400b0043210800805224b4028552801e188502002048c100e0012049368822814848014400c300114021214288229c61084032008341060484525c08b002800e20358512109041c2008c0001793910a2000992050411aa4410508660008a046c6d4000889184401840032492c121028048438618c00124011246220aa44104008050592492421a00a48186186505020010411aa044048c222043000929c1c402801343686000c108883210110012024d90000220ca044050be050110a30880000671808400e4d840683f0202000018140aa0142400008080fc2901271b080552432528020ac0041048aa21041003a0802858c18550204d824001a791004042020a0140a08081010046da4001827101002006030e2f001136212c2838489c4400f8b0c09008004062f510844a3ca0208001009006004002080a3ca112045f8906c1c00164082192008818460091242200864820194003439008081098160a6d24494621c0034891611879a094260420200000a1000000404504aaaaa1004aaaaa1051010000004a0005808198808042421819194810042164642481810202264202038908315c22c10448e04002c380010b21104388354c2062c029091008f01cd204980001341c4000261087340f2004606800091001520d048431022b2f00f8e8804c1210708540046000902a10066841704310a8084001202a04c10d41299004a806000000c0000000000000000000000000000000000003000000⟩
def t48_769 : Rule := ⟨769, 16, 0, 768, 0x2020802880, 0x0, 49, 0x30002f00000000002e0000000000000000002d000000000000002c0000000000000000000000002b000000000000000000000000000000002a0000000029000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000000000000000000000000000000025000000000000240023000000000000000000000000220000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000200000000000001f00000000001e00000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000001c00001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000015000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000130000000000120000000000001100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000f0000000000000000000000000e000d0000000000000c0000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000080000000007000000000000000000000000000000000600000000000000000000000005000000000000000400000000000000000003000000000002000100, 0x1828113d09020562b009100c3004600e895080607c44282408121000054a41a28dcc8040aa010233728a41a1500004842044801bc193200e506d083048210c207905b008c643e4021108100b002410d1206c68cc0855203329390847041800e00420101d623b4026c6230036000410009c00c8939801ec897404010d04622c880c004303a452be851ac0c1003022388910704050a0546219262249a10401182440104a6188986489150a050b014d440b108085013818022880242c40520204e0117140e003922a1d6981110144c02082820803114044426974a886c0092510891960418010886ce2008b39220402410964620458600c404840800a075923a30b2288e0cac865d0a002012101300420b606812c00040810034d8271c0042010003842909e08100101aa40110004aa04aa1a0aa0a4aa10aa10004401aa404053ce460481870200e6048564001952109b0080d2421091b3c0643040230032c012132185b28e5248c484038c00c8010c190480652901190ce460840a0d8270a012091b30644068590210db6a05c1204806100044859006521100049021084350a9e700ab600152851205808140246918014202508452854009ea000a085508a8c0c242211321314c48c4488183032a205520a00988a6c210650c8102251a100004a4588042305904839a2260105a02084a05138c804c69882269310232c450a12080a5040020003100ed2c630341196296896441c0c9387b004c00080000280414844b02db9250840140120586e780e112141028000ac832d844048c0480610891144620490210321011278c23a05c431e488084c08409204622889108601203120221b4c135000140828488701e761a0480280210a49db40d221282014000010003200de1c930382269169469882c0c634b7008c00040020a50104850a234c408c96441196320131c8a05210405a08064459c1209a0c42011a2520000858a4408130a608436511900504aa0454c0c181122312328c84c8844243031510aa105000579002a14a210a404280189624028101a048a14a8006d500e7950ac21084092000884a6009a122000860120483a056db08409a1602260cd89048050e41b05021062730988094a60120983080130031c02123124a714da184c848034c00c4020c2603cd8908424b0100d9084a980026a120670040e181206273c0020255802200085508552505505855205520008802558080a8107909421c00080420038e41b2c0081020003481606d04200c80848040050ba61353071144d0c5c49ae0500102120230061a20462690824020449cd10047361108018206989108a4900361152e9642220288c010414104032280888196b85449c007028e880720404a023424011440181c80a10108d022b280d0a050a89126191186520802241880208592446498462a050a020e08911c440c00830358a17d4a25c0c2003011344620b080202e91378019c9130039000820006c00c4636402dc46b808042007001820e2109c94cc04aa10331636048b082400d00810884027c263100da09e043084120c10b60a7004c983d80122042120000a8582514ecc408055020133b1458252a0000848102414223e06010a917006200c3008900d46a04090bc881418000000000000030000000000000000000000c0000000000000⟩
def t48_1009 : Rule := ⟨1009, 21, 0, 1008, 0x808a2800, 0x0, 49, 0x3000000000000000000000002f00000000002e00000000000000000000000000000000000000000000002d0000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000002a29000000000000000028000000272600000000000000250000000000000000000024230000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001f0000000000000000000000001e1d0000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000001a000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000001700000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000014130000000000000000000000001200000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d000000000000000000000c000000000000000b0a000000090000000000000000080700000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000400000000000000000000000000000000000000000000000300000000000200000000000000000000000100, 0x9f0852831448cae674906969061d9ba32114c28520f600004a0010a50a00501a40a1a0aa0a4a01a40500a05a0400a10a930bfc381f2f16800190c097d60306400294f8f42c3fe0c60f0b013570246003180921af82fa486024c009180d5c40e0f000f8932f8e016713c0361f0960f49c03c4d940b2f8c62f000185aa0a8408345c4a5a2405555018a5a1351c2012a0aa5240c0ac23015768003239181fb41ef4246c8c0029d540c83a030231ef180ce4746cea92508055020586ab391d1b3024fb4c801c8014c543aa8484543a48000021ac151212aac1531402340a0f270e7a90c4882944136755d9c41168221306adb0d8f0a083240164309c193eb64b9b0410e6e19ebc64360c194018c2040f68a1e3550313912881a728da422846c4c055cb4a29f01040806404148a2327528a274be1d8a285d8c8a2141019020101c60ec064198a9c4562a376009dca895136a2641903b09340501a85a511aa2524954a60200809a1561858aa445a52a40503808a4274279e4402820454aa1510828011b6d81d81a202c0730153a3c9b8cc9264a9040410106a1986332e63cac540cd064800c99446226c1496b009be600e96143988911663002190e099a382a4411242360525f7df58509c8184411a82ca660b04302621c38b133309bc4c004100313e60ccc4e2c348980c10985884804a982a64002565428159580019a826a10212252600303f0f116b3ee0c40c0c0482103030130bbce944f0fc0c00609f0cb00e0e462409f0449966110f601891b0b00e30f609093e19c4c0c42b0034be4219966481be1c00e813031364bc6063d26c8c0c81700387d81266998427d2c00d4230323987c90906f0c700d0d891806f0886699220f90246270700d30f90600303f0f22973dd0c80c0c084120303023077cd688f0fc0c0064a4484085641598001a9a8142a6a4002654195201211a1908301912c3472333067c8c008200323d90ccc8d1c384640c20d066534158822181390a1afbefa4a06c4248822541c59907098400c66889119c286970067d900d69283644622993001260b302a353c674cc61985608082020952649331d93c5ca80ce03404581b81b6d88014108a8552a2041402279e42e425101c0a0254a5a22551a186a859010040652a924a45588a5a1580a02c90dc09826456c8a9153b9006ec546a23951982603706380804098082845131ba1451b87d2e4514ae4c4512820260102080f9452d3aa03236214425b14e5811489c8c0aac78516f02043180298306c263d7987670820d9d26d7c98390c268024c1050f1b0db560c8441688239baae6c822941123095e70e4f0502c4028ca83554848a835840000125c2a212155c2a32801380132df240cd8b89cd561a040aa010a4957362e273018f78c40c05c1302ab94003136242f782df8189c4c0016ea80c43503024a5505480438ac85a5180aaaa0245a523a2c10215055a18000f4631f4d029b23c0392f0690f86c03c8e68071f4c91f000f07023ab01890032406125f41f5849018c006240eac80d0f06307fc342f1f29400260c06be90309800168f4f81c3fd0c9008500205a0500a02580525055058502580a0050a508005205006f04a1432884c5d9b8609696092e67531228c14a10f90000300000000000000000000000000000000000000000000c00⟩
def t48_113 : Rule := ⟨113, 7, 0, 112, 0x20208a0028, 0x0, 17, 0x10000000000000000000000000000f00000e000000000000000000000000000000000d000000000c000b000a000000090000000000000000000000000000000008000000070006000500000000040000000000000000000000000000000003000002000000000000000000000000000100, 0xb7a2145285148ade0e00e101aa404b00ba3046e498261b910c02760221d748809d808872958142568d2204042cbe14be381010c898170c30d426230231d8852852274c80132e44a14a11b8c40c4642b0c30e8191308081c7d287d34202044b16a4281a94e1101b90112eb84406e403089d8641927620c0d00d20255808700757b5128a14a2845ed003000000000000c00⟩
def t48_1153 : Rule := ⟨1153, 24, 0, 1152, 0x20800a00a0, 0x0, 49, 0x30000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000002d00002c000000000000002b00000000000000000000002a00000000290000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000250000000000000000000000000000000000240000000000000000230022000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1a0000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000171600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000014000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000f000e00000000000000000d00000000000000000000000000000000000c000000000000000000000000000b0000000000000000000000000000000a0000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000080000000007000000000000000000000006000000000000000500000400000000000000000000030000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x868c442c6b34486c112669d82769984439211ce938113292061331a526f828142691a1a5285a4a469814282f985a4cc490856d01f0b4920b048f533999666cc5f210e0861e0f4079520a5b654c0b0091628045f3a700dacf5102894600e03159e5a021031c4352a4a032654432396c8c11598c0a1a85c134c04802c12a05fb9f0009f2015062418905408f6000f6ef50a8438043fa23f0040a27318f601500005409f24cd8a0100fc8afc10a4005f01a0a04ae11a4a4a0000a1a1a44ba10a0a40f5001a566dd3d0c0a0020b53a60c7bebed309ac5e0800a0307c77990df204920c6bf32459654ea9826ab1596518cfe93086108f705890cf0c0d0ac094a8724b5aa5e18d2a1603a07030f306250244920c00fce3652932d21755d4878c6859cb3f00308611802801c04245a584a548539aebeba6c5215a125a5181034028081d6007c04062648cbd5ceeaabb357e3219890103d00974206204595ed293c209214fc0d82703f1486083c687b56510890a4284f113324389815592a3aaca86554262c18cc44f1281a01680648159c92a419c45a806902a513641a8636542190294019f230fcc6858d13a08b3e5145bce20ac47252933f0c8f6404133216263743b23286481c963421928c8ec1dc98948cc4106c5f230c024b53f93d20140be014087c6fc5e18030c8f539061555012ae249aa4c581820eb08242531aa618ba8405554909c9c463c7cd1ce0c8e124006900184b230b3473d3c9136360b3975400d937eeb503a0006699000ac05ebbdc670015d6ce084909200e8c3dc8c619de666999b76493237c32b00860612048606100d4c3ec4c926ed9996667b986313bc317004909210736ba800e63bdd7a03500099660005c0ad77ec9b002ae9cd06c6c893cbce2cd0c4d2180096002487130738b3e3c623939092aaa0215d186558ca42410d704181a325592475480aaa8609caf130c0187a3f63e102807d02804bc9fcad24030c4fa3608233129193b83713149842c693812614c4dc2ec64684cc82026f130fcc94a4e2350473da28a7cd105c8b1a1633f0c4f98029409842a6c615826c8a54096015a2398254939a81260168058148f22331834642aa615355c549aa8191c24cc88f2142509108a6ade163c106128fc0e41b03f2849043c94b7a9a2046042e900bc08091984c7eacdd55773abd3126460203e006b8101402c0818a5a485a84a365d7d759ca12a521a5a2420380140188610c00fcd39a1631e12baae84b4c94a6c73f0030492240a460cf0c0e05c06854b187a55ad24e15290350b030f3091a0ef108610c97f318a69a8d56419572a69a24cfd63049204fb099ee3e0c0500107a3590cb7d7de3065cad04005030bcbb6605800af02505085d225858500005252588752050580fa0025a83f513f008051b324f902a0000a806f18ce450200fc45fc201c2150af76f0006f102a09182460a804f9000f9dfa054834012032c83a15850319a8831369c4c22a64c05254ac238c08405a79a8c07006291408af35b00e5cfa201468900d032a6da504a9e02f0786107084fa33666999ccaf120d0492d0f80b6a10923325a19f414281962525a14a585896428141f64a58cc860494c881c9738849c221996e41b96648836122cd63422316100000000300000000000000000000000000000000c00000000⟩
def t48_1201 : Rule := ⟨1201, 25, 0, 1200, 0x20a0822800, 0x0, 49, 0x3000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000002c00000000002b000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000270000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000002300220000000000000000000000000000000000000000000000000000000021000000000000200000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000001b1a000000000000000000000000000019000000000000000000000000000000000000000000000000000000001800000000000000000000000000001716000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000001100000000000010000000000000000000000000000000000000000000000000000000000f000e0000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000a00000000090000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000050000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100, 0x13622bb97194b30b751a406901a45de0ce164d6ee889c40080764d92d2783982525c0883c2203585826c2d8786719d020ae40e1c1a44b2e06119139341c6c464490b8e11a434b01ba0660b24cd1daa5130b91842000081246e0c45aa747318e099024720d01627e2072c9d8406eb90127638d08bd8940708d1802d84d9e320562a0d6341ac769d3a41c970a89508cb6712780b95507de8213e380a6c11087d204439a02cbc482b7d0556e0b28d8a70c45ca00943b9831554c26ec1600a35130da2728e09d386215011a023c7a397d8be27d6cad3c80a44054892c760e24d2024820c857e3839c32558c36c2cbd5230821808718b08e43ec8c80b1140d07be04914610bed070144e02323bc1b2091b376a535801c4068eec48eb213bb290134025c5a9dce4604a2c227301889d03709e7e5c35bdb60dc0762240cd8838a10b97803a02c45dd83dad33060090cc7a7c27751380ac02d6e0a10ae010ae04010e000eeb4be1ebb000b04010ba040ba04aa02602d0957d0aa729dcc916eb94633768daa07d5607809800bc8b5634ea06ed09464345882251c191607b90ab1c95e23e0e2899a6a31e1030d604d55814255710970c04b4ca9a6628b0cc98d45baab79d0544027be82bed80115076deaae517263308581188999777a75ad2b80300c02e87a5daddd6662244252030a44381e505ea794ce1b2e14b8e4b316dab505b42c11a0c04192050ada4470b8ccb02943c1680e332e0d11a7a0508641001a06e181291c646117a74b69e1dad449193468424b90a4006a4076ecbc8750b718108a6419a20424de05d23e3b9d01a909580b9dc7c4ba07b2420459826510818ed0ae13d376e0256002509d242162c98922b5b8796d2e5e886263894818760580082610a05e588b074cc701683c2940d331d0e225b50a04982030588342da0ad5b68cd271d2874d87329e57a0a781c2250c04a42244666bbb5ba5e1740300c01d4b5ae5eee99911881a10cc64e8a7557b6e0a8801b7d417de4022a0b9ed55da2b19330d146659532d2030e908eaa4281aab206b0c0878c5659914707c47a938d509de0689838a4411a2c26290b760572c6ad13d001901e06abe055b16ecc629d768933b94e550bea90b4064005205d0205d08020d000dd787d2d770007080207508075085576b403501c8aee43e5e33090060ccb5bc1bba23405c01e9d0851c11b302446e03b06dbdac3a7e790ec0b91180ce44345206273b95a3a402c8094ddc84d71237716023801aca56ecd8904d83dc4c4072280e0b7d086289207de0b0288d013137c2710d18e1018410c4abd3436c31aa4c39c1c7ea130412404b24706e34912a0225013cb536be47d1be9c5e3c405880a8461cb90714e45b0c8ac50068376432aa8c19dc290053a230e51b14d076aa0bed4123d34059c2204be108836501c7c8417be0aa9d01e48e6d310a9150e93825cb96e3582c6b0546a04c79b21b4018b10e0291bd10b1c6e4809d76021b934e047e4680b04e240990718ce2e55a230762481000042189d0c8a55b8b324d06605d80d2c258871d09226236382c9c89886074d22583870275040b98e61e1b43641a1ac0443c1103a4a419c1e4b49b26e010023911776b2687307ba2580960258aed0cd298e9dd446c800000000000000003000000000000000000c000000000000000⟩
def t48_257 : Rule := ⟨257, 16, 0, 256, 0x20000800a8, 0x0, 22, 0x0, 0x6effb90c707e0ff0bd0d30e6ff9b0eb0d30550c70eb0ff00ff0df06b0be0e90f70ff00ff0ef09707d0d60fb0d9ff670d70e30aa0cb0d709dff760cb0bd0ff07e0e300000000000000000000000aebeba0f00a101404a00f57dff7d00e0ff0c30ff0b0000000000000000000000007b69ed0cf0e50eb05b0f30e5d75b01f03809602c0f400000000000000000000000f3d7cf01a0e908206b0a40f3ebcf0250d604109705800000000000000000000000daeba702f03406901c0f80b796de0cf0da0d70a70f300000000000000000000000beffbe00d0ff0c30ff07005d7d750f005202808500fa00000003000000000000c0⟩
def t48_353 : Rule := ⟨353, 22, 0, 352, 0x20800020a8, 0x0, 17, 0x10000000000000000000000000000000000000000000000000000000000000000000000f00000000000e0000000000000d000000000000000000000c0000000000000000000b00000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000600000000000000000005000000000000000000000400000000000003000000000002000000000000000000000000000000000000000000000000000000000000000000000100, 0x8f1ff7febfdff4f20fe2dcef69fb378bf014eeaeffffbabb145fbe8f637dc9f2bef0facff5ffff5ff3af07ee63ffd7ffc9bbd0fff5ff6aa9ff5fff0e6f7fbc7d3efdf9b0d9fbf7cbe3dfef670fffaff9556ffafff0bdd93ffebffc677e0f5cffaffffaff35f0f7d4f93bec6f17df028dd5dffff757728afd1ecdf96f73b47f04f2ffbfd7feff8f100030000000000c000⟩
def t48_401 : Rule := ⟨401, 25, 0, 400, 0x20808a2008, 0x0, 36, 0x0, 0xd0d000ef00ffff00fb0007070000fbef0000000000000000000000000000000000000000d0d000fa00dd7700af00070700005ff5500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070f0009f00fbef00f6000f0d0000ffff0000f03000ff00bffe00ff000c0f0000dd770000000000000000000000000000000000000000000000000000000000000000000000000000f0d000fb00bbee00ef00070f000077dd0000f0d000bf00bd7e00fe00070f0000ffff0000f0e0007f007ebd00fd000b0f0000ffff0000f0e000f70077dd00df000b0f0000bbee0000000000000000000000000000000000000000000000000000000000000000000000000000f03000ff007ffd00ff000c0f0000eebb0000b0f0006f00f7df00f9000f0e0000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e000f500eebb005f000b0b0000affaa000000000000000000000000000000000000000e0e000df00ffff00f7000b0b0000f7df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c000fd00effb007f00030f0000ffff0000b0f000fd00effb007f000f0e0000f69f000070f000fe00dff700bf000f0d0000f96f0000f0c000fe00dff700bf00030f0000ffff000000c000000000000000000300000000000⟩
def t48_449 : Rule := ⟨449, 28, 0, 448, 0x20a00a2008, 0x0, 36, 0x0, 0x7070f00700d00f0d0d0f075d00000075d0fa00000000000000000000000000000000000070f0f00f00f00f0f0d0f05f7000000df50f0000000000000000000000000000000000000f0f0e00a00a00b0f0f0f0eff000000ffb0f000000000000000000000000000000000000000000000000000000000000000000000000070f0c00e00b0030f0d090fff000000fff060000000000000000000000000000000000000000000000000000000000000000000000000b0f0c00d0070030f0e060fff000000fff090000000000000000000000000000000000000000000000000000000000000000000000000f0f0d0050050070f0f0f0dff000000ff70f0000000000000000000000000000000000000b0f0f00f00f00f0f0e0f0afb000000efa0f0000000000000000000000000000000000000b0b0f00b00e00f0e0e0f0bae000000bae0f5000000000000000000000000000000000000f0f0f00900600f0f0f070fbf000000fef0d00000000000000000000000000000000000007030e00f00f00b0c0d0f0fff000000fff0f030f0f00f00f00f0f0c0d0fef000000fbf070b070f00f00f00f0d0e0f0ff60000009ff0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070b0f00f00f00f0e0d0f0ff90000006ff0f030f0f00f00f00f0f0c0e0fdf000000f7f0b0b030d00f00f0070c0e0f0fff000000fff0f0000000000000000000000000000000000000f0f0f00600900f0f0f0b0f7f000000fdf0e0c00000000000000003000000000000000000⟩

def stage48 : List Rule := [t48_64, t48_17, t48_97, t48_193, t48_241, t48_337, t48_433, t48_577, t48_673, t48_769, t48_1009, t48_113, t48_1153, t48_1201, t48_257, t48_353, t48_401, t48_449]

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

end TwelveNeg

namespace TwelveNeg
open LiftGrid12m

def startSet := first seed (seed.oct.two::odds)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case100 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1010 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1011 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1012 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r7] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1020 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1021 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1022 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1100 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r11] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r5, r3, r2] [] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r3, r2] [r11] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111210 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r5, r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111211 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r5, r3, r2] [r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111212 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r5, r3, r2] [r13, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case111221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r5, r3, r2] [r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112220 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122210 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r5, r3, r2] [r13, r11, r7] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122211 :
    visit data seed go4 [r23, r29, r31, r37] [r19, r17, r5, r3, r2] [r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11122212 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r5, r3, r2] [r19, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112222 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r5, r3, r2] [r17, r13, r11, r7] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r5] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112110 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112111 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r7, r3, r2] [r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121120 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r11, r7, r3, r2] [r13, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121121 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r11, r7, r3, r2] [r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121122 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r11, r7, r3, r2] [r17, r13, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112120 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r11, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112121 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r7, r3, r2] [r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121220 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r7, r3, r2] [r13, r11, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121221 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r7, r3, r2] [r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121222 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r7, r3, r2] [r17, r13, r11, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112210 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122110 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122111 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r11, r3, r2] [r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122112 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r3, r2] [r17, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122120 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r11, r3, r2] [r13, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122121 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r11, r3, r2] [r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122122 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r11, r3, r2] [r17, r13, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122210 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122211 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r3, r2] [r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1122212 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r3, r2] [r17, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r13, r11, r7, r5] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1200 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12010 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12011 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12012 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12020 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12021 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12100 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12101 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12102 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121110 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211110 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211111 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r11, r7, r5, r2] [r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111120 :
    visit data seed go4 [r23, r29, r31, r37] [r13, r11, r7, r5, r2] [r17, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111121 :
    visit data seed go4 [r23, r29, r31, r37] [r19, r13, r11, r7, r5, r2] [r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111122 :
    visit data seed go4 [r23, r29, r31, r37] [r13, r11, r7, r5, r2] [r19, r17, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121112 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r5, r2] [r13, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121120 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211210 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r7, r5, r2] [r11, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211211 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r7, r5, r2] [r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1211212 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r7, r5, r2] [r17, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121122 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r13, r11, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121210 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121211 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r5, r2] [r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121212 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r5, r2] [r13, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r5, r2] [r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case121221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r5, r2] [r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212220 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122210 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r5, r2] [r13, r11, r7, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122211 :
    visit data seed go4 [r23, r29, r31, r37] [r19, r17, r5, r2] [r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122212 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r5, r2] [r19, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1212222 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r5, r2] [r17, r13, r11, r7, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12200 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r5, r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r7.col)) (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12201 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12202 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122110 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122111 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r7, r2] [r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122112 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r2] [r13, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122120 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221210 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221211 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r7, r2] [r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1221212 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r7, r2] [r17, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r2] [r13, r11, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122210 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222110 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r2] [r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222111 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r11, r2] [r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222112 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r2] [r17, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122212 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r2] [r13, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222210 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r17.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222110 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r19.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122221110 :
    visit data seed go4 [r29, r31, r37] [r19, r17, r13, r2] [r11, r7, r5, r3] (Nat.land startSet (Nat.xor seed.all r23.col)) = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122221111 :
    visit data seed go4 [r29, r31, r37] [r23, r19, r17, r13, r2] [r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122221112 :
    visit data seed go4 [r29, r31, r37] [r19, r17, r13, r2] [r23, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12222112 :
    visit data seed go4 [r23, r29, r31, r37] [r17, r13, r2] [r19, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222212 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r2] [r17, r11, r7, r5, r3] startSet = true := by decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r2] [r13, r11, r7, r5, r3] startSet = true := by decide +kernel

theorem case101 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case1010 case1011 case1012

theorem case102 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case1020 case1021 case1022

theorem case10 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := 
  branch case100 case101 case102

theorem case1101 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11010 case11011 case11012

theorem case11022 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case110220 case110221 case110222

theorem case1102 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case11020 case11021 case11022

theorem case110 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1100 case1101 case1102

theorem case1110 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case11100 case11101 case11102

theorem case1111 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r5, r3, r2] [] startSet = true := 
  branch case11110 case11111 case11112

theorem case11121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r5, r3, r2] [r7] startSet = true := 
  branch case111210 case111211 case111212

theorem case1112221 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r5, r3, r2] [r13, r11, r7] startSet = true := 
  branch case11122210 case11122211 case11122212

theorem case111222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r13, r11, r7] startSet = true := 
  branch case1112220 case1112221 case1112222

theorem case11122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r11, r7] startSet = true := 
  branch case111220 case111221 case111222

theorem case1112 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r7] startSet = true := 
  branch case11120 case11121 case11122

theorem case111 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [] startSet = true := 
  branch case1110 case1111 case1112

theorem case1120 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case11200 case11201 case11202

theorem case112112 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r7, r3, r2] [r13, r5] startSet = true := 
  branch case1121120 case1121121 case1121122

theorem case11211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r3, r2] [r5] startSet = true := 
  branch case112110 case112111 case112112

theorem case112122 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r13, r11, r5] startSet = true := 
  branch case1121220 case1121221 case1121222

theorem case11212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r11, r5] startSet = true := 
  branch case112120 case112121 case112122

theorem case1121 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r5] startSet = true := 
  branch case11210 case11211 case11212

theorem case112211 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r3, r2] [r7, r5] startSet = true := 
  branch case1122110 case1122111 case1122112

theorem case112212 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r13, r7, r5] startSet = true := 
  branch case1122120 case1122121 case1122122

theorem case11221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r7, r5] startSet = true := 
  branch case112210 case112211 case112212

theorem case112221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r3, r2] [r11, r7, r5] startSet = true := 
  branch case1122210 case1122211 case1122212

theorem case11222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7, r5] startSet = true := 
  branch case112220 case112221 case112222

theorem case1122 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7, r5] startSet = true := 
  branch case11220 case11221 case11222

theorem case112 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r5] startSet = true := 
  branch case1120 case1121 case1122

theorem case11 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [] startSet = true := 
  branch case110 case111 case112

theorem case1201 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12010 case12011 case12012

theorem case1202 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case12020 case12021 case12022

theorem case120 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := 
  branch case1200 case1201 case1202

theorem case1210 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12100 case12101 case12102

theorem case1211112 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r13, r11, r7, r5, r2] [r17, r3] startSet = true := 
  branch case12111120 case12111121 case12111122

theorem case121111 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r7, r5, r2] [r3] startSet = true := 
  branch case1211110 case1211111 case1211112

theorem case12111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r5, r2] [r3] startSet = true := 
  branch case121110 case121111 case121112

theorem case121121 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r7, r5, r2] [r11, r3] startSet = true := 
  branch case1211210 case1211211 case1211212

theorem case12112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r11, r3] startSet = true := 
  branch case121120 case121121 case121122

theorem case1211 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r3] startSet = true := 
  branch case12110 case12111 case12112

theorem case12121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r5, r2] [r7, r3] startSet = true := 
  branch case121210 case121211 case121212

theorem case1212221 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r5, r2] [r13, r11, r7, r3] startSet = true := 
  branch case12122210 case12122211 case12122212

theorem case121222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r5, r2] [r13, r11, r7, r3] startSet = true := 
  branch case1212220 case1212221 case1212222

theorem case12122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r11, r7, r3] startSet = true := 
  branch case121220 case121221 case121222

theorem case1212 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r7, r3] startSet = true := 
  branch case12120 case12121 case12122

theorem case121 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r3] startSet = true := 
  branch case1210 case1211 case1212

theorem case1220 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := 
  branch case12200 case12201 case12202

theorem case12211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r2] [r5, r3] startSet = true := 
  branch case122110 case122111 case122112

theorem case122121 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r7, r2] [r11, r5, r3] startSet = true := 
  branch case1221210 case1221211 case1221212

theorem case12212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r11, r5, r3] startSet = true := 
  branch case122120 case122121 case122122

theorem case1221 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r5, r3] startSet = true := 
  branch case12210 case12211 case12212

theorem case122211 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r11, r2] [r7, r5, r3] startSet = true := 
  branch case1222110 case1222111 case1222112

theorem case12221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r2] [r7, r5, r3] startSet = true := 
  branch case122210 case122211 case122212

theorem case12222111 :
    visit data seed go4 [r23, r29, r31, r37] [r19, r17, r13, r2] [r11, r7, r5, r3] startSet = true := 
  branch case122221110 case122221111 case122221112

theorem case1222211 :
    visit data seed go4 [r19, r23, r29, r31, r37] [r17, r13, r2] [r11, r7, r5, r3] startSet = true := 
  branch case12222110 case12222111 case12222112

theorem case122221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r2] [r11, r7, r5, r3] startSet = true := 
  branch case1222210 case1222211 case1222212

theorem case12222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r2] [r11, r7, r5, r3] startSet = true := 
  branch case122220 case122221 case122222

theorem case1222 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r5, r3] startSet = true := 
  branch case12220 case12221 case12222

theorem case122 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5, r3] startSet = true := 
  branch case1220 case1221 case1222

theorem case12 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] startSet = true := 
  branch case120 case121 case122

theorem case1 :
    visit data seed go4 [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] startSet = true := 
  branch case10 case11 case12

end TwelveNeg

namespace TwelveNeg
open LiftGrid12m

theorem excluded {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 38)
    (hy : y ∈ Nat.smoothNumbers 38) (ht : 2 ∣ x) :
    ¬ x ≡ y + data.gap [MOD data.base] := by
  apply universal (s := seed) (go := go4) (rs := odds)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime_list prepared verified case1 hx hy ht

end TwelveNeg

theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  refine ⟨TwelveNeg.data.base,by decide +kernel,by decide +kernel,?_⟩
  intro x hx y hy _ _ ht h
  exact TwelveNeg.excluded hy hx ht (LiftGrid12m.reverse_gap (D := 186323681) (by decide +kernel) h)
