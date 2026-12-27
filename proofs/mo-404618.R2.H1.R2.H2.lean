-- Credit: @longvvy
import OMAReductions.R_mo_404618_R2_H1_R2

open OMA.S_mo_404618 Function

namespace Travelling

-- Rows have width w. A northward move adds v to the address.
-- Permitting a shear of one column keeps long diagonal paths compact.
structure Grid where
  v : ℕ
  w : ℕ
  h : ℕ
  X : ℤ
  Y : ℤ

def Grid.ok (g : Grid) := 1 ≤ g.v ∧ g.v ≤ g.w+1 ∧ g.w ≤ g.v+1 ∧ 10 ≤ g.w ∧ 10 ≤ g.h

def Grid.row (g : Grid) (z : Cell) := g.Y + z.2
def Grid.col (g : Grid) (z : Cell) := g.X + z.1 + ((g.v:ℤ)-g.w)*z.2
def Grid.addr (g : Grid) (z : Cell) := g.X + g.w*g.Y + z.1 + g.v*z.2
def Grid.idx (g : Grid) (z : Cell) := (g.addr z).toNat
def Grid.fits (g : Grid) (z : Cell) (m : ℤ) :=
  m ≤ g.row z ∧ g.row z + m < g.h ∧ m ≤ g.col z ∧ g.col z + m < g.w

def Grid.holds (g : Grid) (S : Finset Cell) (b : ℕ) :=
  (∀ z ∈ S, g.fits z 4) ∧
  ∀ z, g.fits z 0 → (z ∈ S ↔ b.testBit (g.idx z) = true)

def low (k : ℕ) := (1 <<< k) - 1

lemma low_bit (k i : ℕ) : (low k).testBit i = decide (i < k) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def rows (w d h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => d ||| (t <<< w)) h

lemma rows_bit (w d h j i : ℕ) (hd : ∀ a ≥ w, d.testBit a = false)
    (hj : j < h) (hi : i < w) :
    (rows w d h).testBit (w*j+i) = d.testBit i := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    change (d ||| (rows w d h <<< w)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [Nat.not_le.mpr hi]
    | succ j =>
      rw [Nat.mul_succ, hd _ (by omega), decide_eq_true (by omega : w*j+w+i ≥ w),
        show w*j+w+i-w = w*j+i by omega, ih j (by omega)]
      simp

def Grid.safe (g : Grid) :=
  rows g.w ((low (g.w-8)) <<< 4) (g.h-8) <<< (g.w*4)

variable {g : Grid}

lemma split_addr (g : Grid) (z : Cell) : g.addr z = g.w*g.row z + g.col z := by
  unfold Grid.addr Grid.row Grid.col
  ring

lemma index_eq {z : Cell} (hz : g.fits z 0) :
    g.idx z = g.w*(g.row z).toNat + (g.col z).toNat ∧ (g.idx z:ℤ) = g.addr z := by
  have e : ((g.w*(g.row z).toNat + (g.col z).toNat : ℕ) : ℤ) = g.addr z := by
    rw [split_addr, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hz.1,
      Int.toNat_of_nonneg hz.2.2.1]
  unfold Grid.idx
  omega

lemma unique_idx {p q : Cell} (hp : g.fits p 0) (hq : g.fits q 0)
    (h : g.idx p = g.idx q) : p = q := by
  have he := (index_eq hp).1.symm.trans (h.trans (index_eq hq).1)
  have hw := hp.2.2.1
  have cp : (g.col p).toNat < g.w := by have := hp.2.2.2; omega
  have cq : (g.col q).toNat < g.w := by have := hq.2.2.2; omega
  have er := congrArg (fun n => n / g.w) he
  simp only [Nat.add_comm (g.w * _), Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
    Nat.div_eq_of_lt cp, Nat.div_eq_of_lt cq] at er
  have ep := (index_eq hp).2
  have eq := (index_eq hq).2
  have rp := hp.1
  have rq := hq.1
  unfold Grid.row at er rp rq
  have ey : p.2 = q.2 := by omega
  unfold Grid.addr at ep eq
  rw [ey] at ep
  exact Prod.ext (by omega) ey

lemma relax {z : Cell} (h : g.fits z 4) : g.fits z 0 := by
  unfold Grid.fits at *
  omega

lemma safe_sound (hg : g.ok) {z : Cell} (hz : g.fits z 0)
    (h : g.safe.testBit (g.idx z) = true) : g.fits z 4 := by
  have hw := hg.2.2.2.1
  have hh := hg.2.2.2.2
  rw [Grid.safe, (index_eq hz).1, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  let i := (g.col z).toNat
  let j := (g.row z).toNat
  have hi : i < g.w := by unfold i; have := hz.2.2.2; omega
  have hj : 4 ≤ j := by
    by_contra! H
    have := Nat.mul_le_mul_left g.w (show j+1 ≤ 4 by omega)
    rw [Nat.mul_succ] at this
    change g.w*4 ≤ g.w*j+i ∧ _ at h
    omega
  have hd : ∀ a ≥ g.w, (low (g.w-8) <<< 4).testBit a = false := by
    intro a ha
    rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (by omega : ¬ a-4 < g.w-8)]
    simp
  have r := h.2
  change (rows _ _ _).testBit (g.w*j+i-g.w*4) = true at r
  rw [show g.w*j+i-g.w*4 = g.w*(j-4)+i by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left g.w hj; omega] at r
  have jt : j-4 < g.h-8 := by
    by_contra! hn
    have aux : ∀ n k, n ≤ k → (rows g.w (low (g.w-8) <<< 4) n).testBit (g.w*k+i) = false := by
      intro n
      induction n with
      | zero => intro k _; exact Nat.zero_testBit _
      | succ n ih =>
        rintro (_|k) hk
        · omega
        change (_ ||| (rows _ _ n <<< g.w)).testBit _ = false
        rw [Nat.testBit_or, Nat.mul_succ, hd _ (by omega), Nat.testBit_shiftLeft,
          show g.w*k+g.w+i-g.w = g.w*k+i by omega, ih _ (by omega)]
        simp
    rw [aux _ _ hn] at r
    contradiction
  rw [rows_bit _ _ _ _ _ hd jt hi, Nat.testBit_shiftLeft, low_bit] at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  unfold i j at *
  unfold Grid.fits at *
  omega

lemma inside_move (hg : g.ok) {p d : Cell} (hp : g.fits p 4)
    (hx : d.1.natAbs ≤ 2) (hy : d.2.natAbs ≤ 2) : g.fits (p+d) 0 := by
  have dxy : ((g.v:ℤ)-g.w)*d.2 = 0 ∨ ((g.v:ℤ)-g.w)*d.2 = d.2 ∨
      ((g.v:ℤ)-g.w)*d.2 = -d.2 := by
    unfold Grid.ok at hg
    rcases (show (g.v:ℤ)-g.w = 0 ∨ (g.v:ℤ)-g.w = 1 ∨ (g.v:ℤ)-g.w = -1 by omega)
      with e | e | e <;> simp [e]
  simp only [Grid.fits, Grid.row, Grid.col, Prod.fst_add, Prod.snd_add, mul_add] at hp ⊢
  omega

lemma toggle_sound {S : Finset Cell} {b : ℕ} (hb : g.holds S b)
    {p : Cell} (hp : g.fits p 4) :
    g.holds (toggle S p) (b ^^^ (1 <<< g.idx p)) := by
  constructor
  · intro z hz
    rw [OMA.R_mo_404618_R2.toggle_mem] at hz
    split at hz
    · subst z; exact hp
    · exact hb.1 z hz
  · intro z hz
    rw [OMA.R_mo_404618_R2.toggle_mem, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = z
    · subst z; simp [hb.2 p (relax hp)]
    · have hn : g.idx p ≠ g.idx z := fun e => h (unique_idx (relax hp) hz e)
      simp [h, hn, hb.2 z hz]

end Travelling

namespace Travelling

abbrev Cont := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def face (c u : ℕ) : Cell :=
  if c = 0 then (0, if u = 0 then 1 else -1)
  else (if u = 0 then 1 else -1, 0)

def pose (g : Grid) (a : Ant) (c x u : ℕ) :=
  g.fits a.position 0 ∧ g.idx a.position = x ∧ a.direction = face c u ∧ u ≤ 1

def state (g : Grid) (s : Configuration) (c b x y u v : ℕ) :=
  g.holds s.black b ∧ pose g s.first c x u ∧ pose g s.second c y v

def sign (b i u c : ℕ) := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b i))
def shift (x t u : ℕ) := Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) u)
def stride (g : Grid) (c : ℕ) := if c = 0 then 1 else g.v

lemma bit_val (b i : ℕ) : 1 &&& (b >>> i) = if b.testBit i then 1 else 0 := by
  have h : (b >>> i).testBit 0 = b.testBit i := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.one_and_eq_mod_two, ← h, Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma legal_eq (a e x y : ℕ) :
    Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 = true ↔
      a.testBit x = true ∧ e.testBit y = true := by
  rw [Nat.beq_eq]
  change (1 &&& (a >>> x) &&& (e >>> y)) = 1 ↔ _
  rw [bit_val]
  cases a.testBit x <;> simp only [Bool.false_eq_true, if_false, if_true,
    Nat.zero_and, bit_val] <;> cases e.testBit y <;> decide

variable {g : Grid} {s : Configuration} {S : Finset Cell} {c b x y u v : ℕ}

lemma advance (hg : g.ok) (hc : c ≤ 1) (hb : g.holds S b)
    {a : Ant} (ha : pose g a c x u) (hs : g.safe.testBit x = true)
    (i t : ℕ) (he : t.testBit i = b.testBit x) :
    pose g (moveAnt S a) (1-c) (shift x (stride g c) (sign t i u c)) (sign t i u c) := by
  obtain ⟨ha,rfl,hd,hu⟩ := ha
  have hp := safe_sound hg ha hs
  have e := hb.2 _ ha
  let d := sign t i u c
  have rot : moveAnt S a = ⟨a.position + face (1-c) d, face (1-c) d⟩ ∧ d ≤ 1 := by
    have ed : d = (u ^^^ c ^^^ (if b.testBit (g.idx a.position) then 1 else 0)) := by
      change u ^^^ c ^^^ (1 &&& (t >>> i)) = _
      rw [bit_val, he]
    rw [ed]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      cases he' : b.testBit (g.idx a.position) <;>
      simp [moveAnt, hd, e, he', face, Prod.ext_iff]
  rw [rot.1]
  have hmove : g.fits (a.position + face (1-c) d) 0 := by
    apply inside_move hg hp <;> unfold face <;> split_ifs <;> decide
  refine ⟨hmove, ?_, rfl, rot.2⟩
  change g.idx (a.position + face (1-c) d) = shift _ _ d
  have h₁ := (index_eq hmove).2
  have h₂ := (index_eq ha).2
  have hd' := rot.2
  change _ = (_ + stride g c - (stride g c + stride g c)*d)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    rcases (show d = 0 ∨ d = 1 by omega) with h|h <;>
    simp [h, stride, face, Grid.addr, mul_add] at h₁ h₂ ⊢ <;> omega

lemma actual (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (hx : g.safe.testBit x = true) (hy : g.safe.testBit y = true)
    (t i j : ℕ) (hi : t.testBit i = b.testBit x) (hj : t.testBit j = b.testBit y) :
    let m := sign t i u c
    let n := sign t j v c
    state g (step s) (1-c) (b ^^^ ((1 <<< x) ^^^ (1 <<< y)))
      (shift x (stride g c) m) (shift y (stride g c) n) m n := by
  refine ⟨?_, advance hg hc h.1 h.2.1 hx i t hi, advance hg hc h.1 h.2.2 hy j t hj⟩
  rw [← Nat.xor_assoc, ← h.2.1.2.1, ← h.2.2.2.1]
  rw [← h.2.1.2.1] at hx
  rw [← h.2.2.2.1] at hy
  exact toggle_sound (toggle_sound h.1 (safe_sound hg h.2.1.1 hx)) (safe_sound hg h.2.2.1 hy)

def act (a e t c : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let m := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b x))
  let n := Nat.xor (Nat.xor v c) (Nat.land 1 (Nat.shiftRight b y))
  Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 &&
    f (Nat.xor b (Nat.xor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)))
      (Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) m))
      (Nat.sub (Nat.add y t) (Nat.mul (Nat.add t t) n)) m n

lemma act_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v) {f : Cont}
    (ok : act g.safe g.safe (stride g c) c f b x y u v = true) :
    ∃ B X Y U V, state g (step s) (1-c) B X Y U V ∧ f B X Y U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  exact ⟨_,_,_,_,_,actual hg hc h ok.1.1 ok.1.2 b x y rfl rfl,ok.2⟩

end Travelling

namespace Travelling

-- Splice two intervals together. The lower interval has offset l, the
-- upper one offset h. They may be contiguous, in which case l = h.
structure Window where
  l : ℕ
  h : ℕ
  k : ℕ

namespace Window

variable (s : Window)

def load (b : ℕ) :=
  ((b >>> s.l) &&& low s.k) ||| (((b >>> (s.h+s.k)) &&& low s.k) <<< s.k)

def spread (b : ℕ) :=
  ((b &&& low s.k) <<< s.l) ^^^ ((b >>> s.k) <<< (s.h+s.k))

def save (b t : ℕ) := b ^^^ s.spread (s.load b ^^^ t)

def dst (i : ℕ) := (if i < s.k then s.l else s.h) + i

def permit (g : Grid) (o : ℕ) :=
  let f := low (if o = s.h then s.k+s.k else s.k)
  let a := if o = s.l then g.v else max g.v s.k
  (s.load g.safe &&& f) >>> a <<< a

lemma load_bit (b i : ℕ) (hi : i < s.k+s.k) :
    (s.load b).testBit i = b.testBit (s.dst i) := by
  simp only [load, Nat.testBit_or, Nat.testBit_and, low_bit, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, dst]
  split
  · rename_i h
    simp [h, Nat.not_le.mpr h]
  · rename_i h
    simp [h, Nat.le_of_not_lt h, show i-s.k < s.k by omega,
      show s.h+s.k+(i-s.k) = s.h+i by omega]

lemma allowed {g : Grid} {o i : ℕ} (_ho : o = s.l ∨ o = s.h)
    (h : (s.permit g o).testBit i = true) :
    g.v ≤ i ∧ i < s.k+s.k ∧ s.dst i = o+i ∧ g.safe.testBit (o+i) = true := by
  simp only [permit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and,
    low_bit, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.add_sub_of_le h.1] at h
  have a := h.1
  have b := h.2.2
  suffices g.v ≤ i ∧ i < s.k+s.k ∧ s.dst i = o+i by
    rw [load_bit _ _ _ this.2.1, this.2.2] at h
    exact ⟨this.1,this.2.1,this.2.2,h.2.1⟩
  unfold dst
  split_ifs at a b ⊢ <;> omega

lemma spread_bit (hs : s.l ≤ s.h) (v i : ℕ) :
    (s.spread v).testBit (s.dst i) = v.testBit i := by
  simp only [spread, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, low_bit, dst]
  split
  · rename_i hi
    simp [hi, show ¬ s.l+i ≥ s.h+s.k by omega]
  · have hl : s.h+i-s.l ≥ s.k := by omega
    simp [Nat.not_lt.mpr hl, show s.h+i ≥ s.h+s.k by omega,
      show s.k+(s.h+i-(s.h+s.k)) = i by omega]

lemma read (hs : s.l ≤ s.h) (b t i : ℕ) (hi : i < s.k+s.k) :
    (s.save b t).testBit (s.dst i) = t.testBit i := by
  rw [save, Nat.testBit_xor, spread_bit _ hs, Nat.testBit_xor, load_bit _ _ _ hi]
  cases b.testBit (s.dst i) <;> cases t.testBit i <;> decide

lemma spread_xor (b t : ℕ) : s.spread (b ^^^ t) = s.spread b ^^^ s.spread t := by
  unfold spread
  rw [Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib,
    Nat.shiftLeft_xor_distrib, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc ((t &&& low s.k) <<< s.l), Nat.xor_comm ((t &&& low s.k) <<< s.l),
    Nat.xor_assoc]

lemma spread_one (i : ℕ) : s.spread (1 <<< i) = 1 <<< s.dst i := by
  have a : (1 <<< i) &&& low s.k = if i < s.k then (1 <<< i) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j; split <;> simp_all [Nat.one_shiftLeft,low_bit]
    · split <;> simp [Nat.one_shiftLeft,h]
  have b : (1 : ℕ) <<< i >>> s.k = if i < s.k then 0 else 1 <<< (i-s.k) := by
    apply Nat.eq_of_testBit_eq
    intro j
    split
    · simp [Nat.one_shiftLeft,Nat.testBit_shiftRight, show i ≠ s.k+j by omega]
    · simp only [Nat.one_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow,decide_eq_decide]
      omega
  rw [spread, a, b, dst]
  split
  · simp [← Nat.shiftLeft_add, Nat.add_comm i s.l]
  · simp [← Nat.shiftLeft_add, show i-s.k+(s.h+s.k) = s.h+i by omega]

lemma write (b t i j : ℕ) :
    s.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j))) =
    s.save b t ^^^ ((1 <<< s.dst i) ^^^ (1 <<< s.dst j)) := by
  rw [save, ← Nat.xor_assoc, spread_xor, spread_xor _ (1 <<< i), spread_one, spread_one,
    ← Nat.xor_assoc]
  rfl

lemma restore (b : ℕ) : s.save b (s.load b) = b := by
  simp [save, spread]

end Window

end Travelling

namespace Travelling

-- A local address always stands for that address plus a constant
-- offset. The guard tests both that interpretation and the global margin.
def run (v a e n : ℕ) (f : Cont) : Cont :=
  Nat.rec (motive := fun _ => Cont) f
    (fun _ k => act a e 1 0 (act a e v 1 k)) n

def windowAt (r x y : ℕ) :=
  let l := Nat.sub (min x y) r
  let h := max l (Nat.sub (max x y) (Nat.mul 3 r))
  Window.mk l h (Nat.add r r)

def block (g : Grid) (r n : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let s := windowAt r x y
  let a := if x ≤ y then s.l else s.h
  let e := if x ≤ y then s.h else s.l
  run g.v (s.permit g a) (s.permit g e) n
    (fun t i j => f (s.save b t) (a+i) (e+j)) (s.load b) (x-a) (y-e) u v

def travel (g : Grid) (r m : ℕ) (f : Cont) : Cont :=
  Nat.rec (motive := fun _ => Cont) (block g r (m%128/2) f)
    (fun _ k => block g r 64 k) (m/128)

variable {g : Grid} {w : Window} {s : Configuration} {b a e t c i j x y u v : ℕ} {f : Cont}

lemma shift_add (o i d k : ℕ) (hd : d ≤ 1) (hk : k ≤ i) :
    shift (o+i) k d = o + shift i k d := by
  change o+i+k-(k+k)*d = o+(i+k-(k+k)*d)
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> simp <;> omega

lemma local_step (hg : g.ok) (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (hc : c ≤ 1) (h : state g s c (w.save b t) (a+i) (e+j) u v)
    (ok : act (w.permit g a) (w.permit g e) (stride g c) c f t i j u v = true) :
    ∃ T I J U V, state g (step s) (1-c) (w.save b T) (a+I) (e+J) U V ∧ f T I J U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  obtain ⟨ia,ib,ic,id⟩ := w.allowed ha ok.1.1
  obtain ⟨ja,jb,jc,jd⟩ := w.allowed he ok.1.2
  have ri := w.read hw b t i ib
  have rj := w.read hw b t j jb
  rw [ic] at ri
  rw [jc] at rj
  have z := actual hg hc h id jd t i j ri.symm rj.symm
  dsimp only at z
  have hle : stride g c ≤ g.v := by unfold stride; split; exact hg.1; exact le_rfl
  have hi := shift_add a i _ _ z.2.1.2.2.2 (hle.trans ia)
  have hj := shift_add e j _ _ z.2.2.2.2.2 (hle.trans ja)
  rw [hi,hj] at z
  refine ⟨_,_,_,_,_,?_,ok.2⟩
  change state _ _ _ (w.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j)))) _ _ _ _
  rw [Window.write,ic,jc]
  exact z

lemma run_sound (hg : g.ok) (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (h : state g s 0 (w.save b t) (a+i) (e+j) u v)
    (n : ℕ) (ok : run g.v (w.permit g a) (w.permit g e) n f t i j u v = true) :
    ∃ T I J U V, state g (step^[2*n] s) 0 (w.save b T) (a+I) (e+J) U V ∧ f T I J U V = true := by
  induction n generalizing t i j u v s with
  | zero => exact ⟨_,_,_,_,_,h,ok⟩
  | succ n ih =>
    let k := run g.v (w.permit g a) (w.permit g e) n f
    change act _ _ 1 0 (act (w.permit g a) (w.permit g e) g.v 1 k) _ _ _ _ _ = true at ok
    obtain ⟨_,_,_,_,_,h₁,e₁⟩ := local_step hg hw ha he (by decide : 0 ≤ 1) h ok
    obtain ⟨_,_,_,_,_,h₂,e₂⟩ := local_step hg hw ha he (by decide : 1 ≤ 1) h₁ e₁
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih h₂ e₂

lemma block_sound (hg : g.ok) (h : state g s 0 b x y u v)
    (r n : ℕ) (ok : block g r n f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2*n] s) 0 B X Y U V ∧ f B X Y U V = true := by
  let z := windowAt r x y
  let l := if x ≤ y then z.l else z.h
  let k := if x ≤ y then z.h else z.l
  have hl : l = z.l ∨ l = z.h := by unfold l; split <;> simp
  have hk : k = z.l ∨ k = z.h := by unfold k; split <;> simp
  have hw : z.l ≤ z.h := le_max_left _ _
  have bounds : l ≤ x ∧ k ≤ y := by
    simp only [l,k,z,windowAt,Nat.sub_eq,Nat.mul_eq]
    split <;> omega
  have start : state g s 0 (z.save b (z.load b)) (l+(x-l)) (k+(y-k)) u v := by
    rwa [Window.restore, Nat.add_sub_of_le bounds.1,Nat.add_sub_of_le bounds.2]
  obtain ⟨T,I,J,U,V,p,q⟩ := run_sound hg hw hl hk start n
    (f := fun t i j => f (z.save b t) (l+i) (k+j)) ok
  exact ⟨_,_,_,_,_,p,q⟩

lemma travel_sound (hg : g.ok) (h : state g s 0 b x y u v)
    (r m : ℕ) (ok : travel g r m f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2*(m/2)] s) 0 B X Y U V ∧ f B X Y U V = true := by
  unfold travel at ok
  rw [show 2*(m/2) = 2*(m%128/2)+128*(m/128) by omega]
  generalize m/128 = n at ok ⊢
  induction n generalizing s b x y u v with
  | zero => simpa using block_sound hg h r (m%128/2) ok
  | succ n ih =>
    let k := Nat.rec (motive := fun _ => Cont) (block g r (m%128/2) f)
      (fun _ t => block g r 64 t) n
    obtain ⟨_,_,_,_,_,h',ok'⟩ := block_sound hg h r 64 (f := k) ok
    rw [Nat.mul_succ, ← Nat.add_assoc, iterate_add_apply]
    exact ih h' ok'

end Travelling

namespace Travelling

-- Before the two visited sets intersect, both ants follow translates
-- of one walk. W is a certificate of the addresses read on this walk.
structure Seed where
  v : ℕ
  n : ℕ
  W : ℕ
  B : ℕ
  z : ℕ
  u : ℕ

def base (v : ℕ) := 32 + v*32

abbrev Solo := ℕ → ℕ → ℕ → Bool

def single (a : Seed) (t c : ℕ) (f : Solo) : Solo := fun b x u =>
  let m := sign b x u c
  Nat.beq (Nat.land 1 (Nat.shiftRight a.W x)) 1 && Nat.ble a.v x &&
    f (b ^^^ (1 <<< x)) (shift x t m) m

lemma marked (w i : ℕ) :
    Nat.beq (Nat.land 1 (Nat.shiftRight w i)) 1 = true ↔ w.testBit i = true := by
  rw [Nat.beq_eq]
  change 1 &&& (w >>> i) = 1 ↔ _
  rw [bit_val]
  cases w.testBit i <;> decide

def walk (a : Seed) (n : ℕ) : Solo :=
  Nat.rec (motive := fun _ => Solo)
    (fun b x u => decide (b = a.B ∧ x = a.z ∧ u = a.u))
    (fun _ f => single a 1 0 (single a a.v 1 f)) n

def Seed.check (a : Seed) := walk a a.n 0 (base a.v) 0

def both (l r b : ℕ) := (b <<< l) ^^^ (b <<< r)

abbrev apart (g : Grid) (a : Seed) (l r : ℕ) :=
  a.v = g.v ∧ ((a.W <<< l) &&& (a.W <<< r)) = 0 ∧
  ((a.W <<< l) &&& g.safe) = (a.W <<< l) ∧ ((a.W <<< r) &&& g.safe) = (a.W <<< r)

def sub (b w : ℕ) := ∀ i, b.testBit i = true → w.testBit i = true

variable {g : Grid} {a : Seed} {l r b i u c : ℕ} {s : Configuration}

lemma copy_bit (l r w b i : ℕ) (hw : w.testBit i = true) (hb : sub b w)
    (hd : ((w <<< l) &&& (w <<< r)) = 0)
    (hs : ((w <<< l) &&& g.safe) = (w <<< l)) :
    g.safe.testBit (l+i) = true ∧ (both l r b).testBit (l+i) = b.testBit i := by
  have z := congrArg (fun d : ℕ => d.testBit (l+i)) hd
  have y := congrArg (fun d : ℕ => d.testBit (l+i)) hs
  have wi : (w <<< l).testBit (l+i) = true := by simp [Nat.testBit_shiftLeft, hw]
  simp only [Nat.testBit_and,wi,Bool.true_and,Nat.zero_testBit] at z y
  have hz : (b <<< r).testBit (l+i) = false := by
    rw [Nat.testBit_shiftLeft] at z ⊢
    cases h : b.testBit (l+i-r)
    · simp
    · rwa [hb _ h] at z
  rw [both,Nat.testBit_xor,hz]
  simp [y, Nat.testBit_shiftLeft]

lemma one_copy (hg : g.ok) (ha : apart g a l r)
    (hc : c ≤ 1) (h : state g s c (both l r b) (l+i) (r+i) u u)
    (hb : sub b a.W) (hw : a.W.testBit i = true) (hi : a.v ≤ i) :
    let m := sign b i u c
    let j := shift i (stride g c) m
    state g (step s) (1-c) (both l r (b ^^^ (1 <<< i))) (l+j) (r+j) m m ∧
      sub (b ^^^ (1 <<< i)) a.W := by
  obtain ⟨hv,hd,hl,hr⟩ := ha
  obtain ⟨el,bl⟩ := copy_bit l r _ _ _ hw hb hd hl
  obtain ⟨er,br⟩ := copy_bit r l _ _ _ hw hb ((Nat.and_comm _ _).trans hd) hr
  rw [both,Nat.xor_comm, ← both] at br
  have z := actual hg hc h el er b i i bl.symm br.symm
  dsimp only at z
  have ht : stride g c ≤ i := by
    unfold stride; have := hg.1; split <;> omega
  rw [shift_add l i _ _ z.2.1.2.2.2 ht, shift_add r i _ _ z.2.2.2.2.2 ht] at z
  constructor
  · have e : both l r (b ^^^ (1 <<< i)) = both l r b ^^^ ((1 <<< (l+i)) ^^^ (1 <<< (r+i))) := by
      unfold both
      rw [Nat.shiftLeft_xor_distrib,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add,
        ← Nat.shiftLeft_add, Nat.add_comm i l,Nat.add_comm i r]
      simp only [Nat.xor_assoc]
      rw [← Nat.xor_assoc (1 <<< (l+i)),Nat.xor_comm (1 <<< (l+i)),Nat.xor_assoc]
    rw [e]
    exact z
  · intro k hk
    by_cases hki : i = k
    · exact hki ▸ hw
    · apply hb
      simpa [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,hki] using hk

lemma walk_sound (hg : g.ok) (ha : apart g a l r)
    (h : state g s 0 (both l r b) (l+i) (r+i) u u) (hb : sub b a.W)
    (n : ℕ) (ok : walk a n b i u = true) :
    state g (step^[2*n] s) 0 (both l r a.B) (l+a.z) (r+a.z) a.u a.u := by
  induction n generalizing s b i u with
  | zero =>
    change decide (b = a.B ∧ i = a.z ∧ u = a.u) = true at ok
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact h
  | succ n ih =>
    change single a 1 0 (single a a.v 1 (walk a n)) b i u = true at ok
    simp only [single,Bool.and_eq_true,marked,Nat.ble_eq] at ok
    obtain ⟨⟨hi,hj⟩,⟨hk,hm⟩,hn⟩ := ok
    obtain ⟨h₁,b₁⟩ := one_copy hg ha (by decide : 0 ≤ 1) h hb hi hj
    obtain ⟨h₂,b₂⟩ := one_copy hg ha (by decide : 1 ≤ 1) h₁ b₁ hk hm
    rw [show stride g (1-0) = a.v from ha.1.symm] at h₂
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih h₂ b₂ hn

end Travelling

namespace Travelling

abbrev front (d p z : Cell) :=
  d.1*p.1 ≤ d.1*z.1 ∧ d.2*p.2 ≤ d.2*z.2

def agrees (s t : Configuration) (d p : Cell) :=
  (∀ z ∈ s.black, front d p z → z+d ∈ t.black) ∧
  (∀ z ∈ t.black, front d p (z-d) → z-d ∈ s.black)

abbrev speed (d : Cell) := d.1.natAbs = 2 ∧ d.2.natAbs = 2

-- Align both boards with a common margin to avoid negative shifts.
-- The horizontal part of the cut depends on the row in a sheared grid.
def diff (g : Grid) (b t : ℕ) (d : Cell) :=
  (b <<< (2*g.v+2)) ^^^
    (t <<< ((2*g.v+2:ℤ) - (d.1 + g.v*d.2)).toNat)

def line (g : Grid) (D : ℕ) (d p : Cell) (j : ℕ) : Bool :=
  let y := (j:ℤ)-g.Y
  let k := g.X + p.1 + ((g.v:ℤ)-g.w)*y
  let b := (D >>> (2*g.v+2+g.w*j)) &&& low g.w
  if d.2*p.2 ≤ d.2*y then
    if 0 < d.1 then decide (b >>> k.toNat = 0)
    else decide (b &&& low (k+1).toNat = 0)
  else true

def every (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun j k => f j && k) n

lemma every_spec {n : ℕ} {f : ℕ → Bool} (h : every n f = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact h.1
    · exact ih h.2 j lt

def compareAt (g : Grid) (b t : ℕ) (d p : Cell) :=
  every g.h (line g (diff g b t d) d p)

variable {g : Grid} {s t : Configuration} {b f : ℕ} {d p z : Cell}

lemma row_clear {B : ℕ} {k : ℤ} {i : ℕ} (hd : speed d) (hf : d.1*k ≤ d.1*(i:ℤ))
    (h : (if 0 < d.1 then decide (B >>> k.toNat = 0)
        else decide (B &&& low (k+1).toNat = 0)) = true) : B.testBit i = false := by
  have dx : d.1 = 2 ∨ d.1 = -2 := by have := hd.1; omega
  split at h
  · have hh : k.toNat ≤ i := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit (i-k.toNat)) (of_decide_eq_true h)
    rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hh, Nat.zero_testBit] at a
  · have hh : i < (k+1).toNat := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit i) (of_decide_eq_true h)
    rwa [Nat.testBit_and,low_bit,decide_eq_true hh,Bool.and_true,Nat.zero_testBit] at a

lemma same_bit (hd : speed d) (ok : compareAt g b f d p = true)
    (hz : g.fits z 0) (hz' : g.fits (z+d) 0) (hf : front d p z) :
    b.testBit (g.idx z) = f.testBit (g.idx (z+d)) := by
  have hi : (g.col z).toNat < g.w := by have := hz.2.2.2; have := hz.2.2.1; omega
  have hj : (g.row z).toNat < g.h := by have := hz.1; have := hz.2.1; omega
  have hl := every_spec ok _ hj
  dsimp only [line] at hl
  rw [show ((g.row z).toNat:ℤ)-g.Y = z.2 by
        rw [Int.toNat_of_nonneg hz.1,Grid.row]; omega, if_pos hf.2] at hl
  have hc : d.1*(g.X+p.1+((g.v:ℤ)-g.w)*z.2) ≤ d.1*((g.col z).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hz.2.2.1,Grid.col]
    linarith only [hf.1]
  have h := row_clear hd hc hl
  rw [Nat.testBit_and,low_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight,
    Nat.add_assoc (2*g.v+2),← (index_eq hz).1,diff,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft] at h
  have delta : (g.idx (z+d):ℤ) = g.idx z + (d.1 + g.v*d.2) := by
    rw [(index_eq hz').2,(index_eq hz).2]
    simp only [Grid.addr,Prod.fst_add,Prod.snd_add]
    ring
  have dx := hd.1
  have dy := hd.2
  have hp : d.1 + g.v*d.2 ≤ (2*g.v+2:ℤ) := by
    rcases (show d.2 = 2 ∨ d.2 = -2 by omega) with e|e <;> rw [e] <;> omega
  let a := ((2*g.v+2:ℤ)-(d.1+g.v*d.2)).toNat
  have eq : 2*g.v+2+g.idx z = a + g.idx (z+d) := by unfold a; omega
  rw [decide_eq_true (by omega : 2*g.v+2+g.idx z ≥ 2*g.v+2), Bool.true_and,
    Nat.add_sub_cancel_left,eq,decide_eq_true (by omega : a+g.idx (z+d) ≥ a),
    Bool.true_and,Nat.add_sub_cancel_left] at h
  cases e : b.testBit (g.idx z) <;> cases e' : f.testBit (g.idx (z+d)) <;> simp [e,e'] at h <;> rfl

lemma agree_sound (hg : g.ok) (hs : g.holds s.black b) (ht : g.holds t.black f)
    (hd : speed d) (h : compareAt g b f d p = true) : agrees s t d p := by
  constructor
  · intro z hz hf
    have a := relax (hs.1 z hz)
    have e := inside_move hg (hs.1 z hz) hd.1.le hd.2.le
    exact (ht.2 _ e).2 ((same_bit hd h a e hf).symm.trans ((hs.2 z a).1 hz))
  · intro z hz hf
    have e := ht.1 z hz
    have a : g.fits (z-d) 0 := by
      rw [sub_eq_add_neg]
      apply inside_move hg e <;> simp [hd.1,hd.2]
    have u : g.fits (z-d+d) 0 := by simpa using relax e
    apply (hs.2 _ a).2
    rw [same_bit hd h a u hf, sub_add_cancel]
    exact (ht.2 _ (relax e)).1 hz

end Travelling

namespace Travelling

def decode (g : Grid) (i : ℕ) : Cell :=
  let y := (i / g.w : ℕ) - (g.Y:ℤ)
  ((i % g.w : ℕ) - g.X - ((g.v:ℤ)-g.w)*y,y)

def ant (g : Grid) (c i u : ℕ) : Ant := ⟨decode g i,face c u⟩

variable {g : Grid} {s : Configuration} {c b x y u v : ℕ}

lemma pose_eq {a : Ant} (h : pose g a c x u) : ant g c x u = a := by
  obtain ⟨ha,rfl,hd,_⟩ := h
  have hi : (g.col a.position).toNat < g.w := by
    have := ha.2.2.1; have := ha.2.2.2; omega
  have q := (index_eq ha).1
  rw [Nat.add_comm] at q
  have z : decode g (g.idx a.position) = a.position := by
    dsimp only [decode]
    rw [q,Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
      Nat.div_eq_of_lt hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,zero_add,
      Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg ha.2.2.1,Grid.col,Grid.row]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [ant,z,← hd]

structure Cut where
  a : Cell
  b : Cell
  p : Cell
  q : Cell

abbrev Cut.ok (d : Cut) :=
  d.p.1.natAbs ≤ 1215 ∧ d.p.2.natAbs ≤ 1215 ∧ d.q.1.natAbs ≤ 1215 ∧ d.q.2.natAbs ≤ 1215 ∧
  speed d.a ∧ speed d.b ∧
  (d.a = d.b ∨ (d.a.1 = -d.b.1 ∧ d.a.1*d.q.1 < d.a.1*d.p.1) ∨
    (d.a.2 = -d.b.2 ∧ d.a.2*d.q.2 < d.a.2*d.p.2))

abbrev EndTest := ℕ → Cont

def follow (g : Grid) (d : Cut) (f : EndTest) (n : ℕ) : EndTest :=
  Nat.rec (motive := fun _ => EndTest) f (fun _ k c b x y u v =>
    decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
    act g.safe g.safe (stride g c) c (k (1-c)) b x y u v) n

def stays (d : Cut) (s : Configuration) (n : ℕ) :=
  ∀ i : ℕ, i < n → front d.a d.p (step^[i] s).first.position ∧
    front d.b d.q (step^[i] s).second.position

lemma follow_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (d : Cut) (f : EndTest) (n : ℕ) (ok : follow g d f n c b x y u v = true) :
    stays d s n ∧ ∃ C B X Y U V, state g (step^[n] s) C B X Y U V ∧ f C B X Y U V = true := by
  induction n generalizing s c b x y u v with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,_,_,_,_,_,_,h,ok⟩
  | succ n ih =>
    change (decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
      act g.safe g.safe (stride g c) c (follow g d f n (1-c)) b x y u v) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := act_sound hg hc h ok.2
    obtain ⟨hs,he⟩ := ih (by omega : 1-c ≤ 1) h₁ h₂
    rw [iterate_succ_apply]
    refine ⟨?_,he⟩
    intro i hi
    cases i with
    | zero =>
      change front _ _ s.first.position ∧ front _ _ s.second.position
      rw [← pose_eq h.2.1, ← pose_eq h.2.2]
      exact ok.1
    | succ i => rw [iterate_succ_apply]; exact hs i (by omega)

def moved (a : Ant) (d : Cell) : Ant := ⟨a.position+d,a.direction⟩

def close (g : Grid) (d : Cut) : EndTest := fun c b x y u v =>
  follow g d (fun C B X Y U V =>
    decide (ant g C X U = moved (ant g c x u) d.a ∧
      ant g C Y V = moved (ant g c y v) d.b) &&
    compareAt g b B d.a d.p && compareAt g b B d.b d.q) 104 c b x y u v

def success (s : Configuration) (d : Cut) :=
  let t := step^[104] s
  stays d s 104 ∧ t.first = moved s.first d.a ∧ t.second = moved s.second d.b ∧
  agrees s t d.a d.p ∧ agrees s t d.b d.q

lemma close_sound (hg : g.ok) (h : state g s c b x y u v)
    (hc : c ≤ 1) (d : Cut) (hd : d.ok) (ok : close g d c b x y u v = true) :
    success s d := by
  unfold close at ok
  obtain ⟨hs,_,_,_,_,_,_,ht,e⟩ := follow_sound hg hc h d _ 104 ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, pose_eq ht.2.1, pose_eq ht.2.2,
    pose_eq h.2.1, pose_eq h.2.2] at e
  exact ⟨hs,e.1.1.1,e.1.1.2,agree_sound hg h.1 ht.1 hd.2.2.2.2.1 e.1.2,
    agree_sound hg h.1 ht.1 hd.2.2.2.2.2.1 e.2⟩

def point (i : ℕ) : Cell := ((2*(i/45)+1:ℕ), (2*(i%45):ℕ) - (44:ℤ))

structure Trial where
  i : ℕ
  g : Grid
  l : ℕ
  r : ℕ
  radius : ℕ
  m : ℕ
  d : Cut

def tailTest (g : Grid) (d : Cut) (m : ℕ) : Cont :=
  if m%2 = 0 then close g d 0 else act g.safe g.safe 1 0 (close g d 1)

def startOK (a : Seed) (t : Trial) : Prop :=
  let z := point t.i
  t.g.ok ∧ t.g.fits (0,0) 0 ∧ t.g.fits z 0 ∧
    t.g.idx (0,0) = t.l+base a.v ∧ t.g.idx z = t.r+base a.v ∧
    apart t.g a t.l t.r ∧ 2*a.n+t.m ≤ 72904 ∧ t.d.ok

def solved (z : Cell) :=
  ∃ N : ℕ, N ≤ 72904 ∧ ∃ d : Cut, d.ok ∧ success (step^[N] (initial (0,0) z)) d

lemma tail_sound (hg : g.ok) (h : state g s 0 b x y u v) (d : Cut) (hd : d.ok)
    (m : ℕ) (ok : tailTest g d m b x y u v = true) : success (step^[m%2] s) d := by
  unfold tailTest at ok
  split at ok
  · rename_i he
    rw [he]
    exact close_sound hg h (by decide) d hd ok
  · rw [show m%2 = 1 by omega]
    obtain ⟨_,_,_,_,_,h',e⟩ := act_sound hg (by decide : 0 ≤ 1) h ok
    exact close_sound hg h' (by decide) d hd e

def covers (bits : ℕ) := ∀ i, bits.testBit i = true → solved (point i)

-- Checkpoints split the longest runs across separate kernel reductions.
-- The complete board and both poses must match at each boundary.
structure Snapshot where
  b : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

def Snapshot.atState (z : Snapshot) (g : Grid) (s : Configuration) :=
  state g s 0 z.b z.x z.y z.u z.v

def Snapshot.check (z : Snapshot) : Cont := fun b x y u v =>
  decide (b = z.b ∧ x = z.x ∧ y = z.y ∧ u = z.u ∧ v = z.v)

def Snapshot.go (z : Snapshot) (t : Trial) (n : ℕ) (f : Cont) :=
  travel t.g t.radius n f z.b z.x z.y z.u z.v

def initialSnap (a : Seed) (t : Trial) : Snapshot :=
  ⟨both t.l t.r a.B,t.l+a.z,t.r+a.z,a.u,a.u⟩

def origin (t : Trial) := initial (0,0) (point t.i)

lemma begin_walk (a : Seed) (t : Trial) (ha : a.check = true) (ok : startOK a t) :
    (initialSnap a t).atState t.g (step^[2*a.n] (origin t)) := by
  obtain ⟨hg,h₁,h₂,e₁,e₂,ap,_⟩ := ok
  have start : state t.g (origin t) 0 (both t.l t.r 0)
      (t.l+base a.v) (t.r+base a.v) 0 0 := by
    refine ⟨?_,⟨h₁,e₁,rfl,by decide⟩,⟨h₂,e₂,rfl,by decide⟩⟩
    simp [Grid.holds,origin,initial,both]
  exact walk_sound hg ap start (by simp [sub]) a.n ha

lemma link {t : Trial} {z : Snapshot} {n j : ℕ} (w : Snapshot)
    (hg : t.g.ok) (h : z.atState t.g (step^[j] (origin t)))
    (ok : z.go t (2*n) w.check = true) :
    w.atState t.g (step^[2*n+j] (origin t)) := by
  obtain ⟨B,X,Y,U,V,p,q⟩ := travel_sound hg h t.radius (2*n) (f := w.check) ok
  simp only [Snapshot.check,decide_eq_true_eq] at q
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := q
  rw [iterate_add_apply]
  simpa only [Snapshot.atState,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using p

def ready (a : Seed) (t : Trial) : Bool :=
  letI : Decidable (startOK a t) := by
    unfold startOK Grid.ok Grid.fits
    infer_instance
  decide (startOK a t)

lemma ready_sound {a : Seed} {t : Trial} (h : ready a t = true) : startOK a t := by
  simpa only [ready,decide_eq_true_eq] using h

lemma finish {a : Seed} {t : Trial} {z : Snapshot} {j : ℕ}
    (m : ℕ) (h : startOK a t) (hz : z.atState t.g (step^[j] (origin t)))
    (he : m+j = 2*a.n+t.m)
    (ok : z.go t m (tailTest t.g t.d m) = true) : covers (1 <<< t.i) := by
  intro i hi
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hi
  subst i
  obtain ⟨hg,_,_,_,_,_,bnd,hd⟩ := h
  obtain ⟨_,_,_,_,_,p,q⟩ := travel_sound hg hz t.radius m (f := tailTest t.g t.d m) ok
  refine ⟨_,bnd,t.d,hd,?_⟩
  rw [← he,show m+j = m%2+(2*(m/2)+j) by omega,iterate_add_apply,iterate_add_apply]
  exact tail_sound hg p t.d hd m q

lemma leaf (a : Seed) (t : Trial) (ha : a.check = true)
    (ok : (ready a t &&
      (initialSnap a t).go t t.m (tailTest t.g t.d t.m)) = true) : covers (1 <<< t.i) := by
  rw [Bool.and_eq_true] at ok
  have h := ready_sound ok.1
  exact finish t.m h (begin_walk a t ha h) (Nat.add_comm _ _) ok.2


lemma two (a : Seed) (t : Trial) (w : Snapshot) (n m : ℕ)
    (ha : a.check = true) (hr : ready a t = true)
    (h₁ : (initialSnap a t).go t (2*n) w.check = true)
    (h₂ : w.go t m (tailTest t.g t.d m) = true)
    (he : m+2*n = t.m) : covers (1 <<< t.i) := by
  have h := ready_sound hr
  have p := link w h.1 (begin_walk a t ha h) h₁
  exact finish m h p (by omega) h₂

lemma three (a : Seed) (t : Trial) (w z : Snapshot) (n m : ℕ)
    (ha : a.check = true) (hr : ready a t = true)
    (h₁ : (initialSnap a t).go t (2*n) w.check = true)
    (h₂ : w.go t (2*n) z.check = true)
    (h₃ : z.go t m (tailTest t.g t.d m) = true)
    (he : m+4*n = t.m) : covers (1 <<< t.i) := by
  have h := ready_sound hr
  have p := link w h.1 (begin_walk a t ha h) h₁
  have q := link z h.1 p h₂
  exact finish m h q (by omega) h₃

lemma join {m n : ℕ} (hm : covers m) (hn : covers n) : covers (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

end Travelling

namespace Travelling

-- Most significant block first, 2048 bits apiece.
def pieces (xs : List ℕ) := xs.foldl (fun b i => Nat.lor (Nat.shiftLeft b 2048) i) 0

def s160_0 : Seed := ⟨160, 0,
  0x0,
  0x0, 5152, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_0_ok : s160_0.check = true := by decide +kernel

def s160_2560 : Seed := ⟨160, 1280,
  (pieces [0x18000000000000000000000000000000000000033c0c3000000000000000000000000000000000077ffe78000000000000000000000000000000000ffffffc000000000000000000000000000000000ffffffc000000000000000000000000000000000ffffff0000000000000000000000000000000000ffffff0000000000000000000000000000000000fffffec000000000000000000000000000000000ffffffe000000000000000000000000000000,
    0x7ffffff0000000000000000000000000000000007ffffff000000000000000000000000000000000ffffffe000000000000000000000000000000000ffffffc000000000000000000000000000000000ffffff8000000000000000000000000000000000ffffff00000000000000000000000000000000007fffff00000000000000000000000000000000003fffff80000000000000000000000000000000001fffff80000000000000000000000000000000001fb7ff80000000000000000000000000000000003fc7ff80000000000000000000000000000000003fc3cf00000000000000000000000000000000001f818600000000000000000000000,
    0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0x18000000000000000000000000000000000000033c0c300000000000000000000000000000000006580e48000000000000000000000000000000000b57f41c0000000000000000000000000000000008b430340000000000000000000000000000000008696a800000000000000000000000000000000008076630000000000000000000000000000000000806a26c0000000000000000000000000000000009a4f57a000000000000000000000000000000,
    0x4005f8f0000000000000000000000000000000004d83d9f00000000000000000000000000000000086c0d8200000000000000000000000000000000087332bc00000000000000000000000000000000089211b80000000000000000000000000000000009acb3700000000000000000000000000000000004a40f500000000000000000000000000000000003ac6f880000000000000000000000000000000001010fe800000000000000000000000000000000012340980000000000000000000000000000000003cc71280000000000000000000000000000000003b424f000000000000000000000000000000000010818600000000000000000000000,
    0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 6112, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_2560_ok : s160_2560.check = true := by decide +kernel

def s160_4992 : Seed := ⟨160, 2496,
  (pieces [0xcc00300000000000000000000000000000000001ddfff80000000000000000000000000000000003fffffb0000000000000000000000000000000003ffffef8000000000000000000000000000000001ffffffc000000000000000000000000000000000ffffffc000000000000000000000000000000000ffffff0000000000000000000000000000000000ffffff0000000000000000000000000000000000fffffec000000000000000000000000000000000ffffffe000000000000000000000000000000,
    0x3fffffff000000000000000000000000000000003fffffff000000000000000000000000000000001ffffffe000000000000000000000000000000000ffffffc000000000000000000000000000000000ffffffc000000000000000000000000000000001ffffffe000000000000000000000000000000003ffffffe000000000000000000000000000000003ffffff8000000000000000000000000000000001ffffffc000000000000000000000000000000001ffffffc000000000000000000000000000000001ffffffc000000000000000000000000000000001ffffffe000000000000000000000000000000001ffffffe0000000000000000000000,
    0x7fffffdc000000000000000000000000000000007fffff18000000000000000000000000000000007fffff00000000000000000000000000000000007ffff800000000000000000000000000000000003fff000000000000000000000000000000000000199e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xcc0030000000000000000000000000000000000199ffc80000000000000000000000000000000002cd831300000000000000000000000000000000024b8302800000000000000000000000000000000159434bc0000000000000000000000000000000006052774000000000000000000000000000000000444b440000000000000000000000000000000000412a7f0000000000000000000000000000000000410956c000000000000000000000000000000000586a6ba000000000000000000000000000000,
    0x2cb83c8f0000000000000000000000000000000039bde19f000000000000000000000000000000001227a0b2000000000000000000000000000000000448756c000000000000000000000000000000000306887400000000000000000000000000000000125ac31e000000000000000000000000000000003b62b0c200000000000000000000000000000000325040900000000000000000000000000000000011055a5c000000000000000000000000000000001588c724000000000000000000000000000000000e7182a400000000000000000000000000000000096299f2000000000000000000000000000000000a28f1ba0000000000000000000000,
    0x52343e4c0000000000000000000000000000000071aa33180000000000000000000000000000000041a489000000000000000000000000000000000040198800000000000000000000000000000000002661000000000000000000000000000000000000199e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 3874, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_4992_ok : s160_4992.check = true := by decide +kernel

def s160_6656 : Seed := ⟨160, 3328,
  (pieces [0xcc033c0000000000000000000000000000000001ddfffe0000000000000000000000000000000003ffffff3300000000000000000000000000000003fffffff780000000000000000000000000000001ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000000ffffffff80000000000000000000000000000000ffffffff00000000000000000000000000000000fffffffe00000000000000000000000000000000fffffffc00000000000000000000000000000,
    0x3fffffffc00000000000000000000000000000003fffffffe00000000000000000000000000000001fffffffe00000000000000000000000000000007fffffffc0000000000000000000000000000000efffffffc0000000000000000000000000000000ffffffffe00000000000000000000000000000007fffffffe0000000000000000000000000000001ffffffffe0000000000000000000000000000003ffffffffe0000000000000000000000000000007dfffffffc0000000000000000000000000000007ffffffff80000000000000000000000000000003fffffffe00000000000000000000000000000003fffffffe0000000000000000000000,
    0x3ffffffdc00000000000000000000000000000003ffffff1800000000000000000000000000000003ffffff0000000000000000000000000000000003fffffc0000000000000000000000000000000003fffffc0000000000000000000000000000000001fffff80000000000000000000000000000000001ff71f00000000000000000000000000000000003ff61800000000000000000000000000000000003ff00000000000000000000000000000000000001f800000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xcc033c000000000000000000000000000000000199042e0000000000000000000000000000000002cefc4d33000000000000000000000000000000024f01e4e4800000000000000000000000000000016642d7f1c000000000000000000000000000000074544837c0000000000000000000000000000000244c9eb0800000000000000000000000000000002d20e807000000000000000000000000000000002104f222000000000000000000000000000000003869908c00000000000000000000000000000,
    0x2ab812b84000000000000000000000000000000035bdf3bae00000000000000000000000000000000a27913fe000000000000000000000000000000054486e00c0000000000000000000000000000000a30686e5c0000000000000000000000000000000825ac1ed200000000000000000000000000000004f62b51720000000000000000000000000000001c65045ad2000000000000000000000000000000261055f49200000000000000000000000000000045588c690400000000000000000000000000000047e71826080000000000000000000000000000002ef629998000000000000000000000000000000024928f1ba0000000000000000000000,
    0x299343e4c000000000000000000000000000000024faa9f180000000000000000000000000000000261a479000000000000000000000000000000000230193c000000000000000000000000000000000238cf14000000000000000000000000000000000142618800000000000000000000000000000000010b30f00000000000000000000000000000000003876180000000000000000000000000000000000381000000000000000000000000000000000000010800000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 7070, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_6656_ok : s160_6656.check = true := by decide +kernel

def s160_7936 : Seed := ⟨160, 3968,
  (pieces [0xc0000000000000000000000000000000000007f,
    0xfe000000000000000000000000000000000000ffff000000000000000000000000000000000061ffff000000000000000000000000000000000ce1fffe000000000000000000000000000000001ffffffd800000000000000000000000000000003fffffffb00000000000000000000000000000003ffffffff80000000000000000000000000000001ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000001ffffffffe0000000000000000000000000000003ffffffffe0000000000000000000000000000007ffffffffc0000000000000000000000000000,
    0x7ffffffff80000000000000000000000000000003fffffffe00000000000000000000000000000001ffffffff00000000000000000000000000000007ffffffff8000000000000000000000000000000effffffff8000000000000000000000000000000ffffffffe00000000000000000000000000000007fffffffec000000000000000000000000000001fffffffffe000000000000000000000000000003ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007fffffffffe000000000000000000000000000003fffffffe73000000000000000000000000000003fffffffe6000000000000000000000,
    0x3ffffffdc00000000000000000000000000000003ffffff1800000000000000000000000000000003ffffff0000000000000000000000000000000003fffffc0000000000000000000000000000000003fffffc0000000000000000000000000000000001fffff80000000000000000000000000000000001ff71f00000000000000000000000000000000003ff61800000000000000000000000000000000003ff00000000000000000000000000000000000001f800000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xc0000000000000000000000000000000000007f,
    0xf200000000000000000000000000000000000080010000000000000000000000000000000000610105000000000000000000000000000000000cc10dee000000000000000000000000000000001c60d735800000000000000000000000000000002af0795f3000000000000000000000000000000022fff6cfe80000000000000000000000000000001be42db5bc00000000000000000000000000000008454476ec0000000000000000000000000000000744c8d81400000000000000000000000000000019d20c85b200000000000000000000000000000025d04e5a3a00000000000000000000000000000041869be8ac0000000000000000000000000000,
    0x44381368380000000000000000000000000000002f3df2a1a0000000000000000000000000000000054611b69000000000000000000000000000000051ef2f9f38000000000000000000000000000000a13c07f588000000000000000000000000000000832747dd400000000000000000000000000000004d23f4f74c000000000000000000000000000001c770fd6d5200000000000000000000000000000261655049c10000000000000000000000000000045648f691710000000000000000000000000000047ff182613c000000000000000000000000000002ef629998330000000000000000000000000000024928f1ba6000000000000000000000,
    0x299343e4c000000000000000000000000000000024faa9f180000000000000000000000000000000261a479000000000000000000000000000000000230193c000000000000000000000000000000000238cf14000000000000000000000000000000000142618800000000000000000000000000000000010b30f00000000000000000000000000000000003876180000000000000000000000000000000000381000000000000000000000000000000000000010800000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 4496, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_7936_ok : s160_7936.check = true := by decide +kernel

def s160_8960 : Seed := ⟨160, 4480,
  (pieces [0xc0000000000000000000000000000000000007f,
    0xfe000000000000000000000000000000000000ffff000000000000000000000000000000000061ffff000000000000000000000000000000000ce1fffe000000000000000000000000000000001ffffffd800000000000000000000000000000003fffffffb00000000000000000000000000000003ffffffff80000000000000000000000000000001ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000001ffffffffe0000000000000000000000000000003ffffffffe0000000000000000000000000000007ffffffffc0000000000000000000000000000,
    0x7ffffffff80000000000000000000000000000003fffffffe00000000000000000000000000000001ffffffff00000000000000000000000000000007ffffffff8000000000000000000000000000000effffffff8000000000000000000000000000000ffffffffe00000000000000000000000000000007fffffffec000000000000000000000000000001fffffffffe000000000000000000000000000003ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xc0000000000000000000000000000000000007f,
    0xf200000000000000000000000000000000000080010000000000000000000000000000000000610105000000000000000000000000000000000cc10dee000000000000000000000000000000001c60d735800000000000000000000000000000002af0795f3000000000000000000000000000000022fff6cfe80000000000000000000000000000001be42db5bc00000000000000000000000000000008454476ec0000000000000000000000000000000744c8d81400000000000000000000000000000019d20c9db200000000000000000000000000000025d04e363a00000000000000000000000000000041869bd4ac0000000000000000000000000000,
    0x443813a4380000000000000000000000000000002f3df335a0000000000000000000000000000000054606ae9000000000000000000000000000000051ef018b38000000000000000000000000000000a13cbff9880000000000000000000000000000008327fccf400000000000000000000000000000004d23bb634c000000000000000000000000000001c770ad6fd2000000000000000000000000000002616507d7c10000000000000000000000000000045648a6fb410000000000000000000000000000047ff1be5e21000000000000000000000000000002ef6278918d0000000000000000000000000000024928458cbe00000000000000000000,
    0x299356c2acc00000000000000000000000000000279abfd0900000000000000000000000000000002648d8089000000000000000000000000000000022c66409200000000000000000000000000000000ce19808c000000000000000000000000000000025be1e680000000000000000000000000000000049b30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f210000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 3252, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_8960_ok : s160_8960.check = true := by decide +kernel

def s160_9600 : Seed := ⟨160, 4800,
  (pieces [0xcfff000000000000000000000000000000000001dfffe00000000000000000000000000000000003ffffe00000000000000000000000000000000003fff,
    0xfe0000000000000000000000000000000000ffffff0000000000000000000000000000000000ffffff000000000000000000000000000000000cfffffe000000000000000000000000000000001ffffffd800000000000000000000000000000003fffffffb00000000000000000000000000000003ffffffff80000000000000000000000000000001ffffffffc0000000000000000000000000000006ffffffffc000000000000000000000000000000effffffffc000000000000000000000000000001fffffffffe000000000000000000000000000001fffffffffe000000000000000000000000000000fffffffffc0000000000000000000000000000,
    0x37ffffffff8000000000000000000000000000007ffffffffe000000000000000000000000000000f9ffffffff000000000000000000000000000000ffffffffff8000000000000000000000000000007effffffff8000000000000000000000000000007ffffffffe000000000000000000000000000000fffffffffec00000000000000000000000000000ffffffffffe000000000000000000000000000007ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xcfff0000000000000000000000000000000000019003e00000000000000000000000000000000002c003200000000000000000000000000000000002120,
    0xe000000000000000000000000000000000080e0090000000000000000000000000000000000e6c105000000000000000000000000000000000cd28dee000000000000000000000000000000001c705735800000000000000000000000000000002ae2795f3000000000000000000000000000000022ebf6cfe80000000000000000000000000000001bbe2db5bc00000000000000000000000000000068794476ec000000000000000000000000000000c160c8d81400000000000000000000000000000166e20c9db20000000000000000000000000000011ec84e363a00000000000000000000000000000082769bd4ac0000000000000000000000000000,
    0x325b813a4380000000000000000000000000000046f3df335a0000000000000000000000000000008854606ae9000000000000000000000000000000811ef018b38000000000000000000000000000004213cbff9880000000000000000000000000000064327fccf4000000000000000000000000000000bcd23bb634c000000000000000000000000000008c770ad6fd2000000000000000000000000000004616507d7c10000000000000000000000000000049648a6fb410000000000000000000000000000063ff1be5e210000000000000000000000000000006f6278918d0000000000000000000000000000014928458cbe00000000000000000000,
    0x199356c2acc00000000000000000000000000000179abfd0900000000000000000000000000000001648d808900000000000000000000000000000001ec66409200000000000000000000000000000003a219808c00000000000000000000000000000003dde1e68000000000000000000000000000000004ad30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f2d0000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 8346, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_9600_ok : s160_9600.check = true := by decide +kernel

def s160_9984 : Seed := ⟨160, 4992,
  (pieces [0xcfff300000000000000000000000000000000001dffff80000000000000000000000000000000003fffffc0000000000000000000000000000000003fff,
    0xffc000000000000000000000000000000000ffffffcc00000000000000000000000000000000ffffffff8000000000000000000000000000000cffffffff8000000000000000000000000000001ffffffdff8000000000000000000000000000003fffffffffc000000000000000000000000000003fffffffffe000000000000000000000000000001fffffffffe000000000000000000000000000006fffffffff800000000000000000000000000000efffffffff800000000000000000000000000001ffffffffff000000000000000000000000000001ffffffffff000000000000000000000000000000ffffffffff8000000000000000000000000000,
    0x37fffffffff800000000000000000000000000007ffffffffe700000000000000000000000000000f9ffffffff600000000000000000000000000000ffffffffff8000000000000000000000000000007effffffff8000000000000000000000000000007ffffffffe000000000000000000000000000000fffffffffec00000000000000000000000000000ffffffffffe000000000000000000000000000007ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xcfff3000000000000000000000000000000000019003c80000000000000000000000000000000002c0031c0000000000000000000000000000000002120,
    0x9400000000000000000000000000000000080e00acc00000000000000000000000000000000e6c1044b8000000000000000000000000000000cd28dece50000000000000000000000000000001c705734dd0000000000000000000000000000002ae2795f1040000000000000000000000000000022ebf6cf46e000000000000000000000000000001bbe2db56ba00000000000000000000000000000687944768a000000000000000000000000000000c160c8d80180000000000000000000000000000166e20c9daa0000000000000000000000000000011ec84e363600000000000000000000000000000082769bd4a78000000000000000000000000000,
    0x325b813a4368000000000000000000000000000046f3df335a3000000000000000000000000000008854606ae9600000000000000000000000000000811ef018b38000000000000000000000000000004213cbff9880000000000000000000000000000064327fccf4000000000000000000000000000000bcd23bb634c000000000000000000000000000008c770ad6fd2000000000000000000000000000004616507d7c10000000000000000000000000000049648a6fb410000000000000000000000000000063ff1be5e210000000000000000000000000000006f6278918d0000000000000000000000000000014928458cbe00000000000000000000,
    0x199356c2acc00000000000000000000000000000179abfd0900000000000000000000000000000001648d808900000000000000000000000000000001ec66409200000000000000000000000000000003a219808c00000000000000000000000000000003dde1e68000000000000000000000000000000004ad30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f2d0000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 6416, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_9984_ok : s160_9984.check = true := by decide +kernel

def s160_10112 : Seed := ⟨160, 5056,
  (pieces [0xcfff300000000000000000000000000000000001dffff80000000000000000000000000000000003fffffc0000000000000000000000000000000003fff,
    0xffc000000000000000000000000000000000ffffffcc00000000000000000000000000000000ffffffff8000000000000000000000000000000cffffffff8000000000000000000000000000001ffffffdff8000000000000000000000000000003fffffffffc000000000000000000000000000003fffffffffe000000000000000000000000000001fffffffffe000000000000000000000000000006fffffffff800000000000000000000000000000efffffffffc00000000000000000000000000001ffffffffffe00000000000000000000000000001fffffffffff00000000000000000000000000000fffffffffff800000000000000000000000000,
    0x37fffffffffd80000000000000000000000000007ffffffffe7e0000000000000000000000000000f9ffffffff7e0000000000000000000000000000ffffffffffbc00000000000000000000000000007effffffff9800000000000000000000000000007ffffffffe000000000000000000000000000000fffffffffec00000000000000000000000000000ffffffffffe000000000000000000000000000007ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xcfff3000000000000000000000000000000000019003c80000000000000000000000000000000002c0031c0000000000000000000000000000000002120,
    0x9400000000000000000000000000000000080e00acc00000000000000000000000000000000e6c1044b8000000000000000000000000000000cd28dece50000000000000000000000000000001c705734dd0000000000000000000000000000002ae2795f1040000000000000000000000000000022ebf6cf46e000000000000000000000000000001bbe2db56ba00000000000000000000000000000687944768a000000000000000000000000000000c160c8d80240000000000000000000000000000166e20c9da8e000000000000000000000000000011ec84e363390000000000000000000000000000082769bd4a2f800000000000000000000000000,
    0x325b813a4355800000000000000000000000000046f3df335a1e00000000000000000000000000008854606ae95a0000000000000000000000000000811ef018b3bc00000000000000000000000000004213cbff9898000000000000000000000000000064327fccf4000000000000000000000000000000bcd23bb634c000000000000000000000000000008c770ad6fd2000000000000000000000000000004616507d7c10000000000000000000000000000049648a6fb410000000000000000000000000000063ff1be5e210000000000000000000000000000006f6278918d0000000000000000000000000000014928458cbe00000000000000000000,
    0x199356c2acc00000000000000000000000000000179abfd0900000000000000000000000000000001648d808900000000000000000000000000000001ec66409200000000000000000000000000000003a219808c00000000000000000000000000000003dde1e68000000000000000000000000000000004ad30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f2d0000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 6092, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_10112_ok : s160_10112.check = true := by decide +kernel

def s160_10176 : Seed := ⟨160, 5088,
  (pieces [0xcfff300000000000000000000000000000000001dffff80000000000000000000000000000000003fffffc0000000000000000000000000000000003fff,
    0xffc000000000000000000000000000000000ffffffcc00000000000000000000000000000000ffffffff8000000000000000000000000000000cffffffff8000000000000000000000000000001ffffffdff8000000000000000000000000000003fffffffffc000000000000000000000000000003fffffffffe000000000000000000000000000001fffffffffe000000000000000000000000000006fffffffff800000000000000000000000000000efffffffffc00000000000000000000000000001ffffffffffe00000000000000000000000000001fffffffffff00000000000000000000000000000fffffffffff800000000000000000000000000,
    0x37ffffffffff80000000000000000000000000007ffffffffe7f0000000000000000000000000000f9ffffffff7f0000000000000000000000000000ffffffffffbf80000000000000000000000000007effffffff9f80000000000000000000000000007ffffffffe0f0000000000000000000000000000fffffffffec60000000000000000000000000000ffffffffffe000000000000000000000000000007ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xcfff3000000000000000000000000000000000019003c80000000000000000000000000000000002c0031c0000000000000000000000000000000002120,
    0x9400000000000000000000000000000000080e00acc00000000000000000000000000000000e6c1044b8000000000000000000000000000000cd28dece50000000000000000000000000000001c705734dd0000000000000000000000000000002ae2795f1040000000000000000000000000000022ebf6cf46e000000000000000000000000000001bbe2db56ba00000000000000000000000000000687944768a000000000000000000000000000000c160c8d80240000000000000000000000000000166e20c9da8e000000000000000000000000000011ec84e363390000000000000000000000000000082769bd4a2f800000000000000000000000000,
    0x325b813a4353800000000000000000000000000046f3df335a1100000000000000000000000000008854606ae9590000000000000000000000000000811ef018b3b480000000000000000000000000004213cbff9896800000000000000000000000000064327fccf40f0000000000000000000000000000bcd23bb634c600000000000000000000000000008c770ad6fd2000000000000000000000000000004616507d7c10000000000000000000000000000049648a6fb410000000000000000000000000000063ff1be5e210000000000000000000000000000006f6278918d0000000000000000000000000000014928458cbe00000000000000000000,
    0x199356c2acc00000000000000000000000000000179abfd0900000000000000000000000000000001648d808900000000000000000000000000000001ec66409200000000000000000000000000000003a219808c00000000000000000000000000000003dde1e68000000000000000000000000000000004ad30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f2d0000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 5774, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_10176_ok : s160_10176.check = true := by decide +kernel

def s304_2560 : Seed := ⟨304, 1280,
  (pieces [0x18000000000000000000000000000000000000000000000000000000000000000000000000033c0c3000000000000000000000000000000000000000000000000000000000000000000000077ffe78000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000,
    0xfffffec000000000000000000000000000000000000000000000000000000000000000000000ffffffe0000000000000000000000000000000000000000000000000000000000000000000007ffffff0000000000000000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000,
    0xffffff00000000000000000000000000000000000000000000000000000000000000000000007fffff00000000000000000000000000000000000000000000000000000000000000000000003fffff80000000000000000000000000000000000000000000000000000000000000000000001fffff80000000000000000000000000000000000000000000000000000000000000000000001fb7ff80000000000000000000000000000000000000000000000000000000000000000000003fc7ff80000000000000000000000000000000000000000000000000000000000000000000003fc3cf00000000000,
    0x1f818600000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0]),
  (pieces [0x18000000000000000000000000000000000000000000000000000000000000000000000000033c0c300000000000000000000000000000000000000000000000000000000000000000000006580e48000000000000000000000000000000000000000000000000000000000000000000000b57f41c0000000000000000000000000000000000000000000000000000000000000000000008b430340000000000000000000000000000000000000000000000000000000000000000000008696a80000000000000000000000000000000000000000000000000000000000000000000000807663000000000000000000000000000000000000000000000000000,
    0x806a26c0000000000000000000000000000000000000000000000000000000000000000000009a4f57a0000000000000000000000000000000000000000000000000000000000000000000004005f8f0000000000000000000000000000000000000000000000000000000000000000000004d83d9f00000000000000000000000000000000000000000000000000000000000000000000086c0d8200000000000000000000000000000000000000000000000000000000000000000000087332bc00000000000000000000000000000000000000000000000000000000000000000000089211b8000000000000000000000000000000,
    0x9acb3700000000000000000000000000000000000000000000000000000000000000000000004a40f500000000000000000000000000000000000000000000000000000000000000000000003ac6f880000000000000000000000000000000000000000000000000000000000000000000001010fe800000000000000000000000000000000000000000000000000000000000000000000012340980000000000000000000000000000000000000000000000000000000000000000000003cc71280000000000000000000000000000000000000000000000000000000000000000000003b424f00000000000,
    0x10818600000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0]), 11584, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_2560_ok : s304_2560.check = true := by decide +kernel

def s304_4992 : Seed := ⟨304, 2496,
  (pieces [0xcc00300000000000000000000000000000000000000000000000000000000000000000000001d,
    0xdfff80000000000000000000000000000000000000000000000000000000000000000000003fffffb0000000000000000000000000000000000000000000000000000000000000000000003ffffef8000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000,
    0xfffffec000000000000000000000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000000000000000000000001ffffffe000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000,
    0x1ffffffe000000000000000000000000000000000000000000000000000000000000000000003ffffffe000000000000000000000000000000000000000000000000000000000000000000003ffffff8000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000000000000000000000000000000000000000000000000000000000000000001ffffffe0000000000,
    0x1ffffffe000000000000000000000000000000000000000000000000000000000000000000007fffffdc000000000000000000000000000000000000000000000000000000000000000000007fffff18000000000000000000000000000000000000000000000000000000000000000000007fffff00000000000000000000000000000000000000000000000000000000000000000000007ffff800000000000000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000000000000000,
    0x199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]),
  (pieces [0xcc003000000000000000000000000000000000000000000000000000000000000000000000019,
    0x9ffc80000000000000000000000000000000000000000000000000000000000000000000002cd831300000000000000000000000000000000000000000000000000000000000000000000024b8302800000000000000000000000000000000000000000000000000000000000000000000159434bc0000000000000000000000000000000000000000000000000000000000000000000006052774000000000000000000000000000000000000000000000000000000000000000000000444b440000000000000000000000000000000000000000000000000000000000000000000000412a7f000000000000000000000000000000000000000000000000000,
    0x410956c000000000000000000000000000000000000000000000000000000000000000000000586a6ba000000000000000000000000000000000000000000000000000000000000000000002cb83c8f0000000000000000000000000000000000000000000000000000000000000000000039bde19f000000000000000000000000000000000000000000000000000000000000000000001227a0b2000000000000000000000000000000000000000000000000000000000000000000000448756c0000000000000000000000000000000000000000000000000000000000000000000003068874000000000000000000000000000000,
    0x125ac31e000000000000000000000000000000000000000000000000000000000000000000003b62b0c200000000000000000000000000000000000000000000000000000000000000000000325040900000000000000000000000000000000000000000000000000000000000000000000011055a5c000000000000000000000000000000000000000000000000000000000000000000001588c724000000000000000000000000000000000000000000000000000000000000000000000e7182a400000000000000000000000000000000000000000000000000000000000000000000096299f20000000000,
    0xa28f1ba0000000000000000000000000000000000000000000000000000000000000000000052343e4c0000000000000000000000000000000000000000000000000000000000000000000071aa33180000000000000000000000000000000000000000000000000000000000000000000041a4890000000000000000000000000000000000000000000000000000000000000000000000401988000000000000000000000000000000000000000000000000000000000000000000000026610000000000000000000000000000000000000000000000000000000000000000000000,
    0x199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]), 7330, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_4992_ok : s304_4992.check = true := by decide +kernel

def s304_6656 : Seed := ⟨304, 3328,
  (pieces [0xcc033c0000000000000000000000000000000000000000000000000000000000000000000001d,
    0xdfffe0000000000000000000000000000000000000000000000000000000000000000000003ffffff3300000000000000000000000000000000000000000000000000000000000000000003fffffff780000000000000000000000000000000000000000000000000000000000000000001ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffff80000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000,
    0xfffffffe00000000000000000000000000000000000000000000000000000000000000000000fffffffc00000000000000000000000000000000000000000000000000000000000000000003fffffffc00000000000000000000000000000000000000000000000000000000000000000003fffffffe00000000000000000000000000000000000000000000000000000000000000000001fffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffc0000000000000000000000000000000000000000000000000000000000000000000efffffffc00000000000000000000000000000,
    0xffffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffe0000000000000000000000000000000000000000000000000000000000000000001ffffffffe0000000000000000000000000000000000000000000000000000000000000000003ffffffffe0000000000000000000000000000000000000000000000000000000000000000007dfffffffc0000000000000000000000000000000000000000000000000000000000000000007ffffffff80000000000000000000000000000000000000000000000000000000000000000003fffffffe0000000000,
    0x3fffffffe00000000000000000000000000000000000000000000000000000000000000000003ffffffdc00000000000000000000000000000000000000000000000000000000000000000003ffffff1800000000000000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000000000000000003fffffc00000000000000000000000000000000000000000000000000000000000000000000,
    0x1fffff80000000000000000000000000000000000000000000000000000000000000000000001ff71f00000000000000000000000000000000000000000000000000000000000000000000003ff61800000000000000000000000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000000000000000000000000001f800000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]),
  (pieces [0xcc033c00000000000000000000000000000000000000000000000000000000000000000000019,
    0x9042e0000000000000000000000000000000000000000000000000000000000000000000002cefc4d33000000000000000000000000000000000000000000000000000000000000000000024f01e4e4800000000000000000000000000000000000000000000000000000000000000000016642d7f1c000000000000000000000000000000000000000000000000000000000000000000074544837c0000000000000000000000000000000000000000000000000000000000000000000244c9eb0800000000000000000000000000000000000000000000000000000000000000000002d20e8070000000000000000000000000000000000000000000000000,
    0x2104f222000000000000000000000000000000000000000000000000000000000000000000003869908c00000000000000000000000000000000000000000000000000000000000000000002ab812b84000000000000000000000000000000000000000000000000000000000000000000035bdf3bae00000000000000000000000000000000000000000000000000000000000000000000a27913fe000000000000000000000000000000000000000000000000000000000000000000054486e00c0000000000000000000000000000000000000000000000000000000000000000000a30686e5c00000000000000000000000000000,
    0x825ac1ed200000000000000000000000000000000000000000000000000000000000000000004f62b51720000000000000000000000000000000000000000000000000000000000000000001c65045ad2000000000000000000000000000000000000000000000000000000000000000000261055f49200000000000000000000000000000000000000000000000000000000000000000045588c690400000000000000000000000000000000000000000000000000000000000000000047e71826080000000000000000000000000000000000000000000000000000000000000000002ef6299980000000000,
    0x24928f1ba0000000000000000000000000000000000000000000000000000000000000000000299343e4c000000000000000000000000000000000000000000000000000000000000000000024faa9f180000000000000000000000000000000000000000000000000000000000000000000261a479000000000000000000000000000000000000000000000000000000000000000000000230193c000000000000000000000000000000000000000000000000000000000000000000000238cf1400000000000000000000000000000000000000000000000000000000000000000000,
    0x142618800000000000000000000000000000000000000000000000000000000000000000000010b30f00000000000000000000000000000000000000000000000000000000000000000000003876180000000000000000000000000000000000000000000000000000000000000000000000381000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]), 13406, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_6656_ok : s304_6656.check = true := by decide +kernel

def s304_7936 : Seed := ⟨304, 3968,
  (pieces [0xc0000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000061ffff000000000000000000000000000000000000000000000000000000000000000000000ce1fffe000000000000000000000000000000000000000000000000000000000000000000001f,
    0xfffffd800000000000000000000000000000000000000000000000000000000000000000003fffffffb00000000000000000000000000000000000000000000000000000000000000000003ffffffff80000000000000000000000000000000000000000000000000000000000000000001ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000000000000001ffffffffe000000000000000000000000000000000000000000000000,
    0x3ffffffffe0000000000000000000000000000000000000000000000000000000000000000007ffffffffc0000000000000000000000000000000000000000000000000000000000000000007ffffffff80000000000000000000000000000000000000000000000000000000000000000003fffffffe00000000000000000000000000000000000000000000000000000000000000000001ffffffff00000000000000000000000000000000000000000000000000000000000000000007ffffffff8000000000000000000000000000000000000000000000000000000000000000000effffffff80000000000000000000000000000,
    0xffffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffec000000000000000000000000000000000000000000000000000000000000000001fffffffffe000000000000000000000000000000000000000000000000000000000000000003ffffffffff000000000000000000000000000000000000000000000000000000000000000007dfffffffff000000000000000000000000000000000000000000000000000000000000000007fffffffffe000000000000000000000000000000000000000000000000000000000000000003fffffffe7300000000,
    0x3fffffffe60000000000000000000000000000000000000000000000000000000000000000003ffffffdc00000000000000000000000000000000000000000000000000000000000000000003ffffff1800000000000000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000000000000000003fffffc00000000000000000000000000000000000000000000000000000000000000000000,
    0x1fffff80000000000000000000000000000000000000000000000000000000000000000000001ff71f00000000000000000000000000000000000000000000000000000000000000000000003ff61800000000000000000000000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000000000000000000000000001f800000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]),
  (pieces [0xc0000000000000000000000000000000000000000000000000000000000000000000000007ff200000000000000000000000000000000000000000000000000000000000000000000000080010000000000000000000000000000000000000000000000000000000000000000000000610105000000000000000000000000000000000000000000000000000000000000000000000cc10dee000000000000000000000000000000000000000000000000000000000000000000001c,
    0x60d735800000000000000000000000000000000000000000000000000000000000000000002af0795f3000000000000000000000000000000000000000000000000000000000000000000022fff6cfe80000000000000000000000000000000000000000000000000000000000000000001be42db5bc00000000000000000000000000000000000000000000000000000000000000000008454476ec0000000000000000000000000000000000000000000000000000000000000000000744c8d81400000000000000000000000000000000000000000000000000000000000000000019d20c85b2000000000000000000000000000000000000000000000000,
    0x25d04e5a3a00000000000000000000000000000000000000000000000000000000000000000041869be8ac00000000000000000000000000000000000000000000000000000000000000000044381368380000000000000000000000000000000000000000000000000000000000000000002f3df2a1a0000000000000000000000000000000000000000000000000000000000000000000054611b69000000000000000000000000000000000000000000000000000000000000000000051ef2f9f38000000000000000000000000000000000000000000000000000000000000000000a13c07f5880000000000000000000000000000,
    0x832747dd400000000000000000000000000000000000000000000000000000000000000000004d23f4f74c000000000000000000000000000000000000000000000000000000000000000001c770fd6d5200000000000000000000000000000000000000000000000000000000000000000261655049c10000000000000000000000000000000000000000000000000000000000000000045648f691710000000000000000000000000000000000000000000000000000000000000000047ff182613c000000000000000000000000000000000000000000000000000000000000000002ef6299983300000000,
    0x24928f1ba6000000000000000000000000000000000000000000000000000000000000000000299343e4c000000000000000000000000000000000000000000000000000000000000000000024faa9f180000000000000000000000000000000000000000000000000000000000000000000261a479000000000000000000000000000000000000000000000000000000000000000000000230193c000000000000000000000000000000000000000000000000000000000000000000000238cf1400000000000000000000000000000000000000000000000000000000000000000000,
    0x142618800000000000000000000000000000000000000000000000000000000000000000000010b30f00000000000000000000000000000000000000000000000000000000000000000000003876180000000000000000000000000000000000000000000000000000000000000000000000381000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0]), 8528, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_7936_ok : s304_7936.check = true := by decide +kernel

def s304_8960 : Seed := ⟨304, 4480,
  (pieces [0xc0000000000000000000000000000000000000000000000000000000000000000000000007ffe000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000061ffff000000000000000000000000000000000000000000000000000000000000000000000ce1fffe000000000000000000000000000000000000000000000000000000000000000000001f,
    0xfffffd800000000000000000000000000000000000000000000000000000000000000000003fffffffb00000000000000000000000000000000000000000000000000000000000000000003ffffffff80000000000000000000000000000000000000000000000000000000000000000001ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000000000000001ffffffffe000000000000000000000000000000000000000000000000,
    0x3ffffffffe0000000000000000000000000000000000000000000000000000000000000000007ffffffffc0000000000000000000000000000000000000000000000000000000000000000007ffffffff80000000000000000000000000000000000000000000000000000000000000000003fffffffe00000000000000000000000000000000000000000000000000000000000000000001ffffffff00000000000000000000000000000000000000000000000000000000000000000007ffffffff8000000000000000000000000000000000000000000000000000000000000000000effffffff80000000000000000000000000000,
    0xffffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffec000000000000000000000000000000000000000000000000000000000000000001fffffffffe000000000000000000000000000000000000000000000000000000000000000003ffffffffff000000000000000000000000000000000000000000000000000000000000000007dfffffffff000000000000000000000000000000000000000000000000000000000000000007ffffffffff000000000000000000000000000000000000000000000000000000000000000003ffffffffff00000000,
    0x3fffffffffe000000000000000000000000000000000000000000000000000000000000000003fffffffecc000000000000000000000000000000000000000000000000000000000000000003ffffff1f00000000000000000000000000000000000000000000000000000000000000000003ffffff9f00000000000000000000000000000000000000000000000000000000000000000003ffffff9e00000000000000000000000000000000000000000000000000000000000000000003ffffff8c000000000000000000000000000000000000000000000000000000000000000000,
    0x3ffffff8000000000000000000000000000000000000000000000000000000000000000000007ff71f7000000000000000000000000000000000000000000000000000000000000000000000fff6186000000000000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000,
    0x3ffe0000000000000000000000000000000000000000000000000000000000000000000000001e7e0000000000000000000000000000000000000000000000000000000000000000000000000c1c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xc0000000000000000000000000000000000000000000000000000000000000000000000007ff200000000000000000000000000000000000000000000000000000000000000000000000080010000000000000000000000000000000000000000000000000000000000000000000000610105000000000000000000000000000000000000000000000000000000000000000000000cc10dee000000000000000000000000000000000000000000000000000000000000000000001c,
    0x60d735800000000000000000000000000000000000000000000000000000000000000000002af0795f3000000000000000000000000000000000000000000000000000000000000000000022fff6cfe80000000000000000000000000000000000000000000000000000000000000000001be42db5bc00000000000000000000000000000000000000000000000000000000000000000008454476ec0000000000000000000000000000000000000000000000000000000000000000000744c8d81400000000000000000000000000000000000000000000000000000000000000000019d20c9db2000000000000000000000000000000000000000000000000,
    0x25d04e363a00000000000000000000000000000000000000000000000000000000000000000041869bd4ac000000000000000000000000000000000000000000000000000000000000000000443813a4380000000000000000000000000000000000000000000000000000000000000000002f3df335a0000000000000000000000000000000000000000000000000000000000000000000054606ae9000000000000000000000000000000000000000000000000000000000000000000051ef018b38000000000000000000000000000000000000000000000000000000000000000000a13cbff9880000000000000000000000000000,
    0x8327fccf400000000000000000000000000000000000000000000000000000000000000000004d23bb634c000000000000000000000000000000000000000000000000000000000000000001c770ad6fd2000000000000000000000000000000000000000000000000000000000000000002616507d7c10000000000000000000000000000000000000000000000000000000000000000045648a6fb410000000000000000000000000000000000000000000000000000000000000000047ff1be5e21000000000000000000000000000000000000000000000000000000000000000002ef6278918d00000000,
    0x24928458cbe00000000000000000000000000000000000000000000000000000000000000000299356c2acc00000000000000000000000000000000000000000000000000000000000000000279abfd0900000000000000000000000000000000000000000000000000000000000000000002648d8089000000000000000000000000000000000000000000000000000000000000000000022c66409200000000000000000000000000000000000000000000000000000000000000000000ce19808c000000000000000000000000000000000000000000000000000000000000000000,
    0x25be1e680000000000000000000000000000000000000000000000000000000000000000000049b30f3000000000000000000000000000000000000000000000000000000000000000000000fb76186000000000000000000000000000000000000000000000000000000000000000000000f210000000000000000000000000000000000000000000000000000000000000000000000000db000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000002f340000000000000000000000000000000000000000000000000000,
    0x39d2000000000000000000000000000000000000000000000000000000000000000000000000125a0000000000000000000000000000000000000000000000000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 6132, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_8960_ok : s304_8960.check = true := by decide +kernel

def s304_9600 : Seed := ⟨304, 4800,
  (pieces [0xcfff000000000000000,
    0x1dfffe00000000000000000000000000000000000000000000000000000000000000000000003ffffe00000000000000000000000000000000000000000000000000000000000000000000003ffffe0000000000000000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000000000000000000cfffffe000000000000000000000000000000000000000000000000000000000000000000001f,
    0xfffffd800000000000000000000000000000000000000000000000000000000000000000003fffffffb00000000000000000000000000000000000000000000000000000000000000000003ffffffff80000000000000000000000000000000000000000000000000000000000000000001ffffffffc0000000000000000000000000000000000000000000000000000000000000000006ffffffffc000000000000000000000000000000000000000000000000000000000000000000effffffffc000000000000000000000000000000000000000000000000000000000000000001fffffffffe000000000000000000000000000000000000000000000000,
    0x1fffffffffe000000000000000000000000000000000000000000000000000000000000000000fffffffffc0000000000000000000000000000000000000000000000000000000000000000037ffffffff8000000000000000000000000000000000000000000000000000000000000000007ffffffffe000000000000000000000000000000000000000000000000000000000000000000f9ffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffff8000000000000000000000000000000000000000000000000000000000000000007effffffff80000000000000000000000000000,
    0x7ffffffffe000000000000000000000000000000000000000000000000000000000000000000fffffffffec00000000000000000000000000000000000000000000000000000000000000000ffffffffffe000000000000000000000000000000000000000000000000000000000000000007ffffffffff000000000000000000000000000000000000000000000000000000000000000007dfffffffff000000000000000000000000000000000000000000000000000000000000000007ffffffffff000000000000000000000000000000000000000000000000000000000000000003ffffffffff00000000,
    0x3fffffffffe000000000000000000000000000000000000000000000000000000000000000003fffffffecc000000000000000000000000000000000000000000000000000000000000000003ffffff1f00000000000000000000000000000000000000000000000000000000000000000003ffffff9f00000000000000000000000000000000000000000000000000000000000000000003ffffff9e00000000000000000000000000000000000000000000000000000000000000000003ffffff8c000000000000000000000000000000000000000000000000000000000000000000,
    0x3ffffff8000000000000000000000000000000000000000000000000000000000000000000007ff71f7000000000000000000000000000000000000000000000000000000000000000000000fff6186000000000000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000,
    0x3ffe0000000000000000000000000000000000000000000000000000000000000000000000001e7e0000000000000000000000000000000000000000000000000000000000000000000000000c1c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xcfff000000000000000,
    0x19003e00000000000000000000000000000000000000000000000000000000000000000000002c0032000000000000000000000000000000000000000000000000000000000000000000000021200e000000000000000000000000000000000000000000000000000000000000000000000080e0090000000000000000000000000000000000000000000000000000000000000000000000e6c105000000000000000000000000000000000000000000000000000000000000000000000cd28dee000000000000000000000000000000000000000000000000000000000000000000001c,
    0x705735800000000000000000000000000000000000000000000000000000000000000000002ae2795f3000000000000000000000000000000000000000000000000000000000000000000022ebf6cfe80000000000000000000000000000000000000000000000000000000000000000001bbe2db5bc00000000000000000000000000000000000000000000000000000000000000000068794476ec000000000000000000000000000000000000000000000000000000000000000000c160c8d81400000000000000000000000000000000000000000000000000000000000000000166e20c9db2000000000000000000000000000000000000000000000000,
    0x11ec84e363a00000000000000000000000000000000000000000000000000000000000000000082769bd4ac00000000000000000000000000000000000000000000000000000000000000000325b813a4380000000000000000000000000000000000000000000000000000000000000000046f3df335a0000000000000000000000000000000000000000000000000000000000000000008854606ae9000000000000000000000000000000000000000000000000000000000000000000811ef018b38000000000000000000000000000000000000000000000000000000000000000004213cbff9880000000000000000000000000000,
    0x64327fccf4000000000000000000000000000000000000000000000000000000000000000000bcd23bb634c000000000000000000000000000000000000000000000000000000000000000008c770ad6fd2000000000000000000000000000000000000000000000000000000000000000004616507d7c10000000000000000000000000000000000000000000000000000000000000000049648a6fb410000000000000000000000000000000000000000000000000000000000000000063ff1be5e210000000000000000000000000000000000000000000000000000000000000000006f6278918d00000000,
    0x14928458cbe00000000000000000000000000000000000000000000000000000000000000000199356c2acc00000000000000000000000000000000000000000000000000000000000000000179abfd0900000000000000000000000000000000000000000000000000000000000000000001648d808900000000000000000000000000000000000000000000000000000000000000000001ec66409200000000000000000000000000000000000000000000000000000000000000000003a219808c000000000000000000000000000000000000000000000000000000000000000000,
    0x3dde1e68000000000000000000000000000000000000000000000000000000000000000000004ad30f3000000000000000000000000000000000000000000000000000000000000000000000fb76186000000000000000000000000000000000000000000000000000000000000000000000f2d0000000000000000000000000000000000000000000000000000000000000000000000000db000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000002f340000000000000000000000000000000000000000000000000000,
    0x39d2000000000000000000000000000000000000000000000000000000000000000000000000125a0000000000000000000000000000000000000000000000000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 15834, 1⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_9600_ok : s304_9600.check = true := by decide +kernel

def s304_9984 : Seed := ⟨304, 4992,
  (pieces [0xcfff300000000000000,
    0x1dffff80000000000000000000000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000000000000000003fffffc000000000000000000000000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000000000000000ffffffff8000000000000000000000000000000000000000000000000000000000000000000cffffffff8000000000000000000000000000000000000000000000000000000000000000001f,
    0xfffffdff8000000000000000000000000000000000000000000000000000000000000000003fffffffffc000000000000000000000000000000000000000000000000000000000000000003fffffffffe000000000000000000000000000000000000000000000000000000000000000001fffffffffe000000000000000000000000000000000000000000000000000000000000000006fffffffff800000000000000000000000000000000000000000000000000000000000000000efffffffff800000000000000000000000000000000000000000000000000000000000000001ffffffffff000000000000000000000000000000000000000000000000,
    0x1ffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffff8000000000000000000000000000000000000000000000000000000000000000037fffffffff800000000000000000000000000000000000000000000000000000000000000007ffffffffe700000000000000000000000000000000000000000000000000000000000000000f9ffffffff600000000000000000000000000000000000000000000000000000000000000000ffffffffff8000000000000000000000000000000000000000000000000000000000000000007effffffff80000000000000000000000000000,
    0x7ffffffffe000000000000000000000000000000000000000000000000000000000000000000fffffffffec00000000000000000000000000000000000000000000000000000000000000000ffffffffffe000000000000000000000000000000000000000000000000000000000000000007ffffffffff000000000000000000000000000000000000000000000000000000000000000007dfffffffff000000000000000000000000000000000000000000000000000000000000000007ffffffffff000000000000000000000000000000000000000000000000000000000000000003ffffffffff00000000,
    0x3fffffffffe000000000000000000000000000000000000000000000000000000000000000003fffffffecc000000000000000000000000000000000000000000000000000000000000000003ffffff1f00000000000000000000000000000000000000000000000000000000000000000003ffffff9f00000000000000000000000000000000000000000000000000000000000000000003ffffff9e00000000000000000000000000000000000000000000000000000000000000000003ffffff8c000000000000000000000000000000000000000000000000000000000000000000,
    0x3ffffff8000000000000000000000000000000000000000000000000000000000000000000007ff71f7000000000000000000000000000000000000000000000000000000000000000000000fff6186000000000000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000,
    0x3ffe0000000000000000000000000000000000000000000000000000000000000000000000001e7e0000000000000000000000000000000000000000000000000000000000000000000000000c1c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]),
  (pieces [0xcfff300000000000000,
    0x19003c80000000000000000000000000000000000000000000000000000000000000000000002c0031c000000000000000000000000000000000000000000000000000000000000000000000212009400000000000000000000000000000000000000000000000000000000000000000000080e00acc00000000000000000000000000000000000000000000000000000000000000000000e6c1044b8000000000000000000000000000000000000000000000000000000000000000000cd28dece50000000000000000000000000000000000000000000000000000000000000000001c,
    0x705734dd0000000000000000000000000000000000000000000000000000000000000000002ae2795f1040000000000000000000000000000000000000000000000000000000000000000022ebf6cf46e000000000000000000000000000000000000000000000000000000000000000001bbe2db56ba00000000000000000000000000000000000000000000000000000000000000000687944768a000000000000000000000000000000000000000000000000000000000000000000c160c8d80180000000000000000000000000000000000000000000000000000000000000000166e20c9daa000000000000000000000000000000000000000000000000,
    0x11ec84e363600000000000000000000000000000000000000000000000000000000000000000082769bd4a780000000000000000000000000000000000000000000000000000000000000000325b813a4368000000000000000000000000000000000000000000000000000000000000000046f3df335a3000000000000000000000000000000000000000000000000000000000000000008854606ae9600000000000000000000000000000000000000000000000000000000000000000811ef018b38000000000000000000000000000000000000000000000000000000000000000004213cbff9880000000000000000000000000000,
    0x64327fccf4000000000000000000000000000000000000000000000000000000000000000000bcd23bb634c000000000000000000000000000000000000000000000000000000000000000008c770ad6fd2000000000000000000000000000000000000000000000000000000000000000004616507d7c10000000000000000000000000000000000000000000000000000000000000000049648a6fb410000000000000000000000000000000000000000000000000000000000000000063ff1be5e210000000000000000000000000000000000000000000000000000000000000000006f6278918d00000000,
    0x14928458cbe00000000000000000000000000000000000000000000000000000000000000000199356c2acc00000000000000000000000000000000000000000000000000000000000000000179abfd0900000000000000000000000000000000000000000000000000000000000000000001648d808900000000000000000000000000000000000000000000000000000000000000000001ec66409200000000000000000000000000000000000000000000000000000000000000000003a219808c000000000000000000000000000000000000000000000000000000000000000000,
    0x3dde1e68000000000000000000000000000000000000000000000000000000000000000000004ad30f3000000000000000000000000000000000000000000000000000000000000000000000fb76186000000000000000000000000000000000000000000000000000000000000000000000f2d0000000000000000000000000000000000000000000000000000000000000000000000000db000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000002f340000000000000000000000000000000000000000000000000000,
    0x39d2000000000000000000000000000000000000000000000000000000000000000000000000125a0000000000000000000000000000000000000000000000000000000000000000000000000c0c000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]), 12176, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s304_9984_ok : s304_9984.check = true := by decide +kernel

def t138 : Trial := ⟨138, ⟨304,305,1249,69,1197⟩, 355394, 343849, 8208, 64709,
    ⟨(2,2), (-2,-2), (39,-27), (-1211,-1184)⟩⟩

def z138_1 : Snapshot := ⟨(pieces [0x3f000000000000000000000000000000000000000000000000000000000000000000000000004098000000000000000000000000000000000000000000000000000000000000000000000000812400000000000000000000000000000000000,
    0x888e0000000000000000000000000000000000000000000000000000000000000000000000005cfa00000000000000000000000000000000000000000000000000000000000000000019e0015640000000000000000000000000000000000000000000000000000000000000000000321001a7180000000000000000000000000000000000000000000000000000000000000000005820070c0800000000000000000000000000000000000000000000000000000000000000000049400474080000000000000000000000000000000000000000000000000000000000000000002b6fcc3220000000000000000,
    0xc40a5e5ac000000000000000000000000000000000000000000000000000000000000000001e8e2f09b78000000000000000000000000000000000000000000000000000000000000000002484656a97800000000000000000000000000000000000000000000000000000000000000000457c43110a20000000000000000000000000000000000000000000000000000000000000000045a00930117000000000000000000000000000000000000000000000000000000000000000002d5f92ecd7500000000000000000000000000000000000000000000000000000000000000000241ab9,
    0x351a8000000000000000000000000000000000000000000000000000000000000000002ecf0451486000000000000000000000000000000000000000000000000000000000000000001c2562396ba000000000000000000000000000000000000000000000000000000000000000006bdd23d688800000000000000000000000000000000000000000000000000000000000000000c181619006c00000000000000000000000000000000000000000000000000000000000000001676eb8a7aee000000000000000000000000000000000000000000000000000000000000000011f627372309000000000000000000000000000000000000000000000000000,
    0x82587d1c9d380000000000000000000000000000000000000000000000000000000000000003255b76244ae400000000000000000000000000000000000000000000000000000000000000046f0994f5fc8e0000000000000000000000000000000000000000000000000000000000000008841b834e8d39000000000000000000000000000000000000000000000000000000000000000810a9e6933b23800000000000000000000000000000000000000000000000000000000000000421134b9f894e40000000000000000000000000000000000000000000000000000000000000064320be7f40c8e00000000000000000000000000000,
    0xbcd23cb134c539000000000000000000000000000000000000000000000000000000000000008c717ce7fd232380000000000000000000000000000000000000000000000000000000000000461647a57c114e400000000000000000000000000000000000000000000000000000000000004965cb2cb410c8e000000000000000000000000000000000000000000000000000000000000063ff2966e210539000000000000000000000000000000000000000000000000000000000000006f5c31518d03238000000000000000000000000000000000000000000000000000000000000149167e7cbe014e40000000,
    0x1992ccf6acc00c8e000000000000000000000000000000000000000000000000000000000000179a7559100005390000000000000000000000000000000000000000000000000000000000001648b88e100003238000000000000000000000000000000000000000000000000000000000001ec650ea2000014e4000000000000000000000000000000000000000000000000000000000003a218a9bc00000c8e000000000000000000000000000000000000000000000000000000000003dde14f8000000539000000000000000000000000000000000000000000000000000000000004ad,
    0x370a9f8000032380000000000000000000000000000000000000000000000000000000000e376c27404000014e40000000000000000000000000000000000000000000000000000000000c33154f80e00000c8e0000000000000000000000000000000000000000000000000000000000e67107a24a00000539000000000000000000000000000000000000000000000000000000000112b09df6d0000003238000000000000000000000000000000000000000000000000000000003f0cfc13eac0000014e4000000000000000000000000000000000000000000000000000000003d8d06f952c000000c8e0000000000000000000000000000000000000000,
    0x115e0005c1000000053900000000000000000000000000000000000000000000000000000000089602c06360000003238000000000000000000000000000000000000000000000000000000005e32ba53ec00000014e400000000000000000000000000000000000000000000000000000000c797d013440000000c8e0000000000000000000000000000000000000000000000000000000164e7a4256900000005390000000000000000000000000000000000000000000000000000000123e0fc3420800000032380000000000000000000000000000000000000000000000000000000b8e64061d8800000014e4000000000000000000,
    0x243a71954c80000000c8e0000000000000000000000000000000000000000000000000000000d1dbae1baa8000000053900000000000000000000000000000000000000000000000000000012f3720afed0000000032380000000000000000000000000000000000000000000000000000021f6fb12cc80000000014e40000000000000000000000000000000000000000000000000000040b1e609802000000000c8e0000000000000000000000000000000000000000000000000000043a00434a510c0000000539000000000000000000000000000000000000000000000000000003f9112f5855120000000,
    0x323800000000000000000000000000000000000000000000000000002a956a0fdde87000000014e40000000000000000000000000000000000000000000000000000488c137117f4d00000000c8e000000000000000000000000000000000000000000000000000090a5830be1aa0000000005390000000000000000000000000000000000000000000000000000e1bd856efb632000000003238000000000000000000000000000000000000000000000000000169dfa7bd4b1f0000000014e4000000000000000000000000000000000000000000000000000d0c3beb6ec83f000000000c8e000000000000000000000000000000000000000000000000001,
    0x5aeb6224c137600000000053900000000000000000000000000000000000000000000000000246ce00482aabe000000000323800000000000000000000000000000000000000000000000002553f77f00bc7200000000014e4000000000000000000000000000000000000000000000000011db24aadcc9520000000000c8e000000000000000000000000000000000000000000000000011895f8a3792aa0000000000539000000000000000000000000000000000000000000000000014c9b5607cb8140000000000323800000000000000000000000000000000000000000000000013fd4982201e60000000000014e400000000000000000000000000000,
    0x130d26e3014e6800000000000c8e000000000000000000000000000000000000000000000000118084fe003fe40000000000053900000000000000000000000000000000000000000000000011c6232005f674000000000003238000000000000000000000000000000000000000000000000a131e400714580000000000014e40000000000000000000000000000000000000000000000008598780024870000000000000c8e000000000000000000000000000000000000000000000001c3b0000019080000000000000539000000000000000000000000000000000000000000000001c080000000f0000000000000032380000000,
    0x840000000000000000000000014e40000000000000000000000000000000000000000000000078000000000000000000000000c8e00000000000000000000000000000000000000000000000000000000000000000000000005390000000000000000000000000000000000000000000000000000000000000000000000000323800000000000000000000000000000000000000000000000000000000000000000000000014e40000000000000000000000000000000000000000000000000000000000000000000000000c8e00000000000000000000000000000000000000000000000000000000000000,
    0x5390000000000000000000000000000000000000000000000000000000000000000000000000323800000000000000000000000000000000000000000000000000000000000000000000000014e58000000000000000000000000000000000000000000000000000000000000000000000000c8a4000000000000000000000000000000000000000000000000000000000000000000000000534200000000000000000000000000000000000000000000000000000000000000000000000032a100000000000000000000000000000000000000000000000000000000000000000000000015608000000000000000000000000000000000000000,
    0xcf74000000000000000000000000000000000000000000000000000000000000000000000000413c0000000000000000000000000000000000000000000000000000000000000000000000002adf0000000000000000000000000000000000000000000000000000000000000000000000000db28000000000000000000000000000000000000000000000000000000000000000000000002bffc000000000000000000000000000000000000000000000000000000000000000000000000a31200000000000000000000000000000000000000000000000000000000000000000000000baf7f000000000000000000,
    0xf4494800000000000000000000000000000000000000000000000000000000000000000000005c429c0000000000000000000000000000000000000000000000000000000000000000000000322f72000000000000000000000000000000000000000000000000000000000000000000000004f3c7000000000000000000000000000000000000000000000000000000000000000000000003329c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000000000000000000000000001,
    0x91c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000,
    0xa6c000000000000000000000000000000000000000000000000000000000000000000000000065000000000000000000000000000000000000000000000000000000000000000000000000002a800000000000000000000000000000000000000000000000000000000000000000000000001a400000000000000000000000000000000000000000000000000000000000000000000000000b40000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000003]) <<< 254722,
  369398, 255937, 1, 1⟩

def z138_2 : Snapshot := ⟨(pieces [0x60000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000,
    0x7938000000000000000000000000000000000000000000000000000000000000000000000000e82b000000000000000000000000000000000000000000000000000000000000000000000001535c800000000000000000000000000000000000000000000000000000000000000000000001bf813c000000000000000000000000000000000000000000000000000000000000000000007e7d90220000000000000000000000000000000000000000000000000000000000000000000082b5b94700000000000000000000000000000000000000000000000000000000000000000001176c38bb0000000000000000000000000000000,
    0x11bbd87b33c000000000000000000000000000000000000000000000000000000000000000000b19e4eddc2000000000000000000000000000000000000000000000000000000000000000000beeaf05501000000000000000000000000000000000000000000000000000000000000000006be9410abb900000000000000000000000000000000000000000000000000000000000000000c9ee24287020000000000000000000000000000000000000000000000000000000000000000176642da25ac000000000000000000000000000000000000000000000000000000000000000011ffbf533484000000000,
    0x7237af7a269200000000000000000000000000000000000000000000000000000000000000008e8cf59044f2000000000000000000000000000000000000000000000000000000000000000131e61777240e000000000000000000000000000000000000000000000000000000000000000de37a1440b91a000000000000000000000000000000000000000000000000000000000000019e841b66414a08000000000000000000000000000000000000000000000000000000000000032ca558afd0524800000000000000000000000000000000000000000000000000000000000005ab0,
    0xd60e3124d98000000000000000000000000000000000000000000000000000000000000045aad3c0306273c0000000000000000000000000000000000000000000000000000000000000434b2889256ac4a00000000000000000000000000000000000000000000000000000000000004c394b31810120a00000000000000000000000000000000000000000000000000000000000004636c73976cf034000000000000000000000000000000000000000000000000000000000000041255e7c17f8b380000000000000000000000000000000000000000000000000000000000000260d56abb0f2489800000000000000000000000000000000000000000000,
    0x1ac41e7a776439e400000000000000000000000000000000000000000000000000000000000003981827cccbfa8e0000000000000000000000000000000000000000000000000000000000000083aacd88ebd53e00000000000000000000000000000000000000000000000000000000000000e26c09da2e05c400000000000000000000000000000000000000000000000000000000000002f11bec10d130780000000000000000000000000000000000000000000000000000000000000237c8cdd0a3b8d00000000000000000000000000000000000000000000000000000000000000dad7abf1173dc60000000000000000000000000,
    0x1a9458a533c905200000000000000000000000000000000000000000000000000000000000002c395af724f3b5d0000000000000000000000000000000000000000000000000000000000000236f0dcb19106190000000000000000000000000000000000000000000000000000000000000109c1f0a8f1010d00000000000000000000000000000000000000000000000000000000000000410a8ac8b6760b80000000000000000000000000000000000000000000000000000000000002c211386b50c55b80000000000000000000000000000000000000000000000000000000000003a4325b96e7171300000,
    0x13cd2749fe19a7f00000000000000000000000000000000000000000000000000000000000001667168e881496380000000000000000000000000000000000000000000000000000000000003ad164a21fab0b640000000000000000000000000000000000000000000000000000000000003bde5d32abdd3d0e00000000000000000000000000000000000000000000000000000000000011b7ec565e8676390000000000000000000000000000000000000000000000000000000000000a27515f493a3323800000000000000000000000000000000000000000000000000000000000,
    0x3c8d24ef65d3c74e400000000000000000000000000000000000000000000000000000000001ef754cf67c3340c8e00000000000000000000000000000000000000000000000000000000003b4c9f778af3f805390000000000000000000000000000000000000000000000000000000000513641be20f5880323800000000000000000000000000000000000000000000000000000000075bcca5ae8d054014e40000000000000000000000000000000000000000000000000000000002730058080f5fc00c8e000000000000000000000000000000000000000000000000000000000b9218e00efa36c0053900000000000000000000000000000000000000,
    0xe596cb689b5314003238000000000000000000000000000000000000000000000000000000004d6b9ec5c1a1180014e4000000000000000000000000000000000000000000000000000000001d00b95ec1e0f0000c8e0000000000000000000000000000000000000000000000000000000011e0c905169e800005390000000000000000000000000000000000000000000000000000000018f4cf87ead398000323800000000000000000000000000000000000000000000000000000001def407a1d116400014e400000000000000000000000000000000000000000000000000000003a75517a6c1e0e0000c8e0000000000000000,
    0x7762d1abfaa3a0000539000000000000000000000000000000000000000000000000000000000b80ea447180000003238000000000000000000000000000000000000000000000000000000005ca4627a2708000014e400000000000000000000000000000000000000000000000000000000c6597bf382e9e0000c8e0000000000000000000000000000000000000000000000000000000164f31c32ab41100005390000000000000000000000000000000000000000000000000000000123e81f6550c7b800032380000000000000000000000000000000000000000000000000000000b8a28539828eb80,
    0x14e40000000000000000000000000000000000000000000000000000000247ee8c3e162100000c8e0000000000000000000000000000000000000000000000000000000d2d54e45fcee50000053900000000000000000000000000000000000000000000000000000012f8aa1c95e2388000032380000000000000000000000000000000000000000000000000000021bdafa78878d88000014e4000000000000000000000000000000000000000000000000000004475cc4aa1c48c800000c8e00000000000000000000000000000000000000000000000000000479623ad50d4988000005390000000000000000000000000000000000000000000000000,
    0x3f891324394880800000323800000000000000000000000000000000000000000000000000002a4e0127d9399c80000014e4000000000000000000000000000000000000000000000000000048af4f8fc301750000000c8e000000000000000000000000000000000000000000000000000090a7a5a3c7574600000005390000000000000000000000000000000000000000000000000000e1be1a857f54180000000323800000000000000000000000000000000000000000000000000016f8458dffd1c4000000014e4000000000000000000000000000000000000000000000000000d0c5159de7262e00000000c8e000000000000000000000000000,
    0x15aecb1daec4a0e0000000053900000000000000000000000000000000000000000000000000246cb21d79ecf3c00000000323800000000000000000000000000000000000000000000000002553e022761449c0000000014e4000000000000000000000000000000000000000000000000011db28c0fc38e74000000000c8e0000000000000000000000000000000000000000000000000118961959d41004000000000539000000000000000000000000000000000000000000000000014c9169359e2004000000000323800000000000000000000000000000000000000000000000013fc3ae4c25dde800000000014e400000,
    0x130c8f621cbe8380000000000c8e0000000000000000000000000000000000000000000000001180d2fe17e6c08000000000053900000000000000000000000000000000000000000000000011c62f200b2998800000000003238000000000000000000000000000000000000000000000000a131e40060e8e8000000000014e4000000000000000000000000000000000000000000000000859878014114b000000000000c8e000000000000000000000000000000000000000000000001c3b00001c6122000000000000539000000000000000000000000000000000000000000000001c080000093f3,
    0x323800000000000000000000000000000000000000000000000840000006006000000000000014e40000000000000000000000000000000000000000000000078000000000000000000000000c8e00000000000000000000000000000000000000000000000000000000000000000000000005390000000000000000000000000000000000000000000000000000000000000000000000000323800000000000000000000000000000000000000000000000000000000000000000000000014e40000000000000000000000000000000000000000000000000000000000000000000000000c8e00000000000000000000000000000000000000,
    0x5390000000000000000000000000000000000000000000000000000000000000000000000000323800000000000000000000000000000000000000000000000000000000000000000000000014e58000000000000000000000000000000000000000000000000000000000000000000000000c8a4000000000000000000000000000000000000000000000000000000000000000000000000534200000000000000000000000000000000000000000000000000000000000000000000000032a100000000000000000000000000000000000000000000000000000000000000000000000015608000000000000000,
    0xcf74000000000000000000000000000000000000000000000000000000000000000000000000413c0000000000000000000000000000000000000000000000000000000000000000000000002adf0000000000000000000000000000000000000000000000000000000000000000000000000db28000000000000000000000000000000000000000000000000000000000000000000000002bffc000000000000000000000000000000000000000000000000000000000000000000000000a3120000000000000000000000000000000000000000000000000000000000000000000000,
    0xbaf7f00000000000000000000000000000000000000000000000000000000000000000000000f4494800000000000000000000000000000000000000000000000000000000000000000000005c429c0000000000000000000000000000000000000000000000000000000000000000000000322f72000000000000000000000000000000000000000000000000000000000000000000000004f3c7000000000000000000000000000000000000000000000000000000000000000000000003329c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c800000000000000000000000000000000000000000000000000000000000000,
    0x191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c80000000000000000000000000000000000000000000000000000000000000000000000001,
    0x91c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000000000000000000000000000000000006470000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a72000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c00000000,
    0xa720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000,
    0x29c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a7200000000000000000000000000000000000000000,
    0x647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000000000000000000000000000000000000000000000000000000000a720000000000000000000000000000000000000000000000000000000000000000000000000647000000000000000000000000000000000000000000000000000000000000000000000000029c8000000000000000000000000000000000000000000000000000000000000000000000000191c0000000000000000000,
    0xa6c000000000000000000000000000000000000000000000000000000000000000000000000065000000000000000000000000000000000000000000000000000000000000000000000000002a800000000000000000000000000000000000000000000000000000000000000000000000001a400000000000000000000000000000000000000000000000000000000000000000000000000b40000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000003]) <<< 127842,
  369388, 129057, 1, 1⟩

def t645 : Trial := ⟨645, ⟨304,305,537,52,328⟩, 90332, 86105, 19760, 70109,
    ⟨(2,2), (2,2), (249,195), (82,-43)⟩⟩

def z645_1 : Snapshot := ⟨(pieces [0xf3000000000000000000000000000000000000000000000000000000000000000000000000010cd000000000000000000000000000000000000,
    0x20002000000000000000000000000000000000000000000000000000000000000000000000003e33200000000000000000000000000000000000000000000000000000000000000000000030e273200000000000000000000000000000000000000000000000000000000000000000000064c3888000000000000000000000000000000000000000000000000000000000000000000000bb010890000000000000000000000000000000000000000000000000000000000c00033000009f33cd1000000000000000000000000000000000000000000000000000000000199804c800004a8320d0000000000000000,
    0x2f67081c000049c63d30000000000000000000000000000000000000000000000000000000002232f714000074b54050000000000000000000000000000000000000000000000000000000001a26e1a3c000120413d8000000000000000000000000000000000000000000000000000000000db32a872000861a957800000000000000000000000000000000000000000000000000000000298a3b0c7000f186b85000000000000000000000000000000000000000000000000000000000359de2fa10005c22cb40000000000000000000000000000000000000000000000000000000002602397a80006d5,
    0xf91c0000000000000000000000000000000000000000000000000000000003f57ece098009a016790000000000000000000000000000000000000000000000000000000fc2870c0837401f304bf38000000000000000000000000000000000000000000000000000001020e8a31d45201e27a8668000000000000000000000000000000000000000000000000000002072c6a905ac200baca4b4000000000000000000000000000000000000000000000000000000220b307461dc2006d53c04000000000000000000000000000000000000000000000000000000178a63017c827001fcbe040000000000000000000000000000000000000000000000000000,
    0x12ad19d2aabf700045a144000000000000000000000000000000000000000000000000000000148951871ae82005dc940c0000000000000000000000000000000000000000000000000000000a23b752c2f8c007a58535000000000000000000000000000000000000000000000000000000099a372686e0c0028183a48000000000000000000000000000000000000000000000000000000f89f513bb85400191836680000000000000000000000000000000000000000000000000000073f83884198a400027ff3300000000000000000000000000000000000000000000000000000233d03a0cbb79400018006600000000000000000000000000000000,
    0x5b57d770b5dc5800000000000000000000000000000000000000000000000000000000000000418c0824c3dae00000000000000000000000000000000000000000000000000000000000000020089a1c043d2c0c0000000000000000000000000000000000000000000000000000000000001b7ffc703d595e120000000000000000000000000000000000000000000000000000000000000467b101f10da8870000000000000000000000000000000000000000000000000000000000000dc3ed6189e2194d0000000000000000000000000000000000000000000000000000000000000ab2fc2b06c1baa00000000000000000000,
    0x3860f6172923d2320000000000000000000000000000000000000000000000000000000000007b1fe8b2098140b7000000000000000000000000000000000000000000000000000000000000bb7e40c249e9e88b000000000000000000000000000000000000000000000000000000000000817c058fa346957a00000000000000000000000000000000000000000000000000000000000060f502919342f4fe0000000000000000000000000000000000000000000000000000000000007b87e2b8f7ef92da000000000000000000000000000000000000000000000000000000000000af8a2aeca7d09ad,
    0xc00000000000000000000000000000000000000000000000000000000000151cb31a87860da5c0000000000000000000000000000000000000000000000000000000000025cd0a08b02f1830400000000000000000000000000000000000000000000000000000000000403f8ad10d89ffa300000000000000000000000000000000000000000000000000000000000040e2c91dacbd898a8000000000000000000000000000000000000000000000000000000000002308d8b7510a9e1a4000000000000000000000000000000000000000000000000000000000001effd481045a800b40000000000000000000000000000000000000000000000000000000,
    0x8cf59d3874a40018000000000000000000000000000000000000000000000000000000000002ed0c83ccf6240030000000000000000000000000000000000000000000000000000000000003890bff8bdac800000000000000000000000000000000000000000000000000000000000000013f75e95979300000000000000000000000000000000000000000000000000000000000000000c343d553600000000000000000000000000000000000000000000000000000000000000000000004d76ec0000000000000000000000000000000000000000000000000000000000000000000017970478a00000000000000000000000000000000000000000,
    0x1c4b9727f000000000000000000000000000000000000000000000000000000000000000000009ff3b0e480000000000000000000000000000000000000000000000000000000000000000000600016d9c0000000000000000000000000000000000000000000000000000000000000000000000050f720000000000000000000000000000000000000000000000000000000000000000000000073247000000000000000000000000000000000000000000000000000000000000000000000002729c8000000000000000000000000000000000000000000000000000000000000000000000018197c0000000000000000000,
    0xa9c000000000000000000000000000000000000000000000000000000000000000000000000068800000000000000000000000000000000000000000000000000000000000000000000000002c800000000000000000000000000000000000000000000000000000000000000000000000001c400000000000000000000000000000000000000000000000000000000000000000000000000b40000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000003]) <<< 82488,
  103112, 83097, 1, 1⟩

def z645_2 : Snapshot := ⟨(pieces [0x18000000000000000000000000000000000000000000000000000000000000000000000000ffe4000000000000000000000000000000000000000000000000000000000000000000000019c189800000000000000000000000000000000000000000000000000000000000000000000032818140000000000000000000000000000000000000000000000000000000000000000000005a61a5e000000000000000000000000000000000000000000000000000000000000000000000456f0ba0000000000000000000000000000000000000000000000000000000000000000000004335a2000000000000000000000000000000000000000000000000,
    0x400f4b800000000000000000000000000000000000000000000000000000000000000000000040374760000000000000000000000000000000000000000000000000000000000000000000004d265fd00000000000000000000000000000000000000000000000000000000000000000000026152278000000000000000000000000000000000000000000000000000000000000000000002fde0af8000000000000000000000000000000000000000000000000000000000000600019805e680390000000000000000000000000000000000000000000000000000000000000ccc026405e9fa76000000000000000000000000000,
    0x17b3840e04d3747200000000000000000000000000000000000000000000000000000000000011197b8a04cd67070000000000000000000000000000000000000000000000000000000000000d1370d1e249002100000000000000000000000000000000000000000000000000000000000006d9954391d9094800000000000000000000000000000000000000000000000000000000000014c51d863863992e0000000000000000000000000000000000000000000000000000000000001acef17d087c059200000000000000000000000000000000000000000000000000000000000013011cbd41649e520000000,
    0x1fabf6704d86b2f900000000000000000000000000000000000000000000000000000000030314386041bb31cadd000000000000000000000000000000000000000000000000000000001e7e074518ea2a780126000000000000000000000000000000000000000000000000000000003b011635482d6200030c0000000000000000000000000000000000000000000000000000000057109983a30ee3800000000000000000000000000000000000000000000000000000000000007b1c92580be41640000000000000000000000000000000000000000000000000000000000000284da92,
    0xe9555c0c0000000000000000000000000000000000000000000000000000000000000bd948bd4fbd0d0c0000000000000000000000000000000000000000000000000000000000000e458bce0261592a00000000000000000000000000000000000000000000000000000000000004e4d93e24dcdf9200000000000000000000000000000000000000000000000000000000000003675e675890fae200000000000000000000000000000000000000000000000000000000000002247bb503edcc2400000000000000000000000000000000000000000000000000000000000003d0b357165e6570000000000000000000000000000000000000000000000000,
    0x21aa9e095aef24500000000000000000000000000000000000000000000000000000000000002666928101f81d4800000000000000000000000000000000000000000000000000000000000016333d2eaaf7fe4e0000000000000000000000000000000000000000000000000000000000000dc8d774e7894399000000000000000000000000000000000000000000000000000000000000013d1ee8202b54e3800000000000000000000000000000000000000000000000000000000000058287899845df49800000000000000000000000000000000000000000000000000000000000035206000c40e17e000000000000000000000000000,
    0x1b7797640671e8bb0000000000000000000000000000000000000000000000000000000000003d8c35e8d0e0a0a29e00000000000000000000000000000000000000000000000000000000005e28a681c974f61ea1000000000000000000000000000000000000000000000000000000000040d9f10a4ea3483f60800000000000000000000000000000000000000000000000000000000030ea20797bc17978a3400000000000000000000000000000000000000000000000000000000039a5ea36cfb7cbed434000000000000000000000000000000000000000000000000000000000529300aa61a47ceee080000,
    0xa97d79d782e3c2ad0480000000000000000000000000000000000000000000000000000000012e5b027375e31ebc184000000000000000000000000000000000000000000000000000000002012254d09ff370a5bbae000000000000000000000000000000000000000000000000000000020745e013755e69314e41000000000000000000000000000000000000000000000000000000011875ad6cfaede97605f080000000000000000000000000000000000000000000000000000000f7fd8a824f85bc92c18340000000000000000000000000000000000000000000000000000000467,
    0xab7bf548d38efb0a34000000000000000000000000000000000000000000000000000000176879064dfceedc0426680000000000000000000000000000000000000000000000000000001c4856f0a27cceda65d04800000000000000000000000000000000000000000000000000000009fba4ec62be783e879784000000000000000000000000000000000000000000000000000000061a1ba306127dd6fd05c2000000000000000000000000000000000000000000000000000000000026bb2bc139cd792822000000000000000000000000000000000000000000000000000000000bcba2c45c3bbbe5a2a200000000000000000000000000000000000000,
    0xe25cc16662d2b3cc5520000000000000000000000000000000000000000000000000000000004ffd5dbfd6424087024000000000000000000000000000000000000000000000000000000000300722aae551aadfce8000000000000000000000000000000000000000000000000000000000000267159fe03d09cf80000000000000000000000000000000000000000000000000000000000001b3bd1f341107fc40000000000000000000000000000000000000000000000000000000000000167e40d80abece4000000000000000000000000000000000000000000000000000000000000068e743f0016e8a8000000000000000000,
    0x815fa48008901000000000000000000000000000000000000000000000000000000000000017fbd3344004c0e00000000000000000000000000000000000000000000000000000000000001c06a5cc2003210000000000000000000000000000000000000000000000000000000000000009030e0c10001e00000000000000000000000000000000000000000000000000000000000000060650380800000000000000000000000000000000000000000000000000000000000000000000007143040000000000000000000000000000000000000000000000000000000000000000000000268e020000,
    0x1950c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000000000000000000000000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c10000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e02000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a3808000000000000000000000000000000000000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c100000000000000000000000000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e020000000000000000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000000000000000000000000000000000000000000000000000000000000000000000054304000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c10000000000000000000000000000000000000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e02000000000000000000000000000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a3808000000000000000000000000000000000000000000000000000000000000000000000005430400000000000000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a3808000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e020000000000000000000000000000000000000000000000000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000000000000000000000000000000000000000000000000000000000000000000000054304000000000000000000000000000000000000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c100000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a3808000000000000000000000000000000000000000000000000000000000000000000000005430400000000000000000000000000000000000000000000000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c10000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000,
    0x28e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a3808000000000000000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c100000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e020000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a38080000000000000000000000000000000000000000000000000000000000000000000000,
    0x543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c10000000000000000000000000000000000000000000000000,
    0xa380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e0200000000000000000000000000000000000000000000000000000000000000000000000150c1000000000000000000000000000000000000000000000000000000000000000000000000a380800000000000000000000000000000000000000000000000000000000000000000000000543040000000000000000000000000000000000000000000000000000000000000000000000028e02000000000000000000000000000,
    0x150c1000000000000000000000000000000000000000000000000000000000000000000000000a3b0800000000000000000000000000000000000000000000000000000000000000000000000550e400000000000000000000000000000000000000000000000000000000000000000000000299046000000000000000000000000000000000000000000000000000000000000000000000015244900000000000000000000000000000000000000000000000000000000000000000000000a735080000000000000000000000000000000000000000000000000000000000000000000000557e840000,
    0x2a70458000000000000000000000000000000000000000000000000000000000000000000000149a264000000000000000000000000000000000000000000000000000000000000000000000094894e00000000000000000000000000000000000000000000000000000000000000000000004e47fa00000000000000000000000000000000000000000000000000000000000000000000003f24c00000000000000000000000000000000000000000000000000000000000000000000000148c0b00000000000000000000000000000000000000000000000000000000000,
    0x2f046480000000000000000000000000000000000000000000000000000000000000000000002e4d9840000000000000000000000000000000000000000000000000000000000000000000001a406840000000000000000000000000000000000000000000000000000000000000000000000db655c0000000000000000000000000000000000000000000000000000000000000000000002e2a13c0000000000000000000000000000000000000000000000000000000000000000000000660df8000000000000000000000000000000000000000000000000000000000000000000000135b3b800000000000000000000000000000000000000,
    0x2c623280000000000000000000000000000000000000000000000000000000000000000000000ebb5d000000000000000000000000000000000000000000000000000000000000000000000000454300000000000000000000000000000000000000000000000000000000000000000000000507ac8000000000000000000000000000000000000000000000000000000000000000000000075ccc4000000000000000000000000000000000000000000000000000000000000000000000027f23400000000000000000000000000000000000000000000000000000000000000000000001fac58000000000000000000,
    0x10af70000000000000000000000000000000000000000000000000000000000000000000000011298000000000000000000000000000000000000000000000000000000000000000000000000dc08000000000000000000000000000000000000000000000000000000000000000000000002ff0400000000000000000000000000000000000000000000000000000000000000000000000380c40000000000000000000000000000000000000000000000000000000000000000000000012048000000000000000000000000000000000000000000000000000000000000000000000000c0f]) <<< 2585,
  93456, 84929, 1, 0⟩

def t498 : Trial := ⟨498, ⟨304,305,945,58,84⟩, 15918, 4389, 6992, 52663,
    ⟨(2,2), (2,2), (953,847), (53,-14)⟩⟩

def z498_1 : Snapshot := ⟨(pieces [0x6000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000016800000000000000000000000000000000000000000000000000000000000000000000000001ec00000000000000000000000000000000000000000000000000000000000000000000000000aa000000000000000000000000000000000000000000000000000000000000000000000000039300000000000000000000000000000000000,
    0x33280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c0000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000000000000000000000000000000272800,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c0000000000000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000000002728000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c000000000000000000000000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000000000000000000000000000000272800000000000000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000000002728000000000000000000000000000000000000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000000000000000000000000000000272800000000000000000000000000000000000000000000000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c0000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000000002728000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000000000000000000000000000000000000000000000000000000000000000000000000272800000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca000000000000000000000000000000000000000000000000000000000000000000000,
    0x713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000,
    0x1c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca00000000000000000000000000000000000000000000000000000000000000000000000007130000,
    0x27280000000000000000000000000000000000000000000000000000000000000000000000001c4c00000000000000000000000000000000000000000000000000000000000000000000000009ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c0000000000000000000000000000000000000000000000000000000000,
    0x9ca0000000000000000000000000000000000000000000000000000000000000000000000000713000000000000000000000000000000000000000000000000000000000000000000000000027280000000000000000000000000000000000000000000000000000000000000000000000001c4c000000000000000000000003300cf000000000000000000000000000000000000000000009ca0000000000000000000000066410b8000000000000000000000000000000000000000000071300000000000000000000000b3bf134cc000000000000000000000000000000000000000002728000000000000000000000093c07939200000,
    0x1c4c00000000000000000000005990b4f470000000000000000000000000000000000000000009ca00000000000000000000001d151035f0000000000000000000000000000000000000000007130000000000000000000000091325c2200000000000000000000000000000000000000000027280000000000000000000000b483b1f40000000000000000000000000000000000000000001c4c0000000000000000000006cc13dad800000000000000000000000000000000000000000009ca000000000000000000000a71a055440000000000000000000000000000000000000000000713000000000000000,
    0xad604b50200000000000000000000000000000000000000000002728000000000000000000007b11c8e8100000000000000000000000000000000000000000001c4c0000000000000000000159e67d2f1000000000000000000000000000000000000000000009ca00000000000000000000cbbf95522000000000000000000000000000000000000000000007130000000000000000000002f0ccbe200000000000000000000000000000000000000000000272800000000000000000010ab8802c1000000000000000000000000000000000000000000001c4c0000000000000000000befd29a8100000000000000000000000000000000000000000,
    0x9ca000000000000000000083a339c0100000000000000000000000000000000000000000000071300000000000000000058f3172ce10000000000000000000000000000000000000000000002728000000000000000009ef92716220000000000000000000000000000000000000000000001c4c00000000000000000996f041c8400000000000000000000000000000000000000000000009ca000000000000000008a807e9bc8000000000000000000000000000000000000000000000071300000000000000000f5ca349f1000000000000000000000000000000000000000000000002728000000000000000053ef79c4e0000000000000000000000,
    0x1c4c00000000000000003034a00b00000000000000000000000000000000000000000000000009ca00000000000000005577cf94800000000000000000000000000000000000000000000000071300000000000000005e9d9bd90000000000000000000000000000000000000000000000000272800000000000000288b7645a00000000000000000000000000000000000000000000000001c4c000000000000005960416e8000000000000000000000000000000000000000000000000009ca0000000000000045f6240bc0000000000000000000000000000000000000000000000000071300000000000000201ba55f4000,
    0x27280000000000000129db8c98000000000000000000000000000000000000000000000000001c4c0000000006019fb023f2300000000000000000000000000000000000000000000000000009ca000000000cc3e169b14c40000000000000000000000000000000000000000000000000000713000000001724e055c584200000000000000000000000000000000000000000000000000002728000000c1323cffa1d25100000000000000000000000000000000000000000000000000001c4c000001e1b99bc0a0bb15000000000000000000000000000000000000000000000000000009ca0000,
    0x3cd9860dfc5810200000000000000000000000000000000000000000000000000000713000007360b4a805b02900000000000000000000000000000000000000000000000000000027280000f76e2a0dd91e2e4000000000000000000000000000000000000000000000000000001c4c0000d4dfa104b7e59d40000000000000000000000000000000000000000000000000000009ca007902ea5883d830d0c00000000000000000000000000000000000000000000000000000071300bc85e7f8c3d401514000000000000000000000000000000000000000000000000000000272813a61182cc4a6fda580000000000000000000000000000000000000000,
    0x1c4c10a8a2b2d938c4d9c800000000000000000000000000000000000000000000000000000009ca0827d7a5cd7c422f8400000000000000000000000000000000000000000000000000000007130ba69cd2806d58b664000000000000000000000000000000000000000000000000000000027294481ca3c223cbc6b400000000000000000000000000000000000000000000000000000001c4d41969b4c9f1b434a8000000000000000000000000000000000000000000000000000000009cb150fd6974af7f8c130000000000000000000000000000000000000000000000000000000071d3e9374efd425f5868be000000000000000000,
    0x2776222bdd3933a24d2a0d0000000000000000000000000000000000000000000000000000001cf7b3d8bdb3d30a29246b800000000000000000000000000000000000000000000000000000081696d92839bcb1631317800000000000000000000000000000000000000000000000000000069bf6b752055c0a32ab8b0000000000000000000000000000000000000000000000000000000489290b22e7e2a5758ee3000000000000000000000000000000000000000000000000000000048e69216bee42e5943e8b80000000000000000000000000000000000000000000000000000002e65d048417c5415825,
    0x5b800000000000000000000000000000000000000000000000000000020e3fbe8b7779a26a74e7000000000000000000000000000000000000000000000000000000071e09326f84e4e44dde060000000000000000000000000000000000000000000000000000000723eebfb9d32fb43ced6a00000000000000000000000000000000000000000000000000000002089a7a0ff4839044b43400000000000000000000000000000000000000000000000000000001cf180109d7eba6eeaba8000000000000000000000000000000000000000000000000000000003b1f168817d230fb050a000000000000000000000000000000000000000000000000000000,
    0x8cd68fe964a331df6ae0000000000000000000000000000000000000000000000000000000007425d5b865d246a4b2900000000000000000000000000000000000000000000000000000000012197dbf34b54e15dd38000000000000000000000000000000000000000000000000000000008c329feff6348002ea3800000000000000000000000000000000000000000000000000000000e7b5176ded6e1acd48700000000000000000000000000000000000000000000000000000000079088878369f7a62445000000000000000000000000000000000000000000000000000000000308a34d84e00ba0e4b88000000000000000000000000000000000,
    0x1c84d8f3681cee783c400000000000000000000000000000000000000000000000000000000017c7a3803dfc4a998340000000000000000000000000000000000000000000000000000000003b41aa80060ae36d89800000000000000000000000000000000000000000000000000000000051d8ea005c3526005b000000000000000000000000000000000000000000000000000000000040a3df000ee2f9f594000000000000000000000000000000000000000000000000000000000042645d017cbc8003d2000000000000000000000000000000000000000000000000000000000043881601c7a48001da00000000000000,
    0x26f00400900d80000c00000000000000000000000000000000000000000000000000000000001990200065f28000180000000000000000000000000000000000000000000000000000000000003fc0000046800000000000000000000000000000000000000000000000000000000000000000000000009840000000000000000000000000000000000000000000000000000000000000000000000000804000000000000000000000000000000000000000000000000000000000000000000000000040800000000000000000000000000000000000000000000000000000000000000000000000003f]) <<< 5020,
  130096, 11685, 0, 1⟩

def t669 : Trial := ⟨669, ⟨160,161,827,59,755⟩, 116462, 121931, 10240, 44435,
    ⟨(-2,2), (-2,-2), (-14,29), (-779,-742)⟩⟩

def z669_1 : Snapshot := ⟨(pieces [0x180000000000000000000000000000000000000030000000000000000000000000000000000000005a00000000000000000,
    0x78c030c000000000000000000000000000000001aba0672000000000000000000000000000000003b1f0a8100000000000000000000000000000000576533fd0000000000000000000000000000000064133d020000000000000000000000000000000610fb2d500000000000000000000000000000000e600c8e400000000000000000000000000000004727c63c960000000000000000000000000000007ff972cc85c000000000000000000000000000005bacb2f87a8000000000000000000000000000009597afe8368000000000000000000000000000009659fe9d40200000000000000000000000000000a8861c987f7000,
    0x60aff5160639d000000000000000000000000000f05d5e176b490000000000000000000000000001686c290177e526000000000000000000000000012caec8315d0479c0000000000000000000000000aae85a86c119c39860000000000000000000000090710f743a5182bc900000000000000000000001d611db50ea1af718380000000000000000000001d0257c49a6d064572800000000000000000000008970d1834a7aa2344000000000000000000000002a1a65f0889d83d7900000000000000000000001b8c5e25fd4c494388800000000000000000000032ce682e03ba0502fa80000000000000000000005bcac8d0e,
    0x9a61cf0700000000000000000000007a70b9d86b7e9a419a000000000000000000000016858045e43e1521ee0000000000000000000000995a67ed355a13fd1a0000000000000000000000eb45b931f4f70c51e80000000000000000000000400b3360d4640681f4000000000000000000000048ca3155f4530346400000000000000000000000f30cb1bf7997160df40000000000000000000000ed0bb54bf08c7bd0de000000000000000000000042150c67cc25924d9a00000000000000000000003c186332050e13f8900000000000000000000000002810cc089a126e1000000000000000000000000006ef0f38ac0a2444c0000000000000000000000,
    0x1969879e9c0f22b32000000000000000000000007dbb0c30841441a470000000000000000000000079680001201f5c4a5000000000000000000000006d800000c0023bf2b30000000000000000000000018000000303a9a112ec0000000000000000000179a0000004f6717b395200000000000000000001ce9000000a0f6ecd37670000000000000000000092d0000013bf2c57c425000000000000000000006060000011fa5bb3d1b80000000000000000000000c0000003b0d76d5ae3800000000000000000000000000014fce11da2a700000000000000000000000000003252723600b1000000000000000000000000000059bfa3276a2240000000000,
    0x471c538d8cf4e0000000000000000000000000002063e6f52884a000000000000000000000000000c91144e90d0300000000000000000000000000011bd0fccd68104000000000000000000000000002215c01aba55620000000000000000000000000020478c062cec4d000000000000000000000000001084f2ffe624b880000000000000000000000000190c9ff33d0313400000000000000000000000002f348eed8d312e20000000000000000000000000231dc2b5bf48c4d00000000000000000000000001185941f5f044b880000000000000000000000001259229bed04313400000000000000000000000018ffc6f9788412e2,
    0x1bd89e246340c4d0000000000000000000000000524a11632f804b88000000000000000000000000664d5b0ab30031340000000000000000000000005e6aff42400012e20000000000000000000000005923602240000c4d0000000000000000000000007b199024800004b8800000000000000000000000e886602300000313400000000000000000000000f77879a00000012e2000000000000000000000012b4c3cc0000000c4d00000000000000000000003edd861800000004b880000000000000000000003cb400000000000313400000000000000000000036c00000000000012e200000000000000000000000c00000,
    0xc4d000000000000000000000bcd00000000000004b8800000000000000000000e748000000000000313400000000000000000000496800000000000012e20000000000000000000030300000000000000c4d00000000000000000000006000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d000000000000000000,
    0x4b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b8800000000000000000000000000000000000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b880000000000000000000000000000000000003134000000000000000000000000,
    0x12e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000,
    0xc4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00,
    0x4b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d0000000000000000000000000000000,
    0x4b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b880000000000000000000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000,
    0x12e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b8800000000000000000000000000000000000031340000000000000000000000000000000000001,
    0x2e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e200000000000000000000000000,
    0xc4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d000000000000000,
    0x4b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b8800000000000000000000000000000000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b880000000000000000000000000000000000003134000000000000000000000,
    0x12e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000,
    0xc4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4,
    0xd00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d0000000000000000000000000000,
    0x4b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b880000000000000000,
    0x313400000000000000000000000000000000000012e20000000000000000000000000000000000000c4d00000000000000000000000000000000000004b88000000000000000000000000000000000000313400000000000000000000000000000000000012e26180000000000000000000000000000000000c4e524f0000000000000000000000000000000004bfbcf08000000000000000000000000000000003051ca1c00000000000000000000000000000000102b69920000000000000000000000000000000008f8225f0000000000000000000000000000000003f73f4f00000000000000000000000000000000031c554600,
    0x145f3447800000000000000000000000000000002f4db2884000000000000000000000000000000021938270200000000000000000000000000000008c1e9700a0000000000000000000000000000000e5e2d149c0000000000000000000000000000000b7cf39268000000000000000000000000000000124a33c728000000000000000000000000000000116c60066c0000000000000000000000000000000aa8d3ee720000000000000000000000000000000df4047c470000000000000000000000000000000f1934769c80000000000000000000000000000005e6330811c0000000000000000000000000000003,
    0x2659c8a72000000000000000000000000000000079df8864700000000000000000000000000000000075d029c80000000000000000000000000000000073e0191c0000000000000000000000000000000024c00a720000000000000000000000000000000018000647000000000000000000000000000000000000029c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a720000000000000000000000000000000000000647000000000000000000000000000000000000029c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a7200000000000000000000,
    0x647000000000000000000000000000000000000029c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a720000000000000000000000000000000000000647000000000000000000000000000000000000029c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a720000000000000000000000000000000000000647000000000000000000000000000000000000029c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a720000000000000000000000000000000000000647000000000,
    0x29c8000000000000000000000000000000000000191c0000000000000000000000000000000000000a720000000000000000000000000000000000000647000000000000000000000000000000000000029c8000000000000000000000000000000000000197c0000000000000000000000000000000000000a9c000000000000000000000000000000000000068800000000000000000000000000000000000002c800000000000000000000000000000000000001a400000000000000000000000000000000000000b40000000000000000000000000000000000000078000000000000000000000000000000000000003]) <<< 69740,
  130916, 70381, 0, 0⟩

def t909 : Trial := ⟨909, ⟨304,305,783,52,62⟩, 9202, 1339, 7904, 44778,
    ⟨(2,2), (2,-2), (751,707), (28,-49)⟩⟩

def z909_1 : Snapshot := ⟨(pieces [0xc0000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000,
    0x2b0000000000000000000000000000000000000000000000000000000000000000000000000023800000000000000000000000000000000000000000000000000000000000000000000000001340000000000000000000000000000000000000000000000000000000000000000000000000116000000000000000000000000000000000000000000000000000000000000000000000000039500000000000000000000000000000000000000000000000000000000000000000000000003e98000000000000000000000000000000000000000000000000000000000000000000000000139400000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000000000000000000000000000000000000000000000000001394000000000000000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000000000000000000000000000000139400000000000000000000000000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e26000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e260000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000000000000000000000000000000000000000000000000001394000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e26000000000000000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000000000000000000000000000000139400000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000000000000000000000000000000000000000000000000001394000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e26000000000000000000000000000000000000000000000000000000000000000000000,
    0x4e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000000000000000000000000000000139400000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000000000000000000000000000000000000000000000000000000000003898000000000000000000000000000000000000,
    0x13940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000,
    0x389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e5000000000000000000000000000000000000000000000000000000000000000000000000038980000000000000000000000000000000000000000000000000000000000000000000000001394000000000000000000000000000000000000000000000000000000000000000000000,
    0xe2600000000000000000000000000000000000000000000000000000000000000000000000004e50000000000000000000000000000000000000000000000000000000000000000000000000389800000000000000000000000000000000000000000000000000000000000000000000000013940000000000000000000000000000000000000000000000000000000000000000000000000e2600000000000000000000000000000000000000000000000000000000000000000000000004e500000000000000000006000000000000000000000000000000000000000000000000000003898000000000000000000c0c00000000000000000000000000,
    0x13940000000000000000016920000000000000000000000000000000000000000000000000000e260000000000000000012e700000000000000000000000000000000000000000000000000004e5000000000000000000b3d0000000000000000000000000000000000000000000000000000389800000000000000000300000000000000000000000000000000000000000000000000000013940000000000000000036c00000000000000000000000000000000000000000000000000000e2600000000000000002d3c000000000000000000000000000000000000000000000000000004e50000000000001861bb7c000000,
    0x38980000000000033c32d480000000000000000000000000000000000000000000000000000013940300000000059e1eef0000000000000000000000000000000000000000000000000000000e3fe480000000c406611700000000000000000000000000000000000000000000000000000004e911c0000001240998de0000000000000000000000000000000000000000000000000000000395e7c00000024406c49a000000000000000000000000000000000000000000000000000000012ef08000000242ff567a00000000000000000000000000000000000000000000000000000000f905000,
    0xcd50dab266000000000000000000000000000000000000000000000000000000004a20000001f4c688524a000000000000000000000000000000000000000000000000000000005120606002c624791bd800000000000000000000000000000000000000000000000000000000430d93900211e9f63ff180000000000000000000000000000000000000000000000000000001ab642408020b7d9449a480000000000000000000000000000000000000000000000000000003218d0fe8020faf829a18800000000000000000000000000000000000000000000000000000058c9f3010012fdad43b8c4000000000000000000000000000000000000000000,
    0x46f87e28000cb1b7712cf4000000000000000000000000000000000000000000000000000000218504600000bccff93098000000000000000000000000000000000000000000000000000000098feba8006467ff4f21080000000000000000000000000000000000000000000000000000005de96f1800f734603de20400000000000000000000000000000000000000000000000000000074a874f4016a5d5818a84400000000000000000000000000000000000000000000000000000027b1390a01e16b33ef3d88000000000000000000000000000000000000000000000000000000115f2bd200ab09720769300000000000000000000000,
    0x41410b200914af65b90400000000000000000000000000000000000000000000000000000001d28340100331b1c84de200000000000000000000000000000000000000000000000000000033a896fb501c56e4c11d9a000000000000000000000000000000000000000000000000000000714425b9a009006c4c1a0c000000000000000000000000000000000000000000000000000000abc4ceff400145b88a78580000000000000000000000000000000000000000000000000000008aef5476a0175ab6d1f7600000000000000000000000000000000000000000000000000000006de76af2f01d8bcdbf5d10000,
    0x1aac30406f00823ea791d500000000000000000000000000000000000000000000000000000030ef8d1017002ecb3a838e0000000000000000000000000000000000000000000000000000005995c76bc28029cdec52cc00000000000000000000000000000000000000000000000000000047a305d4b680748820d9c000000000000000000000000000000000000000000000000000000020ba46ae33000cd401c040000000000000000000000000000000000000000000000000000000c97f80ae760000a40121000000000000000000000000000000000000000000000000000000011ba19b,
    0xb4540000e3000d000000000000000000000000000000000000000000000000000000022137336b8600004f00260000000000000000000000000000000000000000000000000000000204beae3d44000033ffcc0000000000000000000000000000000000000000000000000000000108e1419e4c00000000000000000000000000000000000000000000000000000000000000000190abf1f899000000000000000000000000000000000000000000000000000000000000000002f4866d4f288000000000000000000000000000000000000000000000000000000000000000022713f779ec8000000000000000000000000000000000000000000000000000,
    0x70f48587ad880000000000000000000000000000000000000000000000000000000000000000e1114366247c00000000000000000000000000000000000000000000000000000000000000017e0cea0ba274000000000000000000000000000000000000000000000000000000000000000101ffb15408000000000000000000000000000000000000000000000000000000000000000001115c351cc21000000000000000000000000000000000000000000000000000000000000000010a15bd8268d000000000000000000000000000000000000000000000000000000000000000008c6f14f83ff00000000000000000000000000000000,
    0x3985dd032140000000000000000000000000000000000000000000000000000000000000000020af8984a2800000000000000000000000000000000000000000000000000000000000000000739b7e853b3000000000000000000000000000000000000000000000000000000000000000000bf479e6c2d000000000000000000000000000000000000000000000000000000000000000001273fb4e04200000000000000000000000000000000000000000000000000000000000000000395140e403c000000000000000000000000000000000000000000000000000000000000000003de00000000000000000000,
    0x37540000000000000000000000000000000000000000000000000000000000000000000000000108000000000000000000000000000000000000000000000000000000000000000000000000bdc0000000000000000000000000000000000000000000000000000000000000000000000000e79000000000000000000000000000000000000000000000000000000000000000000000000048d80000000000000000000000000000000000000000000000000000000000000000000000003078000000000000000000000000000000000000000000000000000000000000000000000000009]) <<< 4429,
  105010, 16549, 0, 0⟩

def t500 : Trial := ⟨500, ⟨304,303,570,241,534⟩, 152283, 141970, 7600, 44192,
    ⟨(-2,2), (2,-2), (-9,24), (297,-522)⟩⟩

def z500_1 : Snapshot := ⟨(pieces [0x30000000000000000000000000000000000000000000000000000000000000000000000012006180000000000000000000000000000000000000000000000000000000000000000000003cfff3000000000000000000000000000000000000000000000000000000000000000000000037003c8180000000000000000000000000,
    0x112068024000000000000000000000000000000000000000000000000000000000000000000010e008508000000000000000000000000000000000000000000000000000000000000000000c76c100bc80000000000000000000000000000000000000000000000000000000000000000012ca8debd02000000000000000000000000000000000000000000000000000000000000000002a685733ab60000000000000000000000000000000000000000000000000000000000000000046d2795a2e60000000000000000000000000000000000000000000000000000000000000000074dbf6cd24400000,
    0x39de2db5fce180000000000000000000000000000000000000000000000000000000000000002fe944760ec2400000000000000000000000000000000000000000000000000000000000000062c0c8d9f6a0e000000000000000000000000000000000000000000000000000000000000000b0b20c8010dca000000000000000000000000000000000000000000000000000000000000000af184e56662100000000000000000000000000000000000000000000000000000000000000005fb69bec619e400000000000000000000000000000000000000000000000000000000000,
    0x632b81375eb23a000000000000000000000000000000000000000000000000000000000000008063df2b0c8bc6000000000000000000000000000000000000000000000000000000000000011934611b79ef4200000000000000000000000000000000000000000000000000000000000001d726f2f8d17b6a00000000000000000000000000000000000000000000000000000000000018ae53c07edeeebc00000000000000000000000000000000000000000000000000000000000030a3c674489e540500000000000000000000000000000000000000000000000000000000000112a9ca3f339a5a59f80000000000000000000000000000000000000,
    0x348894b0fd7e2419304000000000000000000000000000000000000000000000000000000000588f17a554c8700fb82000000000000000000000000000000000000000000000000000000000437fb988fce2011964a00000000000000000000000000000000000000000000000000000000040cb2a710a88a2823b400000000000000000000000000000000000000000000000000000000041895b62ab03bb114ec00000000000000000000000000000000000000000000000000000000026364f288086cf08f0fe000000000000000000000000000000000000000000000000000000000a873c77f10e060190c10000000000000000,
    0xe84456aefc40c1620e0800000000000000000000000000000000000000000000000000000001cb861a6a4200018939280000000000000000000000000000000000000000000000000000000032031600240000764ed0000000000000000000000000000000000000000000000000000000000203b8b6240002a7d3b00000000000000000000000000000000000000000000000000000000001342266480003a43c3f8000000000000000000000000000000000000000000000000000000000d097d790000138643040000000000000000000000000000000000000000000000000000000fc3b6bb9200000c,
    0x588382000000000000000000000000000000000000000000000000000000109be12442000000624e4a00000000000000000000000000000000000000000000000000000023943c42810000001d93b4000000000000000000000000000000000000000000000000000000223d9705d1000000a9f4ec00000000000000000000000000000000000000000000000000000676ef06ef49000000e90f0fe0000000000000000000000000000000000000000000000000000cc4fe0ba0848000004e190c100000000000000000000000000000000000000000000000000016641e01848280000031620e08000000000000000000000000000000000000000000000000,
    0x135a3deea4e500000001893928000000000000000000000000000000000000000000000000000ae525edc42c00000000764ed00000000000000000000000000000000000000000000000000004214422e52800000002a7d3b0000000000000000000000000000000000000000000000000000e21812511a000000003a43c3f800000000000000000000000000000000000000000000000000e0b0d6d3168000000013864304000000000000000000000000000000000000000000000000008081bf6b78800000000c588382000000000000000000000000000000000000000000000000008c358eb00a0000000000624e4a000000000000000000000000000,
    0x105c0e5478b00000000001d93b4000000000000000000000000000000000000000000000000010defaaa9160000000000a9f4ec00000000000000000000000000000000000000000000000002d13d4d536a0000000000e90f0fe0000000000000000000000000000000000000000000000001a243212b0ce0000000004e190c1000000000000000000000000000000000000000000000000018366858b0400000000031620e0800000000000000000000000000000000000000000000000212d495f60dc000000000018939280000000000000000000000000000000000000000000000017b10fa2483100000000000764ed000000,
    0x13296d57cd5080000000002a7d3b000000000000000000000000000000000000000000000000b083f8c88a8880000000003a43c3f800000000000000000000000000000000000000000000012ac42289c5dc80000000001386430400000000000000000000000000000000000000000000013f38d0d0c4cc80000000000c588382000000000000000000000000000000000000000000000097b178a19f71000000000000624e4a0000000000000000000000000000000000000000000001449446531d700000000000001d93b400000000000000000000000000000000000000000000018c9a75890c3f00,
    0xa9f4ec000000000000000000000000000000000000000000000117d501e84560000000000000e90f0fe00000000000000000000000000000000000000000000128d3341884800000000000004e190c1000000000000000000000000000000000000000000001140de2a9168000000000000031620e08000000000000000000000000000000000000000000011a64bcde03000000000000000189392800000000000000000000000000000000000000000000aacc3d80060000000000000000764ed0000000000000000000000000000000000000000000008f180400000000000000000002a7d3b000000000000000000000000000000000000000,
    0x1c0cf2000000000000000000003a43c3f80000000000000000000000000000000000000000001c08000000000000000000000013864304000000000000000000000000000000000000000000084000000000000000000000000c5883820000000000000000000000000000000000000000000780000000000000000000000000624e4a00000000000000000000000000000000000000000000000000000000000000000000001d93b40000000000000000000000000000000000000000000000000000000000000000000000a9f4ec0000000000000000000000000000000000000000000000000000000000000000000000e90f0fe0000000000000000,
    0x4e190c100000000000000000000000000000000000000000000000000000000000000000000031620e0800000000000000000000000000000000000000000000000000000000000000000000018939280000000000000000000000000000000000000000000000000000000000000000000000764ed00000000000000000000000000000000000000000000000000000000000000000000002a7d3b00000000000000000000000000000000000000000000000000000000000000000000003a43c3f80000000000000000000000000000000000000000000000000000000000000000000013,
    0x864304000000000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000000000624e4a00000000000000000000000000000000000000000000000000000000000000000000001d93b40000000000000000000000000000000000000000000000000000000000000000000000a9f4ec0000000000000000000000000000000000000000000000000000000000000000000000e90f0fe0000000000000000000000000000000000000000000000000000000000000000000004e190c10000000000000000000000000000000000000000000000000,
    0x31620e0800000000000000000000000000000000000000000000000000000000000000000000018939280000000000000000000000000000000000000000000000000000000000000000000000764ed00000000000000000000000000000000000000000000000000000000000000000000002a7d3b00000000000000000000000000000000000000000000000000000000000000000000003a43c3f80000000000000000000000000000000000000000000000000000000000000000000013864304000000000000000000000000000000000000000000000000000000000000000000000c588382000000000000000000000000000,
    0x624e4a00000000000000000000000000000000000000000000000000000000000000000000001d93b40000000000000000000000000000000000000000000000000000000000000000000000a9f4ec0000000000000000000000000000000000000000000000000000000000000000000000e90f0fe0000000000000000000000000000000000000000000000000000000000000000000004e190c100000000000000000000000000000000000000000000000000000000000000000000031620e08000000000000000000000000000000000000000000000000000000000000000000000189392800000,
    0x764ed00000000000000000000000000000000000000000000000000000000000000000000002a7d3b00000000000000000000000000000000000000000000000000000000000000000000003a43c3f80000000000000000000000000000000000000000000000000000000000000000000013864304000000000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000000000624e4a000000000000000000000000000000000000000000000000000000000000,
    0x1d93b40000000000000000000000000000000000000000000000000000000000000000000000a9f4ec0000000000000000000000000000000000000000000000000000000000000000000000e90f0f80000000000000000000000000000000000000000000000000000000000000000000004e190c400000000000000000000000000000000000000000000000000000000000000000000031620ee600000000000000000000000000000000000000000000000000000000000000000000018939a9c000000000000000000000000000000000000000000000000000000000000000000000764f7380000000000000000000000000000000000000,
    0x2a7d1028000000000000000000000000000000000000000000000000000000000000000000003a423e520000000000000000000000000000000000000000000000000000000000000000000013914e87000000000000000000000000000000000000000000000000000000000000000000000c08814500000000000000000000000000000000000000000000000000000000000000000000000454b8000000000000000000000000000000000000000000000000000000000000000000000002277a0000000000000000000000000000000000000000000000000000000000000000000000011c3900000000000000000,
    0x10f19000000000000000000000000000000000000000000000000000000000000000000000001d8520000000000000000000000000000000000000000000000000000000000000000000000012aac00000000000000000000000000000000000000000000000000000000000000000000000146a0000000000000000000000000000000000000000000000000000000000000000000000000b34000000000000000000000000000000000000000000000000000000000000000000000000049800000000000000000000000000000000000000000000000000000000000000000000000003]) <<< 129091,
  149883, 130310, 0, 1⟩

def t769 : Trial := ⟨769, ⟨304,304,223,148,72⟩, 12276, 1367, 19152, 35169,
    ⟨(2,2), (-2,-2), (139,96), (-8,-25)⟩⟩

def z769_1 : Snapshot := ⟨(pieces [0x1800000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000000000000000000000000000000000000532800000180000000000000000000000000000000000000000000000000000000000000,
    0x810ff00ffe400000000000000000000000000000000000000000000000000000000000000006f65ca6100020000000000000000000000000000000000000000000000000000000000000000f934f5d2020a000000000000000000000000000000000000000000000000000000000000000177aaa8789bdc000000000000000000000000000000000000000000000000000000000000000133ca13ca6e6b0000000000000000000000000000000000000000000000000000000000000000aa073e6bc2be600000000000000000000000000000000000000000000000000000000000000007ff48724d9fd0000000000000000000000000000000000000000,
    0x11657ec0b8b6b78000000000000000000000000000000000000000000000000000000000000018a3018d484edd800000000000000000000000000000000000000000000000000000000000000bf6ef303d5b02800000000000000000000000000000000000000000000000000000000000000224686d0d53b640000000000000000000000000000000000000000000000000000000000000153d5841a7a6c7400000000000000000000000000000000000000000000000000000000000001d0f7289d31a958000000000000000000000000000000000000000000000000000000000000008c6e51b25648700000000000000000000,
    0x7fc1ab0ed26b400000000000000000000000000000000000000000000000000000000000000001f7597a075d200000000000000000000000000000000000000000000000000000000000000001c1b699e916700000000000000000000000000000000000000000000000000000000000000001c11abfe5f3100000000000000000000000000000000000000000000000000000000000000001202a83ff9e800000000000000000000000000000000000000000000000000000000000000000be558767c69800000000000000000000000000000000000000000000000000000000000000006906eb95dfa,
    0x400000000000000000000000000000000000000000000000000000000000000001a9e12a0af8200000000000000000000000000000000000000000000000000000000000000002c99a184f682000000000000000000000000000000000000000000000000000000000000000020a4038cbc4200000000000000000000000000000000000000000000000000000000000000002182c64e231a000000000000000000000000000000000000000000000000000000000000000046c856b7197c000000000000000000000000000000000000000000000000000000000000000086110fcc55980000000000000000000000000000000000000000000000000000000,
    0x81915640120000000000000000000000000000000000000000000000000000000000000000008223cfb912000000000000000000000000000000000000000000000000000000000000000000843cf801240000000000000000000000000000000000000000000000000000000000000000008806ba0d1800000000000000000000000000000000000000000000000000000000000000001f00c12b3f0000000000000000000000000000000000000000000000000000000000000000002c1aab03f70000000000000000000000000000000000000000000000000000000000000000310e4fc4494f000000000000000000000000000000000000000,
    0x664284c09e5b0000000000000000000000000000000000000000000000000000000000000008320671cd401d000000000000000000000000000000000000000000000000000000000000000fe3721ad2d796000000000000000000000000000000000000000000000000000000000000000947b1ad6a901c0000000000000000000000000000000000000000000000000000000000000076dfe080fe7f930000000000000000000000000000000000000000000000000000000000000299a6588e79c06c8000000000000000000000000000000000000000000000000000000000000755a42efb49d6904000000000000000000,
    0x7163d501051542040000000000000000000000000000000000000000000000000000000000005e3d7387e6ab4e04000000000000000000000000000000000000000000000000000000000000406b3ce68a8b9344000000000000000000000000000000000000000000000000000000000000254bb04af8a990fc0000000000000000000000000000000000000000000000000000000000001ace01715a7d1cb400000000000000000000000000000000000000000000000000000000000007d4b7961abc46a00000000000000000000000000000000000000000000000000000000000002f1ebadf52be0a,
    0x88000000000000000000000000000000000000000000000000000000000000352335972ba4104400000000000000000000000000000000000000000000000000000000000019a4fa6a74b61434000000000000000000000000000000000000000000000000000000000001ed8d0948322518980000000000000000000000000000000000000000000000000000000000034e3a2f9d850a5d3000000000000000000000000000000000000000000000000000000000000579674d277e1c40000000000000000000000000000000000000000000000000000000000000047d3ac6ee21d1da00000000000000000000000000000000000000000000000000000000,
    0x5f72bd623601ae400000000000000000000000000000000000000000000000000000000000007b60e55775dcc2400000000000000000000000000000000000000000000000000000000000007ab3d72fafb1be800000000000000000000000000000000000000000000000000000000000009db083aa8538f6800000000000000000000000000000000000000000000000000000000000010469a633d3a7fe8000000000000000000000000000000000000000000000000000000000000107bf994c55629a800000000000000000000000000000000000000000000000000000000000008e3a191bffa97fa000000000000000000000000000000000000,
    0x487b3656a48d1270000000000000000000000000000000000000000000000000000000000000297affb72d058a70000000000000000000000000000000000000000000000000000000000000249e6825d913e3a00000000000000000000000000000000000000000000000000000000000002919428e3bdb82200000000000000000000000000000000000000000000000000000000000002181cb9c88a0711000000000000000000000000000000000000000000000000000000000000022cc2bc637bb88d000000000000000000000000000000000000000000000000000000000000014d9ad74255f9260000000000000000,
    0x10bb593cbcfbecc0000000000000000000000000000000000000000000000000000000000000387471046341300000000000000000000000000000000000000000000000000000000000000039da2202408e0800000000000000000000000000000000000000000000000000000000000000112c25092105e8000000000000000000000000000000000000000000000000000000000000000f33c3f080c1300000000000000000000000000000000000000000000000000000000000000000600001cc0e60000000000000000000000000000000000000000000000000000000000000000000000033f]) <<< 5335,
  25102, 6259, 1, 0⟩

def t748 : Trial := ⟨748, ⟨160,159,590,30,36⟩, 602, 2555, 10240, 32334,
    ⟨(-2,2), (-2,-2), (-525,541), (37,-21)⟩⟩

def z748_1 : Snapshot := ⟨(pieces [0x6600000000000000000000000000000000000000f90000000000000000000000000000000000000163800000000000000000000000000000000000034f80000000000000000000000000000000000005d100000000000000000000,
    0xc8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e000000000000000,
    0x16c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c40000000000,
    0x32380000000000000000000000000000000000005b10000000000000000000000000000000000000d5e00000000000000000000000000000000000017b40000000000000000000000000000000000001d780000000000000000000000000000000000007520000000000000000000000000000000000000b4a00000000000000000000000000000000000017f180000000000000000000000000000000000026f3800000000000000000000000000000000000455d00000000000000000000000000000000000081d100000000000000000000000000000000000086c08000000000000000000000000000000000005d728000,
    0xac8d00000000000000000000000000000000000155f4000000000000000000000000000000000003281e000000000000000000000000000000000005b15a00000000000000000000000000000000000c8e0c000000000000000000000000000000000016c418000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e,
    0x16c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000,
    0x16c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c4000000000000000000000000000000,
    0x32380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000,
    0x5b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b1000000000000000000000,
    0xc8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e0000000000000000,
    0x16c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000,
    0x32380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c40000000000000000000000000000000000003238000000,
    0x5b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b100,
    0xc8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000,
    0xc8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000,
    0x16c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c4000000000000000000000000000,
    0x32380000000000000000000000000000000000005b10000000000000000000000000000000000000c8e00000000000000000000000000000000000016c400000000000000000000000000000000000032380000000000000000000003000000000000005b10000000000000000000061c80030000000000c8e0000000000000000000b781dffc80000000016c400000000000000000016641600040000000032380000000000000000002788a40114000000005b1000000000000000000022788c01b800000000c8e000000000000000000029d50b59d6000000016c40000000000000000000291d31ca3cc00000032380000000000000000000159,
    0xa0155fb8000005b100000000000000000000053677ffa6e400000c8e000000000000000000000747488f5bce000016c4000000000000000000000e7d9f27206a000032380000000000000000000001db1e823680001fdb1000000000000000000000004cebfd78e8002048e000000000000000000000012fcf5d423801006c400000000000000000000005759191606fe1c11380000000000000000000000b8748cb52ebd2b3390000000000000000000000087b9a02d9f1f09efe0000000000000000000000084ab2c6b0a1e3f564000000000000000000000008a708605e3e311d96600000000000000000000004abd6273f491f3c3290000000000000000,
    0x2de429db3eeb42fae380000000000000000000006b1fae5adb0ae8811780000000000000000000011e05e1c169db0abf5f8000000000000000000001d6924a6db806eb6a954000000000000000000000cc7ac34357c25d160b400000000000000000000011eaf45d8b8d37f9d98000000000000000000000fb633fe670ecd2850b0000000000000000000000e24e5da0989ab4bc3e0000000000000000000000b7c2b813f28cfeb5d70000000000000000000000985b0ee7ae181f1ea20000000000000000000000bc586165a1db26ae6600000000000000000000008e7c5d43a211486b748000000000000000000000508fe30c543a1cee5e40000000,
    0x42cca61b9f15e821db4000000000000000000000e1c09a497f34216e708000000000000000000000e04061e6fcfb15bd22000000000000000000000042000009008d370b3300000000000000000000003c0000053bf84e057d000000000000000000000000000003e5d50de3fc0000000000000000000000000000003ce6ab8c4c0000000000000000000000000000002b157aae380000000000000000000000000000003da1b7ea20000000000000000000000000000000390ccfe040000000000000000000000000000000b3c3345b800000000000000000000000000000012bd83ee80000000000000000000000000000000070021fbc00,
    0x137ac30b400000000000000000000000000000001a7f00018000000000000000000000000000000005a30003000000000000000000000000000000000d290000000000000000000000000000000000005ad0800000000000000000000000000000000000a662800000000000000000000000000000000000809d0000000000000000000000000000000000004f3e0000000000000000000000000000000000001188000000000000000000000000000000000000a704000000000000000000000000000000000000e304000000000000000000000000000000000000490800000000000000000000000000000000000033f]) <<< 1613,
  42658, 9643, 0, 1⟩

-- Separate kernel checks in one ordered sequence, largest runs first.
set_option maxRecDepth 60000 in
set_option maxHeartbeats 600000000 in
lemma table : covers 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107 := by
  -- (7,-38), N = 72645
  have c138 : covers (1 <<< 138) :=
    three s304_7936 t138 z138_1 z138_2 10816 21445 s304_7936_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (29,-14), N = 72669
  have c645 : covers (1 <<< 645) :=
    three s304_2560 t645 z645_1 z645_2 11712 23261 s304_2560_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (23,-38), N = 60599
  have c498 : covers (1 <<< 498) :=
    two s304_7936 t498 z498_1 13184 26295 s304_7936_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (29,34), N = 54611
  have c669 : covers (1 <<< 669) :=
    two s160_10176 t669 z669_1 11136 22163 s160_10176_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (41,-26), N = 52714
  have c909 : covers (1 <<< 909) :=
    two s304_7936 t909 z909_1 11200 22378 s304_7936_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (23,-34), N = 50848
  have c500 : covers (1 <<< 500) :=
    two s304_6656 t500 z500_1 11072 22048 s304_6656_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (35,-36), N = 43105
  have c769 : covers (1 <<< 769) :=
    two s304_7936 t769 z769_1 8832 17505 s304_7936_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (33,12), N = 38990
  have c748 : covers (1 <<< 748) :=
    two s160_6656 t748 z748_1 8128 16078 s160_6656_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  -- (21,-32), N = 36665
  have c456 : covers (1 <<< 456) :=
    leaf s160_4992 ⟨456, ⟨160,161,544,32,520⟩, 78600, 73501, 3520, 31673,
      ⟨(-2,-2), (-2,-2), (-423,-507), (-16,-19)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (23,-44), N = 36643
  have c495 : covers (1 <<< 495) :=
    leaf s304_8960 ⟨495, ⟨304,305,533,39,505⟩, 144304, 130951, 7904, 27683,
      ⟨(2,2), (-2,-2), (40,-52), (-519,-491)⟩⟩ s304_8960_ok (by decide +kernel)

  -- (9,-18), N = 31607
  have c193 : covers (1 <<< 193) :=
    leaf s160_0 ⟨193, ⟨160,161,390,62,346⟩, 50616, 47745, 3680, 31607,
      ⟨(-2,-2), (-2,-2), (-262,-333), (-19,16)⟩⟩ s160_0_ok (by decide +kernel)

  -- (23,30), N = 37392
  have c532 : covers (1 <<< 532) :=
    leaf s160_10176 ⟨532, ⟨160,161,608,62,530⟩, 80240, 85063, 3840, 27216,
      ⟨(-2,-2), (2,-2), (-540,-517), (44,6)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,36), N = 37055
  have c85 : covers (1 <<< 85) :=
    leaf s160_8960 ⟨85, ⟨160,161,541,72,477⟩, 71717, 77480, 3040, 28095,
      ⟨(-2,-2), (2,2), (-524,-463), (33,8)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (17,22), N = 29924
  have c393 : covers (1 <<< 393) :=
    leaf s304_2560 ⟨393, ⟨304,303,404,48,343⟩, 94217, 100922, 7600, 27364,
      ⟨(2,-2), (2,-2), (14,-14), (374,-331)⟩⟩ s304_2560_ok (by decide +kernel)

  -- (13,-18), N = 31121
  have c283 : covers (1 <<< 283) :=
    leaf s160_0 ⟨283, ⟨160,161,304,52,56⟩, 3916, 1049, 3680, 31121,
      ⟨(2,2), (-2,-2), (290,233), (-2,-31)⟩⟩ s160_0_ok (by decide +kernel)

  -- (29,-32), N = 33125
  have c636 : covers (1 <<< 636) :=
    leaf s304_6656 ⟨636, ⟨304,305,396,46,348⟩, 96426, 86727, 7600, 26469,
      ⟨(-2,-2), (2,-2), (-291,-336), (54,-52)⟩⟩ s304_6656_ok (by decide +kernel)

  -- (9,-40), N = 35807
  have c182 : covers (1 <<< 182) :=
    leaf s160_8960 ⟨182, ⟨160,161,517,39,489⟩, 73616, 67225, 3360, 26847,
      ⟨(2,2), (-2,-2), (30,-44), (-503,-475)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (17,-36), N = 31957
  have c364 : covers (1 <<< 364) :=
    leaf s304_6656 ⟨364, ⟨304,305,398,73,357⟩, 99198, 88271, 7904, 25301,
      ⟨(-2,-2), (-2,-2), (-31,29), (-361,-345)⟩⟩ s304_6656_ok (by decide +kernel)

  -- (13,-34), N = 30320
  have c275 : covers (1 <<< 275) :=
    leaf s304_6656 ⟨275, ⟨304,305,409,73,365⟩, 101638, 91315, 6992, 23664,
      ⟨(-2,2), (-2,-2), (-23,32), (-267,-351)⟩⟩ s304_6656_ok (by decide +kernel)

  -- (37,-4), N = 22810
  have c830 : covers (1 <<< 830) :=
    leaf s304_4992 ⟨830, ⟨304,305,259,114,200⟩, 51354, 50175, 19760, 17818,
      ⟨(-2,2), (-2,2), (-212,-179), (-49,46)⟩⟩ s304_4992_ok (by decide +kernel)

  -- (29,-24), N = 26948
  have c640 : covers (1 <<< 640) :=
    leaf s160_4992 ⟨640, ⟨160,159,405,48,374⟩, 54362, 50551, 3840, 21956,
      ⟨(2,-2), (2,-2), (10,-46), (373,-362)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (47,12), N = 31180
  have c1063 : covers (1 <<< 1063) :=
    leaf s160_10176 ⟨1063, ⟨160,161,466,39,411⟩, 61058, 63025, 3520, 21004,
      ⟨(-2,-2), (-2,-2), (-420,-397), (49,-22)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (35,2), N = 27605
  have c788 : covers (1 <<< 788) :=
    leaf s160_4992 ⟨788, ⟨160,161,350,49,314⟩, 45451, 45806, 3360, 22613,
      ⟨(2,-2), (-2,-2), (25,-20), (-308,-300)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (47,22), N = 30541
  have c1068 : covers (1 <<< 1068) :=
    leaf s160_10176 ⟨1068, ⟨160,161,468,39,399⟩, 59126, 62693, 3360, 20365,
      ⟨(-2,-2), (2,2), (-408,-385), (78,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (23,22), N = 25762
  have c528 : covers (1 <<< 528) :=
    leaf s160_2560 ⟨528, ⟨160,159,233,21,36⟩, 593, 4136, 3840, 23202,
      ⟨(-2,2), (-2,2), (16,65), (-173,184)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (13,-28), N = 24664
  have c278 : covers (1 <<< 278) :=
    leaf s160_4992 ⟨278, ⟨160,159,298,34,64⟩, 5058, 591, 6880, 19672,
      ⟨(-2,2), (-2,2), (-93,98), (-206,222)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (21,16), N = 22210
  have c480 : covers (1 <<< 480) :=
    leaf s160_0 ⟨480, ⟨160,159,219,41,36⟩, 613, 3194, 3200, 22210,
      ⟨(-2,2), (2,-2), (-144,171), (31,-5)⟩⟩ s160_0_ok (by decide +kernel)

  -- (15,-22), N = 21205
  have c326 : covers (1 <<< 326) :=
    leaf s160_2560 ⟨326, ⟨160,161,400,51,58⟩, 4237, 732, 4320, 18645,
      ⟨(2,2), (2,2), (35,19), (369,328)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (33,22), N = 27705
  have c753 : covers (1 <<< 753) :=
    leaf s304_7936 ⟨753, ⟨304,303,242,65,194⟩, 49087, 55808, 6384, 19769,
      ⟨(2,-2), (-2,-2), (235,-184), (-4,-43)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (39,16), N = 28660
  have c885 : covers (1 <<< 885) :=
    leaf s160_10176 ⟨885, ⟨160,161,424,39,362⟩, 53169, 55768, 3840, 18484,
      ⟨(-2,-2), (-2,-2), (-372,-349), (35,-24)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (33,-10), N = 24539
  have c737 : covers (1 <<< 737) :=
    leaf s160_4992 ⟨737, ⟨160,161,338,52,311⟩, 44971, 43404, 3040, 19547,
      ⟨(-2,-2), (2,2), (-258,-299), (61,-12)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (33,-14), N = 24279
  have c735 : covers (1 <<< 735) :=
    leaf s160_4992 ⟨735, ⟨160,161,340,52,313⟩, 45293, 43086, 2880, 19287,
      ⟨(-2,-2), (2,2), (-256,-300), (61,-16)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (1,18), N = 20285
  have c31 : covers (1 <<< 31) :=
    leaf s160_0 ⟨31, ⟨160,159,182,35,36⟩, 607, 3488, 4000, 20285,
      ⟨(-2,2), (2,-2), (-91,134), (8,-8)⟩⟩ s160_0_ok (by decide +kernel)

  -- (33,-36), N = 24505
  have c724 : covers (1 <<< 724) :=
    leaf s304_7936 ⟨724, ⟨304,305,307,39,279⟩, 75374, 64463, 6688, 16569,
      ⟨(-2,-2), (-2,-2), (-288,-265), (52,-53)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (25,-30), N = 21958
  have c547 : covers (1 <<< 547) :=
    leaf s304_4992 ⟨547, ⟨304,305,285,52,258⟩, 68982, 59887, 6080, 16966,
      ⟨(-2,-2), (2,2), (-187,-246), (18,-7)⟩⟩ s304_4992_ok (by decide +kernel)

  -- (47,8), N = 26589
  have c1061 : covers (1 <<< 1061) :=
    leaf s160_10176 ⟨1061, ⟨160,161,374,39,323⟩, 46890, 48217, 4320, 16413,
      ⟨(-2,-2), (-2,-2), (-332,-309), (16,-17)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,20), N = 17460
  have c32 : covers (1 <<< 32) :=
    leaf s160_0 ⟨32, ⟨160,159,302,14,255⟩, 35407, 38608, 3840, 17460,
      ⟨(-2,2), (2,-2), (-1,28), (259,-245)⟩⟩ s160_0_ok (by decide +kernel)

  -- (31,-28), N = 23883
  have c683 : covers (1 <<< 683) :=
    leaf s160_4992 ⟨683, ⟨160,159,172,38,64⟩, 5062, 613, 4160, 18891,
      ⟨(2,2), (-2,2), (56,28), (-88,95)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (17,-34), N = 22724
  have c365 : covers (1 <<< 365) :=
    leaf s304_6656 ⟨365, ⟨304,305,233,60,70⟩, 11650, 1331, 8208, 16068,
      ⟨(2,2), (-2,-2), (169,150), (-1,-20)⟩⟩ s304_6656_ok (by decide +kernel)

  -- (25,20), N = 19405
  have c572 : covers (1 <<< 572) :=
    leaf s160_2560 ⟨572, ⟨160,161,329,36,261⟩, 36905, 40130, 3520, 16845,
      ⟨(-2,-2), (2,2), (-212,-248), (70,37)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (35,38), N = 27686
  have c806 : covers (1 <<< 806) :=
    leaf s160_10176 ⟨806, ⟨160,161,238,72,149⟩, 18909, 25024, 4160, 17510,
      ⟨(-2,-2), (-2,2), (-150,-135), (23,77)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (39,0), N = 24501
  have c877 : covers (1 <<< 877) :=
    leaf s160_6656 ⟨877, ⟨160,159,206,28,36⟩, 600, 639, 3680, 17845,
      ⟨(-2,-2), (-2,2), (-17,7), (-108,157)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (33,14), N = 24814
  have c749 : covers (1 <<< 749) :=
    leaf s160_6656 ⟨749, ⟨160,160,172,63,121⟩, 14271, 16544, 3840, 18158,
      ⟨(-2,2), (-2,-2), (-12,39), (-51,-107)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (43,18), N = 25730
  have c976 : covers (1 <<< 976) :=
    leaf s160_10176 ⟨976, ⟨160,161,363,39,305⟩, 43992, 46915, 4160, 15554,
      ⟨(-2,-2), (2,-2), (-316,-293), (25,-19)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (33,-16), N = 21706
  have c734 : covers (1 <<< 734) :=
    leaf s160_4992 ⟨734, ⟨160,161,292,52,265⟩, 37565, 35038, 3360, 16714,
      ⟨(-2,-2), (2,2), (-206,-253), (28,3)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (31,-18), N = 21458
  have c688 : covers (1 <<< 688) :=
    leaf s160_4992 ⟨688, ⟨160,161,292,52,265⟩, 37565, 34716, 3680, 16466,
      ⟨(-2,-2), (2,2), (-206,-253), (26,1)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (9,20), N = 19109
  have c212 : covers (1 <<< 212) :=
    leaf s160_0 ⟨212, ⟨160,160,129,57,84⟩, 8345, 11554, 3040, 19109,
      ⟨(2,2), (2,-2), (29,6), (22,-74)⟩⟩ s160_0_ok (by decide +kernel)

  -- (33,-20), N = 21474
  have c732 : covers (1 <<< 732) :=
    leaf s160_4992 ⟨732, ⟨160,161,292,52,265⟩, 37565, 34398, 3520, 16482,
      ⟨(-2,-2), (2,2), (-202,-253), (24,-1)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (31,-22), N = 21354
  have c686 : covers (1 <<< 686) :=
    leaf s160_4992 ⟨686, ⟨160,161,292,52,265⟩, 37565, 34076, 3520, 16362,
      ⟨(-2,-2), (2,2), (-202,-253), (22,-3)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (29,-20), N = 21346
  have c642 : covers (1 <<< 642) :=
    leaf s160_4992 ⟨642, ⟨160,161,292,52,265⟩, 37565, 34394, 3520, 16354,
      ⟨(-2,-2), (2,2), (-206,-253), (24,-1)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (29,-26), N = 21150
  have c639 : covers (1 <<< 639) :=
    leaf s160_4992 ⟨639, ⟨160,161,292,52,265⟩, 37565, 33434, 3360, 16158,
      ⟨(-2,-2), (2,2), (-200,-253), (18,-7)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (35,8), N = 25375
  have c791 : covers (1 <<< 791) :=
    leaf s160_6656 ⟨791, ⟨160,160,85,34,36⟩, 642, 1957, 4000, 18719,
      ⟨(2,-2), (-2,-2), (14,-18), (-23,-4)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (33,2), N = 20858
  have c743 : covers (1 <<< 743) :=
    leaf s160_4992 ⟨743, ⟨160,161,263,52,228⟩, 31608, 31961, 3520, 15866,
      ⟨(-2,-2), (2,2), (-186,-215), (-14,21)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (35,22), N = 24648
  have c798 : covers (1 <<< 798) :=
    leaf s160_10176 ⟨798, ⟨160,161,348,39,285⟩, 40772, 44327, 4000, 14472,
      ⟨(-2,-2), (-2,-2), (-296,-272), (31,-18)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (35,18), N = 22412
  have c796 : covers (1 <<< 796) :=
    leaf s160_6656 ⟨796, ⟨160,161,240,52,36⟩, 696, 3611, 3680, 15756,
      ⟨(2,2), (2,-2), (216,190), (3,-26)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (3,20), N = 15546
  have c77 : covers (1 <<< 77) :=
    leaf s160_0 ⟨77, ⟨160,161,259,57,192⟩, 25817, 29020, 3040, 15546,
      ⟨(-2,2), (-2,-2), (18,55), (-182,-180)⟩⟩ s160_0_ok (by decide +kernel)

  -- (37,12), N = 24188
  have c838 : covers (1 <<< 838) :=
    leaf s160_6656 ⟨838, ⟨160,160,94,21,36⟩, 629, 2586, 3360, 17532,
      ⟨(2,2), (2,2), (38,44), (62,44)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (25,-2), N = 15578
  have c561 : covers (1 <<< 561) :=
    leaf s160_0 ⟨561, ⟨160,159,199,41,164⟩, 20965, 20670, 3040, 15578,
      ⟨(2,-2), (-2,2), (204,-153), (7,17)⟩⟩ s160_0_ok (by decide +kernel)

  -- (43,-6), N = 24110
  have c964 : covers (1 <<< 964) :=
    leaf s160_9600 ⟨964, ⟨160,159,220,74,42⟩, 1600, 683, 4320, 14510,
      ⟨(2,-2), (-2,2), (0,-29), (-114,167)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (25,-12), N = 16857
  have c556 : covers (1 <<< 556) :=
    leaf s160_2560 ⟨556, ⟨160,161,237,39,48⟩, 2615, 720, 4320, 14297,
      ⟨(-2,2), (2,2), (-19,4), (219,175)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (37,4), N = 21302
  have c834 : covers (1 <<< 834) :=
    leaf s160_6656 ⟨834, ⟨160,159,227,26,36⟩, 598, 1275, 3200, 14646,
      ⟨(2,-2), (-2,2), (40,-3), (-179,178)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (47,-20), N = 22471
  have c1047 : covers (1 <<< 1047) :=
    leaf s304_9984 ⟨1047, ⟨304,305,271,39,243⟩, 64394, 58361, 6688, 12487,
      ⟨(-2,-2), (-2,-2), (-254,-230), (27,-34)⟩⟩ s304_9984_ok (by decide +kernel)

  -- (47,4), N = 23084
  have c1059 : covers (1 <<< 1059) :=
    leaf s160_10176 ⟨1059, ⟨160,161,302,39,255⟩, 35942, 36629, 3360, 12908,
      ⟨(-2,-2), (-2,-2), (-266,-242), (61,-18)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (37,-28), N = 19300
  have c818 : covers (1 <<< 818) :=
    leaf s160_4992 ⟨818, ⟨160,160,160,20,64⟩, 5108, 665, 3200, 14308,
      ⟨(-2,-2), (2,2), (14,-28), (94,82)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (25,-14), N = 17310
  have c555 : covers (1 <<< 555) :=
    leaf s160_2560 ⟨555, ⟨160,160,105,40,50⟩, 2888, 673, 3680, 14750,
      ⟨(2,-2), (-2,2), (-16,-37), (5,42)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (45,10), N = 22634
  have c1017 : covers (1 <<< 1017) :=
    leaf s160_10176 ⟨1017, ⟨160,161,308,39,247⟩, 34654, 36299, 3360, 12458,
      ⟨(-2,-2), (-2,2), (-256,-233), (33,49)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (41,2), N = 20447
  have c923 : covers (1 <<< 923) :=
    leaf s160_6656 ⟨923, ⟨160,161,168,31,129⟩, 15648, 16009, 3520, 13791,
      ⟨(-2,2), (-2,-2), (16,21), (-41,-117)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (23,-30), N = 18082
  have c502 : covers (1 <<< 502) :=
    leaf s160_4992 ⟨502, ⟨160,161,223,31,66⟩, 5505, 728, 3520, 13090,
      ⟨(2,2), (2,-2), (159,144), (47,-49)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (27,28), N = 22052
  have c621 : covers (1 <<< 621) :=
    leaf s160_10176 ⟨621, ⟨160,161,312,66,235⟩, 32749, 37256, 2880, 11876,
      ⟨(-2,-2), (2,2), (-246,-222), (28,64)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (45,-18), N = 21597
  have c1003 : covers (1 <<< 1003) :=
    leaf s160_9984 ⟨1003, ⟨160,161,257,39,227⟩, 31434, 28599, 4480, 11613,
      ⟨(-2,-2), (-2,-2), (-236,-213), (64,-35)⟩⟩ s160_9984_ok (by decide +kernel)

  -- (23,-28), N = 16672
  have c503 : covers (1 <<< 503) :=
    leaf s160_4992 ⟨503, ⟨160,159,265,41,241⟩, 33208, 28751, 3360, 11680,
      ⟨(2,-2), (-2,-2), (231,-230), (-15,-10)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (29,18), N = 17397
  have c661 : covers (1 <<< 661) :=
    leaf s160_4992 ⟨661, ⟨160,159,179,29,134⟩, 16183, 19092, 3200, 12405,
      ⟨(2,-2), (-2,-2), (118,-122), (-30,19)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (37,18), N = 18764
  have c841 : covers (1 <<< 841) :=
    leaf s160_6656 ⟨841, ⟨160,159,178,29,36⟩, 601, 3518, 3040, 12108,
      ⟨(-2,-2), (-2,2), (10,-20), (-112,129)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (25,-28), N = 16698
  have c548 : covers (1 <<< 548) :=
    leaf s160_4992 ⟨548, ⟨160,161,183,40,154⟩, 19682, 15227, 3360, 11706,
      ⟨(2,-2), (-2,-2), (43,-37), (-140,-140)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (29,-12), N = 14488
  have c646 : covers (1 <<< 646) :=
    leaf s160_2560 ⟨646, ⟨160,161,134,46,48⟩, 2622, 731, 3040, 11928,
      ⟨(2,2), (-2,2), (122,72), (-6,22)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (45,-24), N = 19820
  have c1000 : covers (1 <<< 1000) :=
    leaf s304_9600 ⟨1000, ⟨304,305,220,39,192⟩, 48839, 41588, 5472, 10220,
      ⟨(-2,-2), (-2,-2), (-202,-179), (61,-44)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (31,-38), N = 18338
  have c678 : covers (1 <<< 678) :=
    leaf s160_7936 ⟨678, ⟨160,159,231,33,203⟩, 27158, 21109, 4320, 10402,
      ⟨(2,-2), (2,2), (179,-191), (28,-1)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (9,-4), N = 11395
  have c200 : covers (1 <<< 200) :=
    leaf s160_0 ⟨200, ⟨160,161,164,53,133⟩, 16314, 15683, 3040, 11395,
      ⟨(2,2), (-2,-2), (14,16), (-117,-119)⟩⟩ s160_0_ok (by decide +kernel)

  -- (13,-44), N = 18978
  have c270 : covers (1 <<< 270) :=
    leaf s160_8960 ⟨270, ⟨160,161,203,39,175⟩, 23062, 16035, 3840, 10018,
      ⟨(-2,-2), (-2,-2), (-186,-163), (27,-67)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (41,18), N = 19734
  have c931 : covers (1 <<< 931) :=
    leaf s160_10176 ⟨931, ⟨160,161,260,46,191⟩, 25645, 28566, 3840, 9558,
      ⟨(-2,-2), (-2,2), (-200,-177), (29,57)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (43,-2), N = 19474
  have c966 : covers (1 <<< 966) :=
    leaf s160_9600 ⟨966, ⟨160,161,217,39,185⟩, 24672, 24395, 3520, 9874,
      ⟨(-2,-2), (-2,-2), (-196,-173), (55,-27)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (43,14), N = 20294
  have c974 : covers (1 <<< 974) :=
    leaf s160_10176 ⟨974, ⟨160,161,149,42,84⟩, 8414, 10697, 3840, 10118,
      ⟨(2,-2), (-2,2), (16,-32), (31,53)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (23,-24), N = 12760
  have c505 : covers (1 <<< 505) :=
    leaf s160_2560 ⟨505, ⟨160,160,117,25,83⟩, 8153, 4336, 3520, 10200,
      ⟨(-2,2), (-2,-2), (-2,20), (15,-69)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (35,-28), N = 15329
  have c773 : covers (1 <<< 773) :=
    leaf s160_4992 ⟨773, ⟨160,161,113,39,85⟩, 8572, 4127, 3040, 10337,
      ⟨(-2,-2), (-2,-2), (-94,-71), (54,-45)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (31,-26), N = 14393
  have c684 : covers (1 <<< 684) :=
    leaf s160_4992 ⟨684, ⟨160,159,211,24,62⟩, 4730, 601, 3200, 9401,
      ⟨(2,-2), (-2,2), (29,-34), (-122,138)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (35,34), N = 20478
  have c804 : covers (1 <<< 804) :=
    leaf s160_10176 ⟨804, ⟨160,161,112,61,50⟩, 2959, 8434, 2880, 10302,
      ⟨(2,-2), (2,-2), (-46,-39), (-31,-34)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (25,-40), N = 17853
  have c542 : covers (1 <<< 542) :=
    leaf s160_7936 ⟨542, ⟨160,159,128,46,102⟩, 11112, 4737, 3520, 9917,
      ⟨(2,-2), (2,2), (82,-90), (28,-3)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (31,-32), N = 16468
  have c681 : covers (1 <<< 681) :=
    leaf s160_6656 ⟨681, ⟨160,161,135,32,106⟩, 11946, 6857, 3520, 9812,
      ⟨(2,2), (-2,-2), (22,14), (-96,-94)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (41,16), N = 19202
  have c930 : covers (1 <<< 930) :=
    leaf s160_10176 ⟨930, ⟨160,161,248,44,181⟩, 24033, 26634, 3040, 9026,
      ⟨(-2,-2), (-2,2), (-190,-167), (29,55)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (45,-34), N = 18301
  have c995 : covers (1 <<< 995) :=
    leaf s304_9600 ⟨995, ⟨304,305,191,39,163⟩, 39994, 29703, 5776, 8701,
      ⟨(-2,-2), (-2,-2), (-174,-150), (64,-51)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (1,-28), N = 12286
  have c8 : covers (1 <<< 8) :=
    leaf s160_2560 ⟨8, ⟨160,161,130,30,64⟩, 5182, 703, 3040, 9726,
      ⟨(2,2), (-2,2), (100,51), (-3,9)⟩⟩ s160_2560_ok (by decide +kernel)

  -- (39,4), N = 16344
  have c879 : covers (1 <<< 879) :=
    leaf s160_6656 ⟨879, ⟨160,161,129,32,36⟩, 676, 1355, 3040, 9688,
      ⟨(2,2), (2,-2), (127,79), (32,-22)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (15,28), N = 13843
  have c351 : covers (1 <<< 351) :=
    leaf s160_4992 ⟨351, ⟨160,160,171,62,36⟩, 670, 5165, 3200, 8851,
      ⟨(-2,2), (-2,-2), (-48,123), (-15,23)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (19,-10), N = 8874
  have c422 : covers (1 <<< 422) :=
    leaf s160_0 ⟨422, ⟨160,161,145,25,46⟩, 2279, 698, 3520, 8874,
      ⟨(2,2), (-2,-2), (92,85), (2,-23)⟩⟩ s160_0_ok (by decide +kernel)

  -- (19,-18), N = 8502
  have c418 : covers (1 <<< 418) :=
    leaf s160_0 ⟨418, ⟨160,159,155,22,122⟩, 14268, 11407, 3680, 8502,
      ⟨(-2,2), (2,-2), (-6,21), (117,-110)⟩⟩ s160_0_ok (by decide +kernel)

  -- (39,-30), N = 15805
  have c862 : covers (1 <<< 862) :=
    leaf s304_7936 ⟨862, ⟨304,305,131,39,103⟩, 21694, 12613, 6992, 7869,
      ⟨(-2,-2), (-2,-2), (-112,-89), (58,-47)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (23,-2), N = 8356
  have c516 : covers (1 <<< 516) :=
    leaf s160_0 ⟨516, ⟨160,159,154,27,38⟩, 917, 620, 3360, 8356,
      ⟨(-2,2), (-2,2), (-93,103), (-16,10)⟩⟩ s160_0_ok (by decide +kernel)

  -- (19,-34), N = 14529
  have c410 : covers (1 <<< 410) :=
    leaf s160_6656 ⟨410, ⟨160,159,183,54,70⟩, 6032, 611, 3840, 7873,
      ⟨(-2,-2), (-2,2), (1,-38), (-87,100)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (35,-38), N = 15545
  have c768 : covers (1 <<< 768) :=
    leaf s304_7936 ⟨768, ⟨304,305,127,39,99⟩, 20474, 8957, 6384, 7609,
      ⟨(-2,-2), (-2,-2), (-110,-87), (54,-55)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (31,-30), N = 13557
  have c682 : covers (1 <<< 682) :=
    leaf s160_4992 ⟨682, ⟨160,161,105,39,77⟩, 7284, 2515, 2880, 8565,
      ⟨(-2,-2), (-2,-2), (-88,-65), (50,-47)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (27,-40), N = 16222
  have c587 : covers (1 <<< 587) :=
    leaf s160_7936 ⟨587, ⟨160,159,104,76,76⟩, 7008, 635, 2880, 8286,
      ⟨(-2,-2), (2,-2), (-41,-17), (60,-51)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (47,-12), N = 17849
  have c1051 : covers (1 <<< 1051) :=
    leaf s160_10176 ⟨1051, ⟨160,161,185,39,155⟩, 19842, 17969, 2560, 7673,
      ⟨(-2,-2), (-2,-2), (-164,-141), (66,-29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (33,-40), N = 15313
  have c722 : covers (1 <<< 722) :=
    leaf s304_7936 ⟨722, ⟨304,305,127,39,99⟩, 20474, 8347, 5472, 7377,
      ⟨(-2,-2), (-2,-2), (-109,-85), (52,-57)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (15,-42), N = 16786
  have c316 : covers (1 <<< 316) :=
    leaf s160_8960 ⟨316, ⟨160,161,161,39,133⟩, 16300, 9595, 2560, 7826,
      ⟨(-2,-2), (2,-2), (-144,-121), (16,-65)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (37,-36), N = 15237
  have c814 : covers (1 <<< 814) :=
    leaf s304_7936 ⟨814, ⟨304,305,122,39,94⟩, 18949, 8042, 5168, 7301,
      ⟨(-2,-2), (-2,-2), (-104,-81), (56,-53)⟩⟩ s304_7936_ok (by decide +kernel)

  -- (45,6), N = 17318
  have c1015 : covers (1 <<< 1015) :=
    leaf s160_10112 ⟨1015, ⟨160,161,201,39,144⟩, 18071, 19076, 3200, 7206,
      ⟨(-2,-2), (-2,2), (-154,-131), (33,45)⟩⟩ s160_10112_ok (by decide +kernel)

  -- (19,6), N = 7727
  have c430 : covers (1 <<< 430) :=
    leaf s160_0 ⟨430, ⟨160,160,97,16,36⟩, 624, 1603, 3680, 7727,
      ⟨(-2,2), (-2,2), (-2,13), (19,48)⟩⟩ s160_0_ok (by decide +kernel)

  -- (7,-30), N = 12585
  have c142 : covers (1 <<< 142) :=
    leaf s160_4992 ⟨142, ⟨160,160,95,28,66⟩, 5436, 643, 4000, 7593,
      ⟨(-2,-2), (-2,-2), (-17,7), (-7,-43)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (9,34), N = 16297
  have c219 : covers (1 <<< 219) :=
    leaf s160_8960 ⟨219, ⟨160,161,153,64,91⟩, 9563, 15012, 3200, 7337,
      ⟨(2,2), (-2,-2), (41,41), (-125,-77)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (1,34), N = 15173
  have c39 : covers (1 <<< 39) :=
    leaf s160_7936 ⟨39, ⟨160,160,126,90,57⟩, 4058, 9499, 3200, 7237,
      ⟨(-2,-2), (2,2), (-78,-43), (22,47)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (27,32), N = 16770
  have c623 : covers (1 <<< 623) :=
    leaf s160_10176 ⟨623, ⟨160,161,216,74,133⟩, 16335, 21482, 3040, 6594,
      ⟨(-2,-2), (-2,2), (-144,-121), (15,71)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (47,-22), N = 16194
  have c1046 : covers (1 <<< 1046) :=
    leaf s304_9984 ⟨1046, ⟨304,305,151,39,123⟩, 27794, 21153, 6384, 6210,
      ⟨(-2,-2), (2,-2), (-132,-109), (48,-45)⟩⟩ s304_9984_ok (by decide +kernel)

  -- (27,30), N = 16438
  have c622 : covers (1 <<< 622) :=
    leaf s160_10176 ⟨622, ⟨160,161,208,72,127⟩, 15367, 20194, 3520, 6262,
      ⟨(-2,-2), (-2,2), (-138,-114), (15,69)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,-42), N = 15305
  have c406 : covers (1 <<< 406) :=
    leaf s160_8960 ⟨406, ⟨160,161,133,39,105⟩, 11792, 5091, 2560, 6345,
      ⟨(-2,-2), (-2,-2), (-116,-92), (38,-59)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (1,32), N = 12849
  have c38 : covers (1 <<< 38) :=
    leaf s160_6656 ⟨38, ⟨160,161,103,70,43⟩, 1841, 6962, 2880, 6193,
      ⟨(-2,-2), (-2,-2), (19,-17), (-85,-31)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (25,2), N = 6400
  have c563 : covers (1 <<< 563) :=
    leaf s160_0 ⟨563, ⟨160,160,82,24,58⟩, 4152, 4497, 2400, 6400,
      ⟨(2,-2), (2,-2), (36,-46), (28,-8)⟩⟩ s160_0_ok (by decide +kernel)

  -- (39,18), N = 15952
  have c886 : covers (1 <<< 886) :=
    leaf s160_10176 ⟨886, ⟨160,161,167,39,117⟩, 13724, 16643, 3200, 5776,
      ⟨(-2,-2), (-2,2), (-128,-105), (20,38)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,-40), N = 13883
  have c407 : covers (1 <<< 407) :=
    leaf s160_7936 ⟨407, ⟨160,160,115,100,78⟩, 7428, 1047, 2560, 5947,
      ⟨(-2,-2), (-2,2), (-88,-65), (-5,25)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (43,-24), N = 14921
  have c955 : covers (1 <<< 955) :=
    leaf s304_9600 ⟨955, ⟨304,305,125,39,97⟩, 19864, 12611, 5776, 5321,
      ⟨(-2,-2), (2,2), (-108,-85), (30,7)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (45,-30), N = 14693
  have c997 : covers (1 <<< 997) :=
    leaf s304_9600 ⟨997, ⟨304,305,121,39,93⟩, 18644, 9569, 6080, 5093,
      ⟨(-2,-2), (-2,-2), (-104,-81), (64,-47)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (21,-42), N = 14163
  have c451 : covers (1 <<< 451) :=
    leaf s304_8960 ⟨451, ⟨304,304,120,105,83⟩, 15577, 2830, 4864, 5203,
      ⟨(-2,-2), (-2,2), (-94,-71), (-5,25)⟩⟩ s304_8960_ok (by decide +kernel)

  -- (41,-38), N = 14973
  have c903 : covers (1 <<< 903) :=
    leaf s160_9600 ⟨903, ⟨160,160,129,45,74⟩, 6733, 694, 3200, 5373,
      ⟨(-2,-2), (2,2), (19,-17), (72,40)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (41,14), N = 15362
  have c929 : covers (1 <<< 929) :=
    leaf s160_10176 ⟨929, ⟨160,161,172,42,107⟩, 12117, 14398, 3040, 5186,
      ⟨(-2,-2), (-2,2), (-116,-93), (29,53)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (45,8), N = 15362
  have c1016 : covers (1 <<< 1016) :=
    leaf s160_10176 ⟨1016, ⟨160,161,166,39,107⟩, 12114, 13439, 3040, 5186,
      ⟨(-2,-2), (-2,2), (-116,-93), (33,47)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (47,-26), N = 14929
  have c1044 : covers (1 <<< 1044) :=
    leaf s304_9984 ⟨1044, ⟨304,305,126,39,98⟩, 20169, 12312, 5472, 4945,
      ⟨(-2,-2), (-2,-2), (-108,-85), (66,-43)⟩⟩ s304_9984_ok (by decide +kernel)

  -- (47,-24), N = 14817
  have c1045 : covers (1 <<< 1045) :=
    leaf s304_9984 ⟨1045, ⟨304,305,123,39,95⟩, 19254, 12005, 6080, 4833,
      ⟨(-2,-2), (-2,-2), (-106,-83), (66,-41)⟩⟩ s304_9984_ok (by decide +kernel)

  -- (27,-42), N = 13965
  have c586 : covers (1 <<< 586) :=
    leaf s304_8960 ⟨586, ⟨304,305,107,39,79⟩, 14374, 1633, 4560, 5005,
      ⟨(-2,-2), (2,2), (-90,-67), (46,-21)⟩⟩ s304_8960_ok (by decide +kernel)

  -- (29,10), N = 10145
  have c657 : covers (1 <<< 657) :=
    leaf s160_4992 ⟨657, ⟨160,159,127,26,36⟩, 598, 2227, 2880, 5153,
      ⟨(-2,-2), (-2,2), (19,-17), (-35,78)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (23,-42), N = 14175
  have c496 : covers (1 <<< 496) :=
    leaf s160_8960 ⟨496, ⟨160,161,111,39,83⟩, 8250, 1553, 2560, 5215,
      ⟨(-2,-2), (2,2), (-94,-71), (33,-10)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (31,-40), N = 12773
  have c677 : covers (1 <<< 677) :=
    leaf s160_7936 ⟨677, ⟨160,159,111,49,83⟩, 8094, 1725, 3200, 4837,
      ⟨(-2,-2), (-2,-2), (-17,7), (37,-70)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (47,20), N = 14886
  have c1067 : covers (1 <<< 1067) :=
    leaf s160_10176 ⟨1067, ⟨160,161,145,39,97⟩, 10504, 13751, 2720, 4710,
      ⟨(-2,-2), (-2,2), (-108,-84), (11,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (45,2), N = 14677
  have c1013 : covers (1 <<< 1013) :=
    leaf s160_9984 ⟨1013, ⟨160,161,123,39,93⟩, 9860, 10225, 3040, 4693,
      ⟨(-2,-2), (-2,-2), (-104,-80), (0,-19)⟩⟩ s160_9984_ok (by decide +kernel)

  -- (7,-40), N = 13705
  have c137 : covers (1 <<< 137) :=
    leaf s160_8960 ⟨137, ⟨160,160,104,96,76⟩, 7104, 711, 3040, 4745,
      ⟨(-2,-2), (-2,-2), (-84,-61), (-10,-33)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (45,18), N = 14782
  have c1021 : covers (1 <<< 1021) :=
    leaf s160_10176 ⟨1021, ⟨160,161,141,39,95⟩, 10182, 13107, 2720, 4606,
      ⟨(-2,-2), (-2,2), (-106,-82), (11,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (21,24), N = 11154
  have c484 : covers (1 <<< 484) :=
    leaf s160_6656 ⟨484, ⟨160,160,116,21,66⟩, 5429, 9290, 2720, 4498,
      ⟨(2,-2), (-2,2), (36,-54), (-5,19)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (43,0), N = 14277
  have c967 : covers (1 <<< 967) :=
    leaf s160_9984 ⟨967, ⟨160,161,113,39,85⟩, 8572, 8615, 3200, 4293,
      ⟨(-2,-2), (-2,-2), (-96,-73), (0,-19)⟩⟩ s160_9984_ok (by decide +kernel)

  -- (37,-6), N = 11077
  have c829 : covers (1 <<< 829) :=
    leaf s160_6656 ⟨829, ⟨160,160,70,52,42⟩, 1620, 697, 3040, 4421,
      ⟨(-2,-2), (-2,-2), (-40,-17), (56,-23)⟩⟩ s160_6656_ok (by decide +kernel)

  -- (45,-32), N = 13461
  have c996 : covers (1 <<< 996) :=
    leaf s304_9600 ⟨996, ⟨304,305,97,39,69⟩, 11324, 1641, 5472, 3861,
      ⟨(-2,-2), (2,2), (-80,-57), (30,7)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (37,-40), N = 13421
  have c812 : covers (1 <<< 812) :=
    leaf s304_9600 ⟨812, ⟨304,304,104,90,76⟩, 13434, 1311, 4864, 3821,
      ⟨(-2,-2), (-2,-2), (-80,-56), (56,-57)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (39,-38), N = 13233
  have c858 : covers (1 <<< 858) :=
    leaf s304_9600 ⟨858, ⟨304,304,102,88,74⟩, 12824, 1311, 4864, 3633,
      ⟨(-2,-2), (2,2), (-76,-53), (30,7)⟩⟩ s304_9600_ok (by decide +kernel)

  -- (15,-44), N = 12121
  have c315 : covers (1 <<< 315) :=
    leaf s160_8960 ⟨315, ⟨160,160,108,66,80⟩, 7714, 689, 3200, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (-2,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (23,28), N = 12160
  have c531 : covers (1 <<< 531) :=
    leaf s160_8960 ⟨531, ⟨160,161,105,62,45⟩, 2155, 6658, 2400, 3200,
      ⟨(-2,-2), (-2,2), (-56,-32), (4,48)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (17,-44), N = 12121
  have c360 : covers (1 <<< 360) :=
    leaf s160_8960 ⟨360, ⟨160,160,108,66,80⟩, 7714, 691, 2400, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (0,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (19,-44), N = 12121
  have c405 : covers (1 <<< 405) :=
    leaf s160_8960 ⟨405, ⟨160,160,108,66,80⟩, 7714, 693, 2400, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (2,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (9,-44), N = 12105
  have c180 : covers (1 <<< 180) :=
    leaf s160_8960 ⟨180, ⟨160,160,108,66,80⟩, 7714, 683, 2400, 3145,
      ⟨(-2,-2), (-2,-2), (-54,-31), (-8,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (21,-44), N = 12093
  have c450 : covers (1 <<< 450) :=
    leaf s160_8960 ⟨450, ⟨160,160,108,66,80⟩, 7714, 695, 2400, 3133,
      ⟨(-2,-2), (-2,-2), (-54,-31), (4,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (7,34), N = 12053
  have c174 : covers (1 <<< 174) :=
    leaf s160_8960 ⟨174, ⟨160,160,98,57,36⟩, 665, 6112, 3040, 3093,
      ⟨(-2,-2), (-2,-2), (-17,7), (-46,5)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (13,30), N = 11005
  have c307 : covers (1 <<< 307) :=
    leaf s160_7936 ⟨307, ⟨160,160,94,32,36⟩, 640, 5453, 3200, 3069,
      ⟨(-2,-2), (-2,-2), (-20,3), (-20,21)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (9,36), N = 11997
  have c220 : covers (1 <<< 220) :=
    leaf s160_8960 ⟨220, ⟨160,160,100,55,36⟩, 663, 6432, 3200, 3037,
      ⟨(-2,-2), (-2,-2), (-17,7), (-43,7)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (43,-16), N = 10973
  have c959 : covers (1 <<< 959) :=
    leaf s160_7936 ⟨959, ⟨160,159,88,28,52⟩, 3144, 627, 2560, 3037,
      ⟨(-2,-2), (-2,2), (-17,7), (17,25)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (41,-18), N = 10565
  have c913 : covers (1 <<< 913) :=
    leaf s160_7936 ⟨913, ⟨160,159,82,28,54⟩, 3462, 623, 3360, 2629,
      ⟨(-2,-2), (-2,-2), (-17,7), (59,-37)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (27,-44), N = 12113
  have c585 : covers (1 <<< 585) :=
    leaf s160_9600 ⟨585, ⟨160,160,108,66,80⟩, 7714, 701, 2720, 2513,
      ⟨(-2,-2), (-2,-2), (-54,-31), (10,-37)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (9,2), N = 2562
  have c203 : covers (1 <<< 203) :=
    leaf s160_0 ⟨203, ⟨160,160,69,19,48⟩, 2547, 2876, 2080, 2562,
      ⟨(-2,2), (2,-2), (0,9), (23,-36)⟩⟩ s160_0_ok (by decide +kernel)

  -- (17,-40), N = 10221
  have c362 : covers (1 <<< 362) :=
    leaf s160_7936 ⟨362, ⟨160,160,104,30,76⟩, 7038, 655, 2880, 2285,
      ⟨(-2,-2), (2,2), (-18,5), (30,-14)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (15,32), N = 11117
  have c353 : covers (1 <<< 353) :=
    leaf s160_8960 ⟨353, ⟨160,160,96,46,36⟩, 654, 5789, 2400, 2157,
      ⟨(-2,-2), (-2,-2), (-36,-12), (-20,21)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (43,-32), N = 11180
  have c951 : covers (1 <<< 951) :=
    leaf s160_9600 ⟨951, ⟨160,159,96,68,68⟩, 5728, 651, 3040, 1580,
      ⟨(-2,-2), (-2,-2), (-36,-13), (25,-26)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (27,44), N = 11741
  have c629 : covers (1 <<< 629) :=
    leaf s160_10176 ⟨629, ⟨160,161,109,56,37⟩, 861, 7928, 1600, 1565,
      ⟨(-2,-2), (-2,-2), (-47,-23), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (25,44), N = 11637
  have c584 : covers (1 <<< 584) :=
    leaf s160_10176 ⟨584, ⟨160,161,108,58,36⟩, 702, 7767, 1600, 1461,
      ⟨(-2,-2), (-2,-2), (-45,-21), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (25,42), N = 11637
  have c583 : covers (1 <<< 583) :=
    leaf s160_10176 ⟨583, ⟨160,161,106,56,36⟩, 700, 7445, 1600, 1461,
      ⟨(-2,-2), (-2,-2), (-45,-21), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (47,-16), N = 11598
  have c1049 : covers (1 <<< 1049) :=
    leaf s160_10112 ⟨1049, ⟨160,160,86,56,52⟩, 3224, 711, 1600, 1486,
      ⟨(-2,-2), (-2,2), (-44,-21), (24,23)⟩⟩ s160_10112_ok (by decide +kernel)

  -- (33,-42), N = 10333
  have c721 : covers (1 <<< 721) :=
    leaf s160_8960 ⟨721, ⟨160,159,106,37,78⟩, 7287, 600, 2400, 1373,
      ⟨(-2,-2), (-2,-2), (-20,3), (16,-35)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (23,44), N = 11533
  have c539 : covers (1 <<< 539) :=
    leaf s160_10176 ⟨539, ⟨160,160,108,54,36⟩, 662, 7725, 1600, 1357,
      ⟨(-2,-2), (-2,-2), (-43,-19), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (23,42), N = 11533
  have c538 : covers (1 <<< 538) :=
    leaf s160_10176 ⟨538, ⟨160,161,106,58,36⟩, 702, 7445, 1600, 1357,
      ⟨(-2,-2), (-2,-2), (-43,-19), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (23,40), N = 11533
  have c537 : covers (1 <<< 537) :=
    leaf s160_10176 ⟨537, ⟨160,161,104,56,36⟩, 700, 7123, 1600, 1357,
      ⟨(-2,-2), (-2,-2), (-43,-19), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (9,-42), N = 10237
  have c181 : covers (1 <<< 181) :=
    leaf s160_8960 ⟨181, ⟨160,160,106,30,78⟩, 7358, 647, 2400, 1277,
      ⟨(-2,-2), (-2,-2), (-18,5), (-8,-35)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (21,44), N = 11429
  have c494 : covers (1 <<< 494) :=
    leaf s160_10176 ⟨494, ⟨160,160,108,52,36⟩, 660, 7721, 1600, 1253,
      ⟨(-2,-2), (-2,-2), (-41,-17), (-20,27)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (31,-42), N = 10181
  have c676 : covers (1 <<< 676) :=
    leaf s160_8960 ⟨676, ⟨160,159,106,39,78⟩, 7289, 600, 2400, 1221,
      ⟨(-2,-2), (-2,-2), (-17,7), (14,-35)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (21,42), N = 11429
  have c493 : covers (1 <<< 493) :=
    leaf s160_10176 ⟨493, ⟨160,160,106,52,36⟩, 660, 7401, 1600, 1253,
      ⟨(-2,-2), (-2,-2), (-41,-17), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (21,40), N = 11429
  have c492 : covers (1 <<< 492) :=
    leaf s160_10176 ⟨492, ⟨160,160,104,52,36⟩, 660, 7081, 1600, 1253,
      ⟨(-2,-2), (-2,-2), (-41,-17), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-38), N = 10181
  have c48 : covers (1 <<< 48) :=
    leaf s160_8960 ⟨48, ⟨160,160,102,28,74⟩, 6716, 639, 2400, 1221,
      ⟨(-2,-2), (-2,-2), (-17,7), (-15,-32)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (21,38), N = 11429
  have c491 : covers (1 <<< 491) :=
    leaf s160_10176 ⟨491, ⟨160,160,102,52,36⟩, 660, 6761, 1600, 1253,
      ⟨(-2,-2), (-2,-2), (-41,-17), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,44), N = 11325
  have c449 : covers (1 <<< 449) :=
    leaf s160_10176 ⟨449, ⟨160,160,108,50,36⟩, 658, 7717, 1440, 1149,
      ⟨(-2,-2), (-2,-2), (-39,-15), (-20,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,42), N = 11325
  have c448 : covers (1 <<< 448) :=
    leaf s160_10176 ⟨448, ⟨160,160,106,50,36⟩, 658, 7397, 1440, 1149,
      ⟨(-2,-2), (-2,-2), (-39,-15), (-20,27)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,40), N = 11325
  have c447 : covers (1 <<< 447) :=
    leaf s160_10176 ⟨447, ⟨160,160,104,50,36⟩, 658, 7077, 1440, 1149,
      ⟨(-2,-2), (-2,-2), (-39,-15), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,38), N = 11325
  have c446 : covers (1 <<< 446) :=
    leaf s160_10176 ⟨446, ⟨160,160,102,50,36⟩, 658, 6757, 1440, 1149,
      ⟨(-2,-2), (-2,-2), (-39,-15), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (19,36), N = 11325
  have c445 : covers (1 <<< 445) :=
    leaf s160_10176 ⟨445, ⟨160,160,100,50,36⟩, 658, 6437, 1440, 1149,
      ⟨(-2,-2), (-2,-2), (-39,-15), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,44), N = 11221
  have c404 : covers (1 <<< 404) :=
    leaf s160_10176 ⟨404, ⟨160,160,108,48,36⟩, 656, 7713, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,31)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,42), N = 11221
  have c403 : covers (1 <<< 403) :=
    leaf s160_10176 ⟨403, ⟨160,160,106,48,36⟩, 656, 7393, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,40), N = 11221
  have c402 : covers (1 <<< 402) :=
    leaf s160_10176 ⟨402, ⟨160,160,104,48,36⟩, 656, 7073, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,27)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,38), N = 11221
  have c401 : covers (1 <<< 401) :=
    leaf s160_10176 ⟨401, ⟨160,160,102,48,36⟩, 656, 6753, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,36), N = 11221
  have c400 : covers (1 <<< 400) :=
    leaf s160_10176 ⟨400, ⟨160,160,100,48,36⟩, 656, 6433, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (17,34), N = 11221
  have c399 : covers (1 <<< 399) :=
    leaf s160_10176 ⟨399, ⟨160,160,98,48,36⟩, 656, 6113, 1440, 1045,
      ⟨(-2,-2), (-2,-2), (-37,-13), (-20,21)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,44), N = 11117
  have c359 : covers (1 <<< 359) :=
    leaf s160_10176 ⟨359, ⟨160,160,108,46,36⟩, 654, 7709, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,42), N = 11117
  have c358 : covers (1 <<< 358) :=
    leaf s160_10176 ⟨358, ⟨160,160,106,46,36⟩, 654, 7389, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,31)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,40), N = 11117
  have c357 : covers (1 <<< 357) :=
    leaf s160_10176 ⟨357, ⟨160,160,104,46,36⟩, 654, 7069, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,38), N = 11117
  have c356 : covers (1 <<< 356) :=
    leaf s160_10176 ⟨356, ⟨160,160,102,46,36⟩, 654, 6749, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,27)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,36), N = 11117
  have c355 : covers (1 <<< 355) :=
    leaf s160_10176 ⟨355, ⟨160,160,100,46,36⟩, 654, 6429, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (15,34), N = 11117
  have c354 : covers (1 <<< 354) :=
    leaf s160_10176 ⟨354, ⟨160,160,98,46,36⟩, 654, 6109, 1440, 941,
      ⟨(-2,-2), (-2,-2), (-35,-11), (-20,23)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (43,-38), N = 10421
  have c948 : covers (1 <<< 948) :=
    leaf s160_9600 ⟨948, ⟨160,159,102,36,74⟩, 6650, 613, 2400, 821,
      ⟨(-2,-2), (-2,-2), (-22,1), (26,-31)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (13,44), N = 11013
  have c314 : covers (1 <<< 314) :=
    leaf s160_10176 ⟨314, ⟨160,160,108,44,36⟩, 652, 7705, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,42), N = 11013
  have c313 : covers (1 <<< 313) :=
    leaf s160_10176 ⟨313, ⟨160,160,106,44,36⟩, 652, 7385, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,40), N = 11013
  have c312 : covers (1 <<< 312) :=
    leaf s160_10176 ⟨312, ⟨160,160,104,44,36⟩, 652, 7065, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,31)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,38), N = 11013
  have c311 : covers (1 <<< 311) :=
    leaf s160_10176 ⟨311, ⟨160,160,102,44,36⟩, 652, 6745, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,36), N = 11013
  have c310 : covers (1 <<< 310) :=
    leaf s160_10176 ⟨310, ⟨160,160,100,44,36⟩, 652, 6425, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,27)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,34), N = 11013
  have c309 : covers (1 <<< 309) :=
    leaf s160_10176 ⟨309, ⟨160,160,98,44,36⟩, 652, 6105, 1440, 837,
      ⟨(-2,-2), (-2,-2), (-33,-9), (-20,25)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (41,-36), N = 10329
  have c904 : covers (1 <<< 904) :=
    leaf s160_9600 ⟨904, ⟨160,159,100,32,72⟩, 6328, 609, 2400, 729,
      ⟨(-2,-2), (-2,-2), (-20,3), (24,-29)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (11,44), N = 10909
  have c269 : covers (1 <<< 269) :=
    leaf s160_10176 ⟨269, ⟨160,160,108,42,36⟩, 650, 7701, 1440, 733,
      ⟨(-2,-2), (-2,-2), (-31,-7), (-20,37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (11,42), N = 10909
  have c268 : covers (1 <<< 268) :=
    leaf s160_10176 ⟨268, ⟨160,160,106,42,36⟩, 650, 7381, 1440, 733,
      ⟨(-2,-2), (-2,-2), (-31,-7), (-20,35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (11,40), N = 10909
  have c267 : covers (1 <<< 267) :=
    leaf s160_10176 ⟨267, ⟨160,160,104,42,36⟩, 650, 7061, 1440, 733,
      ⟨(-2,-2), (-2,-2), (-31,-7), (-20,33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (11,38), N = 10909
  have c266 : covers (1 <<< 266) :=
    leaf s160_10176 ⟨266, ⟨160,160,102,42,36⟩, 650, 6741, 1440, 733,
      ⟨(-2,-2), (-2,-2), (-31,-7), (-20,31)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (11,36), N = 10909
  have c265 : covers (1 <<< 265) :=
    leaf s160_10176 ⟨265, ⟨160,160,100,42,36⟩, 650, 6421, 1440, 733,
      ⟨(-2,-2), (-2,-2), (-31,-7), (-20,29)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (9,44), N = 10805
  have c224 : covers (1 <<< 224) :=
    leaf s160_10176 ⟨224, ⟨160,160,108,40,36⟩, 648, 7697, 1440, 629,
      ⟨(-2,-2), (-2,-2), (-29,-5), (-20,39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (47,-32), N = 10229
  have c1041 : covers (1 <<< 1041) :=
    leaf s160_9600 ⟨1041, ⟨160,159,96,28,68⟩, 5688, 615, 1760, 629,
      ⟨(-2,-2), (-2,-2), (-18,5), (30,-25)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (9,42), N = 10805
  have c223 : covers (1 <<< 223) :=
    leaf s160_10176 ⟨223, ⟨160,160,106,40,36⟩, 648, 7377, 1440, 629,
      ⟨(-2,-2), (-2,-2), (-29,-5), (-20,37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (9,40), N = 10805
  have c222 : covers (1 <<< 222) :=
    leaf s160_10176 ⟨222, ⟨160,160,104,40,36⟩, 648, 7057, 1440, 629,
      ⟨(-2,-2), (-2,-2), (-29,-5), (-20,35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (9,38), N = 10805
  have c221 : covers (1 <<< 221) :=
    leaf s160_10176 ⟨221, ⟨160,160,102,40,36⟩, 648, 6737, 1440, 629,
      ⟨(-2,-2), (-2,-2), (-29,-5), (-20,33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (45,-36), N = 10181
  have c994 : covers (1 <<< 994) :=
    leaf s160_9600 ⟨994, ⟨160,159,100,28,72⟩, 6324, 609, 1600, 581,
      ⟨(-2,-2), (-2,-2), (-17,7), (27,-30)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (47,-30), N = 10181
  have c1042 : covers (1 <<< 1042) :=
    leaf s160_9600 ⟨1042, ⟨160,159,94,28,66⟩, 5370, 617, 1600, 581,
      ⟨(-2,-2), (-2,-2), (-17,7), (29,-24)⟩⟩ s160_9600_ok (by decide +kernel)

  -- (7,44), N = 10701
  have c179 : covers (1 <<< 179) :=
    leaf s160_10176 ⟨179, ⟨160,160,108,38,36⟩, 646, 7693, 1440, 525,
      ⟨(-2,-2), (-2,-2), (-27,-3), (-20,41)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,42), N = 10701
  have c178 : covers (1 <<< 178) :=
    leaf s160_10176 ⟨178, ⟨160,160,106,38,36⟩, 646, 7373, 1440, 525,
      ⟨(-2,-2), (-2,-2), (-27,-3), (-20,39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,40), N = 10701
  have c177 : covers (1 <<< 177) :=
    leaf s160_10176 ⟨177, ⟨160,160,104,38,36⟩, 646, 7053, 1440, 525,
      ⟨(-2,-2), (-2,-2), (-27,-3), (-20,37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,38), N = 10701
  have c176 : covers (1 <<< 176) :=
    leaf s160_10176 ⟨176, ⟨160,160,102,38,36⟩, 646, 6733, 1440, 525,
      ⟨(-2,-2), (-2,-2), (-27,-3), (-20,35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,36), N = 10701
  have c175 : covers (1 <<< 175) :=
    leaf s160_10176 ⟨175, ⟨160,160,100,38,36⟩, 646, 6413, 1440, 525,
      ⟨(-2,-2), (-2,-2), (-27,-3), (-20,33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,44), N = 10597
  have c134 : covers (1 <<< 134) :=
    leaf s160_10176 ⟨134, ⟨160,160,108,36,36⟩, 644, 7689, 1440, 421,
      ⟨(-2,-2), (-2,-2), (-25,-1), (-20,43)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,42), N = 10597
  have c133 : covers (1 <<< 133) :=
    leaf s160_10176 ⟨133, ⟨160,160,106,36,36⟩, 644, 7369, 1440, 421,
      ⟨(-2,-2), (-2,-2), (-25,-1), (-20,41)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,40), N = 10597
  have c132 : covers (1 <<< 132) :=
    leaf s160_10176 ⟨132, ⟨160,160,104,36,36⟩, 644, 7049, 1440, 421,
      ⟨(-2,-2), (-2,-2), (-25,-1), (-20,39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,38), N = 10597
  have c131 : covers (1 <<< 131) :=
    leaf s160_10176 ⟨131, ⟨160,160,102,36,36⟩, 644, 6729, 1440, 421,
      ⟨(-2,-2), (-2,-2), (-25,-1), (-20,37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,44), N = 10493
  have c89 : covers (1 <<< 89) :=
    leaf s160_10176 ⟨89, ⟨160,160,108,34,36⟩, 642, 7685, 1440, 317,
      ⟨(-2,-2), (-2,-2), (-23,1), (-20,45)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,42), N = 10493
  have c88 : covers (1 <<< 88) :=
    leaf s160_10176 ⟨88, ⟨160,160,106,34,36⟩, 642, 7365, 1440, 317,
      ⟨(-2,-2), (-2,-2), (-23,1), (-20,43)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,40), N = 10493
  have c87 : covers (1 <<< 87) :=
    leaf s160_10176 ⟨87, ⟨160,160,104,34,36⟩, 642, 7045, 1440, 317,
      ⟨(-2,-2), (-2,-2), (-23,1), (-20,41)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,38), N = 10493
  have c86 : covers (1 <<< 86) :=
    leaf s160_10176 ⟨86, ⟨160,160,102,34,36⟩, 642, 6725, 1440, 317,
      ⟨(-2,-2), (-2,-2), (-23,1), (-20,39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,44), N = 10389
  have c44 : covers (1 <<< 44) :=
    leaf s160_10176 ⟨44, ⟨160,160,108,32,36⟩, 640, 7681, 1440, 213,
      ⟨(-2,-2), (-2,-2), (-21,3), (-20,47)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,42), N = 10389
  have c43 : covers (1 <<< 43) :=
    leaf s160_10176 ⟨43, ⟨160,160,106,32,36⟩, 640, 7361, 1440, 213,
      ⟨(-2,-2), (-2,-2), (-21,3), (-20,45)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,40), N = 10389
  have c42 : covers (1 <<< 42) :=
    leaf s160_10176 ⟨42, ⟨160,160,104,32,36⟩, 640, 7041, 1440, 213,
      ⟨(-2,-2), (-2,-2), (-21,3), (-20,43)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,38), N = 10389
  have c41 : covers (1 <<< 41) :=
    leaf s160_10176 ⟨41, ⟨160,160,102,32,36⟩, 640, 6721, 1440, 213,
      ⟨(-2,-2), (-2,-2), (-21,3), (-20,41)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,-44), N = 10285
  have c0 : covers (1 <<< 0) :=
    leaf s160_10176 ⟨0, ⟨160,160,108,30,80⟩, 7678, 639, 1280, 109,
      ⟨(-2,-2), (-2,-2), (-19,5), (-18,-39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,-42), N = 10285
  have c1 : covers (1 <<< 1) :=
    leaf s160_10176 ⟨1, ⟨160,160,106,30,78⟩, 7358, 639, 1280, 109,
      ⟨(-2,-2), (-2,-2), (-19,5), (-18,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,-40), N = 10285
  have c2 : covers (1 <<< 2) :=
    leaf s160_10176 ⟨2, ⟨160,160,104,30,76⟩, 7038, 639, 1280, 109,
      ⟨(-2,-2), (-2,-2), (-19,5), (-18,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-44), N = 10181
  have c45 : covers (1 <<< 45) :=
    leaf s160_10176 ⟨45, ⟨160,160,108,28,80⟩, 7676, 639, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-14,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,-44), N = 10181
  have c90 : covers (1 <<< 90) :=
    leaf s160_10176 ⟨90, ⟨160,160,108,28,80⟩, 7676, 641, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-12,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,-44), N = 10181
  have c135 : covers (1 <<< 135) :=
    leaf s160_10176 ⟨135, ⟨160,160,108,28,80⟩, 7676, 643, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-10,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (11,-44), N = 10181
  have c225 : covers (1 <<< 225) :=
    leaf s160_10176 ⟨225, ⟨160,160,108,28,80⟩, 7676, 647, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-6,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (25,-44), N = 10181
  have c540 : covers (1 <<< 540) :=
    leaf s160_10176 ⟨540, ⟨160,160,108,28,80⟩, 7676, 661, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (8,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (29,-44), N = 10181
  have c630 : covers (1 <<< 630) :=
    leaf s160_10176 ⟨630, ⟨160,159,108,43,80⟩, 7611, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (12,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (31,-44), N = 10181
  have c675 : covers (1 <<< 675) :=
    leaf s160_10176 ⟨675, ⟨160,159,108,41,80⟩, 7609, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (14,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (33,-44), N = 10181
  have c720 : covers (1 <<< 720) :=
    leaf s160_10176 ⟨720, ⟨160,159,108,39,80⟩, 7607, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (16,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (35,-44), N = 10181
  have c765 : covers (1 <<< 765) :=
    leaf s160_10176 ⟨765, ⟨160,159,108,37,80⟩, 7605, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (18,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (37,-44), N = 10181
  have c810 : covers (1 <<< 810) :=
    leaf s160_10176 ⟨810, ⟨160,159,108,35,80⟩, 7603, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (20,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-42), N = 10181
  have c46 : covers (1 <<< 46) :=
    leaf s160_10176 ⟨46, ⟨160,160,106,28,78⟩, 7356, 639, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-14,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,-42), N = 10181
  have c91 : covers (1 <<< 91) :=
    leaf s160_10176 ⟨91, ⟨160,160,106,28,78⟩, 7356, 641, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-12,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (37,-42), N = 10181
  have c811 : covers (1 <<< 811) :=
    leaf s160_10176 ⟨811, ⟨160,159,106,33,78⟩, 7283, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (20,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (39,-42), N = 10181
  have c856 : covers (1 <<< 856) :=
    leaf s160_10176 ⟨856, ⟨160,159,106,31,78⟩, 7281, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (22,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-40), N = 10181
  have c47 : covers (1 <<< 47) :=
    leaf s160_10176 ⟨47, ⟨160,160,104,28,76⟩, 7036, 639, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-14,-33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (39,-40), N = 10181
  have c857 : covers (1 <<< 857) :=
    leaf s160_10176 ⟨857, ⟨160,159,104,29,76⟩, 6961, 600, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (22,-33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (41,-40), N = 10181
  have c902 : covers (1 <<< 902) :=
    leaf s160_10176 ⟨902, ⟨160,159,104,28,76⟩, 6960, 601, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (24,-33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (47,-34), N = 10181
  have c1040 : covers (1 <<< 1040) :=
    leaf s160_10176 ⟨1040, ⟨160,159,98,28,70⟩, 6006, 613, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (30,-27)⟩⟩ s160_10176_ok (by decide +kernel)

  exact (join (join (join (join (join (join (join c138 (join c645 c498)) (join (join c669 c909) (join c500 c769)))
    (join (join (join c748 c456) (join c495 c193)) (join (join c532 c85) (join c393 c283))))
    (join (join (join c636 (join c182 c364)) (join (join c275 c830) (join c640 c1063)))
    (join (join (join c788 c1068) (join c528 c278)) (join (join c480 c326) (join c753 c885)))))
    (join (join (join (join c737 (join c735 c31)) (join (join c724 c547) (join c1061 c32)))
    (join (join (join c683 c365) (join c572 c806)) (join (join c877 c749) (join c976 c734))))
    (join (join (join (join c688 c212) (join c732 c686)) (join (join c642 c639) (join c791 c743)))
    (join (join (join c798 c796) (join c77 c838)) (join (join c561 c964) (join c556 c834))))))
    (join (join (join (join (join c1047 (join c1059 c818)) (join (join c555 c1017) (join c923 c502)))
    (join (join (join c621 c1003) (join c503 c661)) (join (join c841 c548) (join c646 c1000))))
    (join (join (join (join c678 c200) (join c270 c931)) (join (join c966 c974) (join c505 c773)))
    (join (join (join c684 c804) (join c542 c681)) (join (join c930 c995) (join c8 c879)))))
    (join (join (join (join c351 (join c422 c418)) (join (join c862 c516) (join c410 c768)))
    (join (join (join c682 c587) (join c1051 c722)) (join (join c316 c814) (join c1015 c430))))
    (join (join (join (join c142 c219) (join c39 c623)) (join (join c1046 c622) (join c406 c38)))
    (join (join (join c563 c886) (join c407 c955)) (join (join c997 c451) (join c903 c929)))))))
    (join (join (join (join (join (join c1016 (join c1044 c1045)) (join (join c586 c657) (join c496 c677)))
    (join (join (join c1067 c1013) (join c137 c1021)) (join (join c484 c967) (join c829 c996))))
    (join (join (join c812 (join c858 c315)) (join (join c531 c360) (join c405 c180)))
    (join (join (join c450 c174) (join c307 c220)) (join (join c959 c913) (join c585 c203)))))
    (join (join (join (join c362 (join c353 c951)) (join (join c629 c584) (join c583 c1049)))
    (join (join (join c721 c539) (join c538 c537)) (join (join c181 c494) (join c676 c493))))
    (join (join (join (join c492 c48) (join c491 c449)) (join (join c448 c447) (join c446 c445)))
    (join (join (join c404 c403) (join c402 c401)) (join (join c400 c399) (join c359 c358))))))
    (join (join (join (join (join c357 (join c356 c355)) (join (join c354 c948) (join c314 c313)))
    (join (join (join c312 c311) (join c310 c309)) (join (join c904 c269) (join c268 c267))))
    (join (join (join (join c266 c265) (join c224 c1041)) (join (join c223 c222) (join c221 c994)))
    (join (join (join c1042 c179) (join c178 c177)) (join (join c176 c175) (join c134 c133)))))
    (join (join (join (join c132 (join c131 c89)) (join (join c88 c87) (join c86 c44)))
    (join (join (join c43 c42) (join c41 c0)) (join (join c1 c2) (join c45 c90))))
    (join (join (join (join c135 c225) (join c540 c630)) (join (join c675 c720) (join c765 c810)))
    (join (join (join c46 c91) (join c811 c856)) (join (join c47 c857) (join c902 c1040))))))))

lemma deliver (h : covers 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107) : OMA.R_mo_404618_R2_H1_R2.H2 := by
  intro x y hx _ hy hy' _ _ ox ey _ hit
  obtain ⟨j,hj⟩ := ox
  obtain ⟨k,hk⟩ := ey
  have he : point (45 * (x.toNat / 2) + (y+44).toNat / 2) = (x,y) := by
    unfold point
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have u := h _ hit
  rw [he] at u
  obtain ⟨N,hn,d,⟨hp,hp',hq,hq',⟨ha,ha'⟩,⟨hb,hb'⟩,hs⟩,hw,ha₁,hb₁,ea,eb⟩ := u
  exact ⟨N,hn,d.a,d.b,d.p,d.q,hp,hp',hq,hq',ha,ha',hb,hb',hs,hw,ha₁,hb₁,ea,eb⟩

end Travelling

theorem OMA.solution : OMA.R_mo_404618_R2_H1_R2.H2 :=
  Travelling.deliver Travelling.table
