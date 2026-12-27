-- Credit: @longvvy
import OMAReductions.R_mo_404618_R2_H1_R2

namespace OMA.Exchange404618
open S_mo_404618 Function

/- An index r in a strip of width w represents (r - k * (r / w), r / w).
   The pitch k may differ from w by one to follow a diagonal path. -/
def cell (w k r : ℕ) : Cell :=
  ((r : ℤ) - k * (↑(r / w) : ℤ), ↑(r / w))

def margin (w d r : ℕ) : Bool :=
  Nat.ble d (Nat.mod r w) && Nat.ble (Nat.add (Nat.mod r w) (Nat.add d 1)) w &&
  Nat.ble d (Nat.div r w)

def sign (i : ℕ) : ℤ := if i = 0 then 1 else -1

def vec (h : Bool) (i : ℕ) : Cell :=
  if h then (sign i, 0) else (0, sign i)

def hop (a p i : ℕ) := Nat.sub (Nat.add p a) (Nat.mul (Nat.mul 2 a) i)

def pitch (k : ℕ) (h : Bool) := if h then 1 else k

lemma bounds {w d r : ℕ} : margin w d r = true ↔
    d ≤ r % w ∧ r % w + d < w ∧ d ≤ r / w := by
  simp only [margin, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, and_assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma walk {w k p i d : ℕ} (h : Bool) (hw : w ≤ k+1 ∧ k ≤ w+1)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let q := hop (pitch k h) p i
    cell w k q = cell w k p + vec h i ∧ margin w d q = true := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := bounds.mp hp
  have mul := Nat.mod_add_div p w
  have wp : 0 < w := by omega
  have low : w ≤ w * (p / w) := Nat.le_mul_of_pos_right _ (by omega)
  have aux (q j : ℕ) (a : w*j + d ≤ q) (b : q + d < w*j+w) (c : d ≤ j) :
      q/w = j ∧ margin w d q = true := by
    have eq : q / w = j :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]; omega)
    refine ⟨eq, bounds.mpr ?_⟩
    have m := Nat.mod_add_div q w
    rw [eq] at m ⊢
    omega
  cases h <;> interval_cases i <;>
    simp only [pitch, Bool.false_eq_true, ↓reduceIte, hop, Nat.mul_zero, Nat.mul_one,
      Nat.sub_zero, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  · obtain ⟨e,m⟩ := aux (p+k) (p/w+1) (by rw [Nat.mul_add,Nat.mul_one]; omega)
      (by rw [Nat.mul_add,Nat.mul_one]; omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,sign,e]),m⟩
  · have sub : w*(p/w-1) = w*(p/w)-w := by rw [Nat.mul_sub, Nat.mul_one]
    obtain ⟨e,m⟩ := aux (p+k-2*k) (p/w-1) (by rw [sub]; omega)
      (by rw [sub]; omega) (by omega)
    have E : (↑((p+k-2*k)/w) : ℤ) = ↑(p/w)-1 := by omega
    have P : (↑(p+k-2*k) : ℤ) = ↑p-↑k := by omega
    refine ⟨?_,m⟩
    simp only [cell, E, P, vec, Bool.false_eq_true, ↓reduceIte, sign, one_ne_zero,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · obtain ⟨e,m⟩ := aux (p+1) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,e]),m⟩
  · obtain ⟨e,m⟩ := aux (p+1-2) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp only [cell,vec,sign,e, Prod.fst_add, ↓reduceIte, one_ne_zero]; omega)
      (by simp only [cell,vec,e,Prod.snd_add,↓reduceIte,add_zero]),m⟩

def flip (b p : ℕ) := Nat.xor b (Nat.shiftLeft 1 p)
def readBit (b p : ℕ) := Nat.land (Nat.shiftRight b p) 1
def angle (h : Bool) (b p i : ℕ) :=
  Nat.xor (if h then i else Nat.xor i 1) (readBit b p)

def board (w k : ℕ) (o : Cell) (S : Finset Cell) (b : ℕ) :=
  ∀ r, cell w k r - o ∈ S ↔ b.testBit r = true

lemma update {w k b : ℕ} {o : Cell} {S : Finset Cell} (p : ℕ) (hb : board w k o S b) :
    board w k o (toggle S (cell w k p - o)) (flip b p) := by
  intro r
  have eq : cell w k p - o = cell w k r - o ↔ p = r := by
    rw [sub_left_inj]
    refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
    simp only [cell, Prod.mk.injEq] at e
    rw [e.2] at e -- replace the row in the first equality
    omega
  simp only [R_mo_404618_R2.toggle_mem, eq, hb r, flip, Nat.xor_eq, Nat.shiftLeft_eq', Nat.testBit_xor,
    Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : p = r <;> simp [h]

lemma bit_value (b p : ℕ) : readBit b p = if b.testBit p then 1 else 0 := by
  have h := Nat.testBit_zero (b >>> p)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h
  simp only [readBit, Nat.land_eq, Nat.shiftRight_eq', Nat.and_one_is_mod, h, decide_eq_true_eq]
  have := Nat.mod_lt (b >>> p) (by decide : 0 < 2)
  split <;> omega

lemma drive {w k p b i d : ℕ} {o : Cell} {S : Finset Cell} (h : Bool)
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hb : board w k o S b)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let u := angle h b p i
    let x := hop (pitch k h) p u
    moveAnt S ⟨cell w k p - o, vec (!h) i⟩ = ⟨cell w k x - o, vec h u⟩ ∧
    margin w d x = true ∧ u ≤ 1 := by
  let u := angle h b p i
  have hu : u ≤ 1 := by
    unfold u angle
    rw [bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  obtain ⟨e,m⟩ := walk h hw hp hu
  refine ⟨?_,m,hu⟩
  have turn : (if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)) = vec h u := by
    simp only [hb p, u, angle, bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  let a := if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)
  change (⟨cell w k p - o + a,a⟩ : Ant) = ⟨cell w k (hop (pitch k h) p u) - o,vec h u⟩
  rw [show a = vec h u from turn,e,sub_add_eq_add_sub]

def Rep (w k : ℕ) (o : Cell) (h : Bool) (s : Configuration) (b p q i j : ℕ) :=
  board w k o s.black b ∧
  s.first = ⟨cell w k p - o, vec (!h) i⟩ ∧ s.second = ⟨cell w k q - o, vec (!h) j⟩ ∧
  i ≤ 1 ∧ j ≤ 1

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def once (k : ℕ) (h : Bool) (f : Test) : Test := fun b p q i j =>
  let u := angle h b p i
  let v := angle h b q j
  f (flip (flip b p) q) (hop (pitch k h) p u) (hop (pitch k h) q v) u v

lemma advance {w k p q b i j d : ℕ} {o : Cell} {s : Configuration} {h : Bool}
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hs : Rep w k o h s b p q i j)
    (hp : margin w (d+1) p = true) (hq : margin w (d+1) q = true) :
    let u := angle h b p i
    let v := angle h b q j
    let x := hop (pitch k h) p u
    let y := hop (pitch k h) q v
    Rep w k o (!h) (step s) (flip (flip b p) q) x y u v ∧
    margin w d x = true ∧ margin w d y = true := by
  obtain ⟨hb,ha,hc,hi,hj⟩ := hs
  obtain ⟨ea,ma,ia⟩ := drive h hw hb hp hi
  obtain ⟨ec,mc,ic⟩ := drive h hw hb hq hj
  simp only [Rep,step,ha,hc,Bool.not_not]
  exact ⟨⟨update q (update p hb),ea,ec,ia,ic⟩,ma,mc⟩

def pairs (k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f
    (fun _ g b p q i j =>
      let u := Nat.xor i (Nat.land (Nat.shiftRight b p) 1)
      let v := Nat.xor j (Nat.land (Nat.shiftRight b q) 1)
      let s := Nat.xor (Nat.xor b (Nat.shiftLeft 1 p)) (Nat.shiftLeft 1 q)
      let x := Nat.sub (Nat.add p 1) (Nat.mul 2 u)
      let y := Nat.sub (Nat.add q 1) (Nat.mul 2 v)
      let a := Nat.xor (Nat.xor u 1) (Nat.land (Nat.shiftRight s x) 1)
      let c := Nat.xor (Nat.xor v 1) (Nat.land (Nat.shiftRight s y) 1)
      let t := Nat.xor (Nat.xor s (Nat.shiftLeft 1 x)) (Nat.shiftLeft 1 y)
      g t (Nat.sub (Nat.add x k) (Nat.mul (Nat.mul 2 k) a))
        (Nat.sub (Nat.add y k) (Nat.mul (Nat.mul 2 k) c)) a c) n

lemma pairs_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j)
    (hp : margin w (2*n) p = true) (hq : margin w (2*n) q = true)
    (ht : pairs k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[2*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hp hq ⊢
    obtain ⟨ha,pa,qa⟩ := advance hw hs hp hq
    obtain ⟨hb,pb,qb⟩ := advance hw ha pa qa
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih _ _ _ _ _ _ hb pb qb ht

/- A single margin check suffices for twelve moves. The remainder is
   checked separately so that an endpoint need not be padded in time. -/
def guardRun (w k n : ℕ) (f : Test) : Test := fun b p q i j =>
  margin w (2*n) p && margin w (2*n) q && pairs k n f b p q i j

def chunks (w k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f (fun _ g => guardRun w k 6 g) n

lemma chunks_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : chunks w k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[12*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    change guardRun w k 6 (chunks w k n f) b p q i j = true at ht
    simp only [guardRun, Bool.and_eq_true] at ht
    obtain ⟨B,P,Q,I,J,hB,hf⟩ := pairs_ok hw 6 (chunks w k n f) s b p q i j hs
      ht.1.1 ht.1.2 ht.2
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih _ B P Q I J hB hf

def exchange (s : Configuration) : Prop :=
  s.first = ⟨s.second.position - s.second.direction,-s.second.direction⟩

def finish (w k : ℕ) : Test := fun b p q i j =>
  margin w 1 p && margin w 1 q &&
    once k true (fun _ x y u v =>
      decide (cell w k x = cell w k y - vec true v ∧ vec true u = -vec true v)) b p q i j

def run (w k n : ℕ) : Test :=
  chunks w k (n/6) (guardRun w k (n%6) (finish w k))

lemma run_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : run w k n b p q i j = true) :
    exchange (step^[2*n+1] s) := by
  obtain ⟨B,P,Q,I,J,hB,hf⟩ := chunks_ok hw (n/6) (guardRun w k (n%6) (finish w k))
    s b p q i j hs ht
  simp only [guardRun,Bool.and_eq_true] at hf
  obtain ⟨b',p',q',i',j',hs',he⟩ := pairs_ok hw (n%6) (finish w k) _ B P Q I J hB
    hf.1.1 hf.1.2 hf.2
  simp only [finish, Bool.and_eq_true] at he
  obtain ⟨⟨_,ha,hc,_,_⟩,_,_⟩ := advance (d := 0) hw hs' he.1.1 he.1.2
  have eq := he.2
  simp only [once,decide_eq_true_eq] at eq
  rw [iterate_succ_apply',show 2*n = 2*(n%6)+12*(n/6) by omega,iterate_add_apply]
  simp only [exchange,ha,hc,Bool.not_not,eq.1,eq.2,sub_right_comm _ o]

/- A common path before the two trails intersect. Store 56 rows of 80
   bits in the shared certificates. Widen each row to the requested pitch
   before translating the two copies. -/
def spread (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => (b % 2^80) ||| (spread k n (b >>> 80) <<< k)

def slot (k p : ℕ) := p%80 + k*(p/80)

lemma spread_bit {k : ℕ} (_hk : 80 ≤ k) (n b r : ℕ) :
    (spread k n b).testBit r = true ↔
      ∃ p < 80*n, slot k p = r ∧ b.testBit p = true := by
  induction n generalizing b r with
  | zero => simp [spread]
  | succ n ih =>
    simp only [spread, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_shiftRight]
    have small (p : ℕ) (h : p < 80) : slot k p = p := by
      simp [slot,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    have large (p : ℕ) : slot k (80+p) = slot k p + k := by
      unfold slot
      rw [show (80+p)%80 = p%80 by omega,show (80+p)/80 = p/80+1 by omega,
        Nat.mul_add,Nat.mul_one,add_assoc]
    constructor
    · rintro (⟨a,c⟩|⟨a,p,t,u,v⟩)
      · exact ⟨r,by omega,small _ a,c⟩
      · exact ⟨80+p,by omega,by rw [large]; omega,v⟩
    · rintro ⟨p,hp,e,t⟩
      by_cases h : p < 80
      · rw [small p h] at e
        subst r
        exact Or.inl ⟨h,t⟩
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
        rw [large] at e
        exact Or.inr ⟨by omega,j,by omega,by omega,t⟩

def layer (k a b : ℕ) := spread k 56 b <<< a
def addr (k a p : ℕ) := a + slot k p

lemma layer_bit {k : ℕ} (hk : 80 ≤ k) (a b r : ℕ) :
    (layer k a b).testBit r = true ↔
      ∃ p < 4480, addr k a p = r ∧ b.testBit p = true := by
  simp only [layer,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,spread_bit hk,addr]
  constructor
  · rintro ⟨h,p,g,e,t⟩
    exact ⟨p,g,by omega,t⟩
  · rintro ⟨p,g,e,t⟩
    exact ⟨by omega,p,g,by omega,t⟩

lemma addr_inj {k a p q : ℕ} (hk : 80 ≤ k) (he : addr k a p = addr k a q) : p = q := by
  unfold addr slot at he
  have aux (r s : ℕ) (h : r/80 < s/80) : k*(r/80)+80 ≤ k*(s/80) := by
    have hh := Nat.mul_le_mul_left k h
    rw [Nat.mul_succ] at hh
    omega
  rcases lt_trichotomy (p/80) (q/80) with h|h|h
  · have := aux p q h
    omega
  · rw [h] at he
    omega
  · have := aux q p h
    omega

lemma layer_zero {k : ℕ} (hk : 80 ≤ k) (a : ℕ) : layer k a 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Bool.eq_iff_iff]
  simp [layer_bit hk]

lemma layer_read {k : ℕ} (hk : 80 ≤ k) (a b p : ℕ) (hp : p < 4480) :
    (layer k a b).testBit (addr k a p) = b.testBit p := by
  rw [Bool.eq_iff_iff,layer_bit hk]
  exact ⟨fun ⟨_,_,he,ht⟩ => addr_inj hk he ▸ ht,fun h => ⟨p,hp,rfl,h⟩⟩

lemma layer_flip {k : ℕ} (hk : 80 ≤ k) (a b p : ℕ) (hp : p < 4480) :
    layer k a (flip b p) = flip (layer k a b) (addr k a p) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases h : addr k a p = r
  · subst r
    rw [layer_read hk _ _ _ hp]
    simp only [flip,Nat.xor_eq,Nat.shiftLeft_eq',Nat.testBit_xor,Nat.one_shiftLeft,
      Nat.testBit_two_pow,layer_read hk _ _ _ hp,decide_true]
  · rw [Bool.eq_iff_iff]
    simp only [flip,Nat.xor_eq,Nat.shiftLeft_eq',Nat.testBit_xor,Nat.one_shiftLeft,
      Nat.testBit_two_pow,h,decide_false,Bool.xor_false,layer_bit hk]
    apply exists_congr
    intro u
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hu
    have ne : p ≠ u := by rintro rfl; contradiction
    simp [ne]

def fits (w k a : ℕ) : Prop :=
  w ≤ a ∧ (k < w → 56 ≤ a%w) ∧ a%w + 72 + (if w < k then 56 else 0) ≤ w

instance (w k a : ℕ) : Decidable (fits w k a) := by unfold fits; infer_instance

def room (p : ℕ) : Bool :=
  decide (p < 4480 ∧ 1 ≤ p/80 ∧ 1 ≤ p%80 ∧ p%80 ≤ 70)

set_option maxHeartbeats 1000000 in
lemma place {w k a p : ℕ} (hw : w ≤ k+1 ∧ k ≤ w+1) (ha : fits w k a)
    (hp : room p = true) : margin w 1 (addr k a p) = true := by
  simp only [room,decide_eq_true_eq] at hp
  unfold fits at ha
  have ha' := Nat.mod_add_div a w
  have hw' : 0 < w := by omega
  have X : w*(a/w+p/80)+1 ≤ addr k a p ∧ addr k a p + 1 < w*(a/w+p/80)+w := by
    rw [Nat.mul_add]
    unfold addr slot
    rcases lt_trichotomy k w with h|h|h
    · have e : k*(p/80) + p/80 = w*(p/80) := by
        rw [← Nat.succ_mul,show k.succ = w by omega]
      omega
    · rw [h]; omega
    · rw [if_pos h] at ha
      have e : k*(p/80) = w*(p/80) + p/80 := by
        rw [← Nat.succ_mul,show w.succ = k by omega]
      omega
  have e : addr k a p / w = a/w+p/80 :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]; omega)
  have hh := Nat.mod_add_div (addr k a p) w
  rw [e] at hh
  rw [bounds,e]
  refine ⟨by omega,by omega,?_⟩
  exact le_trans hp.2.1 (Nat.le_add_left _ _)

lemma addr_hop {k p i : ℕ} (a : ℕ) (h : Bool) (hp : room p = true) (hi : i ≤ 1) :
    addr k a (hop (pitch 80 h) p i) = hop (pitch k h) (addr k a p) i := by
  simp only [room,decide_eq_true_eq] at hp
  unfold addr slot
  cases h <;> interval_cases i <;>
    simp only [pitch,Bool.false_eq_true,↓reduceIte,hop,Nat.mul_zero,Nat.mul_one,
      Nat.sub_zero,Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  · rw [show (p+80)/80 = p/80+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  · have eq : k*((p+80-2*80)/80)+k = k*(p/80) := by
      rw [← Nat.mul_succ,show ((p+80-2*80)/80).succ = p/80 by omega]
    omega
  · rw [show (p+1)/80 = p/80 by omega]
    omega
  · rw [show (p+1-2)/80 = p/80 by omega]
    omega

def mark (v p : ℕ) := v ||| (1 <<< p)
def duo (k a c b : ℕ) := layer k a b ^^^ layer k c b

lemma duo_flip {k : ℕ} (hk : 80 ≤ k) (a c b p : ℕ) (hp : p < 4480) :
    duo k a c (flip b p) = flip (flip (duo k a c b) (addr k a p)) (addr k c p) := by
  unfold duo
  rw [layer_flip hk _ _ _ hp,layer_flip hk _ _ _ hp]
  simp only [flip,Nat.xor_eq, Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm]

def apart (k a c v : ℕ) := layer k a v &&& layer k c v = 0

lemma apart_iff {k a c v : ℕ} : apart k a c v ↔
    ∀ r, (layer k a v).testBit r = true → (layer k c v).testBit r = false := by
  constructor
  · intro h r hr
    unfold apart at h
    have e := congrArg (fun b : ℕ => b.testBit r) h
    simpa [hr] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    cases e : (layer k a v).testBit r
    · simp [e]
    · simp [e,h r e]

def covers (v b : ℕ) := ∀ r, b.testBit r = true → v.testBit r = true

lemma lift_covers {k v b : ℕ} (hk : 80 ≤ k) (a : ℕ) (hv : covers v b) :
    covers (layer k a v) (layer k a b) := by
  intro r
  rw [layer_bit hk,layer_bit hk]
  exact fun ⟨p,h,e,t⟩ => ⟨p,h,e,hv p t⟩

lemma mark_old (v p : ℕ) : covers (mark v p) v := by
  intro r h
  simp [mark,h]

lemma mark_new (v p : ℕ) : (mark v p).testBit p = true := by
  simp [mark,Nat.one_shiftLeft]

lemma duo_angle {k a c v b p : ℕ} (hk : 80 ≤ k) (hv : covers v b)
    (hp : p < 4480) (hd : apart k a c (mark v p)) (h : Bool) (i : ℕ) :
    angle h (duo k a c b) (addr k a p) i = angle h b p i ∧
    angle h (duo k a c b) (addr k c p) i = angle h b p i := by
  have sub : covers (mark v p) b := fun r t => mark_old v p r (hv r t)
  have ha (u : ℕ) : (layer k u (mark v p)).testBit (addr k u p) = true := by
    rw [layer_read hk _ _ _ hp,mark_new]
  have left : (layer k c b).testBit (addr k a p) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have E := lift_covers hk c sub _ e
    rw [apart_iff.mp hd _ (ha a)] at E
    contradiction
  have right : (layer k a b).testBit (addr k c p) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have E := ha c
    rw [apart_iff.mp hd _ (lift_covers hk a sub _ e)] at E
    contradiction
  simp only [angle, bit_value, duo, Nat.testBit_xor,left,right,layer_read hk _ _ _ hp,
    Bool.xor_false,Bool.false_xor,and_self]

def start (w k p q : ℕ) := initial (0,0) (cell w k q - cell w k p)

lemma beginAt (w k p q : ℕ) : Rep w k (cell w k p) true (start w k p q) 0 p q 0 0 := by
  refine ⟨?_,?_,rfl,by decide,by decide⟩
  · intro r
    simp [start,initial]
  · rw [sub_self]
    rfl

def Joint (n : ℕ) (h : Bool) (v b p i : ℕ) :=
  covers v b ∧ i ≤ 1 ∧
  ∀ w k a c, 80 ≤ k → w ≤ k+1 ∧ k ≤ w+1 → fits w k a → fits w k c → apart k a c v →
    Rep w k (cell w k (addr k a 2040)) h
      (step^[n] (start w k (addr k a 2040) (addr k c 2040)))
      (duo k a c b) (addr k a p) (addr k c p) i i

lemma seed : Joint 0 true 0 0 2040 0 := by
  refine ⟨fun _ e => e,by decide,?_⟩
  intro w k a c hk _ _ _ _
  simp only [duo,layer_zero hk,Nat.zero_xor,iterate_zero_apply]
  exact beginAt _ _ _ _

lemma together {n v b p i : ℕ} {h : Bool} (hs : Joint n h v b p i)
    (hr : room p = true) :
    Joint (n+1) (!h) (mark v p) (flip b p) (hop (pitch 80 h) p (angle h b p i))
      (angle h b p i) := by
  obtain ⟨hv,hi,hs⟩ := hs
  have hp : p < 4480 := (of_decide_eq_true (show decide
      (p < 4480 ∧ 1 ≤ p/80 ∧ 1 ≤ p%80 ∧ p%80 ≤ 70) = true from hr)).1
  have hu : angle h b p i ≤ 1 := by
    unfold angle
    rw [bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  refine ⟨?_,hu,?_⟩
  · intro r t
    by_cases e : p = r
    · subst r; exact mark_new _ _
    · simp [flip,Nat.one_shiftLeft,e] at t
      exact mark_old _ _ _ (hv r t)
  intro w k a c hk hw ha hc hd
  have old : apart k a c v := by
    apply apart_iff.mpr
    intro r e
    apply Bool.eq_false_iff.mpr
    intro t
    have E := lift_covers hk c (mark_old v p) r t
    rw [apart_iff.mp hd r (lift_covers hk a (mark_old v p) r e)] at E
    contradiction
  obtain ⟨ua,uc⟩ := duo_angle hk hv hp hd h i
  have A := (advance (d := 0) hw (hs w k a c hk hw ha hc old)
    (place hw ha hr) (place hw hc hr)).1
  rw [ua,uc] at A
  rw [iterate_succ_apply',duo_flip hk _ _ _ _ hp,addr_hop a h hr hu,addr_hop c h hr hu]
  exact A

abbrev Trail := ℕ → ℕ → ℕ → ℕ → Bool

def single (h : Bool) (f : Trail) : Trail := fun v b p i =>
  let u := angle h b p i
  room p && f (mark v p) (flip b p) (hop (pitch 80 h) p u) u

def tracePath (m : ℕ) (f : Trail) : Trail :=
  Nat.rec (motive := fun _ => Trail) f (fun _ g => single true (single false g)) m

lemma replay (m n v b p i : ℕ) (f : Trail) (hs : Joint (2*n) true v b p i)
    (ht : tracePath m f v b p i = true) :
    ∃ V B P I, Joint (2*(n+m)) true V B P I ∧ f V B P I = true := by
  induction m generalizing n v b p i with
  | zero => exact ⟨v,b,p,i,hs,ht⟩
  | succ m ih =>
    change single true (single false (tracePath m f)) v b p i = true at ht
    simp only [single,Bool.and_eq_true] at ht
    have hh := together (together hs ht.1) ht.2.1
    rw [show n+m.succ = n+1+m by omega]
    rw [show 2*n+1+1 = 2*(n+1) by omega] at hh
    exact ih (n+1) _ _ _ _ hh ht.2.2

structure Stamp where
  n : ℕ
  seen : ℕ
  bits : ℕ
  pos : ℕ
  dir : ℕ

def Ready (r : Stamp) := Joint (2*r.n) true r.seen r.bits r.pos r.dir

def follow (r t : Stamp) : Bool :=
  decide (r.n ≤ t.n) && tracePath (t.n-r.n)
    (fun v b p i => decide (v = t.seen ∧ b = t.bits ∧ p = t.pos ∧ i = t.dir))
    r.seen r.bits r.pos r.dir

lemma extend {r : Stamp} (hr : Ready r) (t : Stamp) (h : follow r t = true) : Ready t := by
  simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨V,B,P,I,hh,hf⟩ := replay _ _ _ _ _ _ _ hr h.2
  obtain ⟨hv,hb,hp,hi⟩ := of_decide_eq_true hf
  rw [hv,hb,hp,hi] at hh
  rw [Nat.add_sub_of_le h.1] at hh
  exact hh

/- A certificate may be split at any twelve-step boundary. Each link
   compares all five state components, including every board bit. -/
def Good (w k n b p q i j : ℕ) : Prop :=
  ∀ o s, Rep w k o true s b p q i j → exchange (step^[2*n+1] s)

lemma lastPart (w k n b p q i j : ℕ)
    (h : (decide (w ≤ k+1 ∧ k ≤ w+1) && run w k n b p q i j) = true) :
    Good w k n b p q i j := by
  intro o s hs
  rw [Bool.and_eq_true] at h
  obtain ⟨hw,ht⟩ := h
  exact run_ok (of_decide_eq_true hw) _ _ _ _ _ _ _ hs ht

def cut (w k m b p q i j B P Q I J : ℕ) : Bool :=
  decide (w ≤ k+1 ∧ k ≤ w+1) &&
    chunks w k m (fun r x y u v => decide (r = B ∧ x = P ∧ y = Q ∧ u = I ∧ v = J)) b p q i j

lemma link {w k n B P Q I J : ℕ} (m b p q i j : ℕ)
    (tail : Good w k n B P Q I J) (h : cut w k m b p q i j B P Q I J = true) :
    Good w k (n+6*m) b p q i j := by
  intro o s hs
  simp only [cut, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨r,x,y,u,v,ht,he⟩ := chunks_ok h.1 m _ s b p q i j hs h.2
  obtain ⟨er,ex,ey,eu,ev⟩ := of_decide_eq_true he
  rw [er,ex,ey,eu,ev] at ht
  rw [show 2*(n+6*m)+1 = 2*n+1+12*m by omega,iterate_add_apply]
  exact tail o _ ht

def offset (i : ℕ) : Cell := (↑(2*(i/45)+1), (↑(2*(i%45)) : ℤ)-44)

def Hit (i : ℕ) := ∃ m : ℕ, m ≤ 70347 ∧ exchange (step^[m] (initial (0,0) (offset i)))

def verify (z w k a c n : ℕ) (r : Stamp) : Bool :=
  decide (80 ≤ k ∧ w ≤ k+1 ∧ k ≤ w+1 ∧ fits w k a ∧ fits w k c ∧
    cell w k (addr k c 2040) - cell w k (addr k a 2040) = offset z ∧
    layer k a r.seen &&& layer k c r.seen = 0 ∧ 2*n+1+2*r.n ≤ 70347)

lemma certify {r : Stamp} (hr : Ready r) (z w k a c n : ℕ)
    (h : verify z w k a c n r = true)
    (hg : Good w k n (duo k a c r.bits) (addr k a r.pos) (addr k c r.pos) r.dir r.dir) :
    Hit z := by
  unfold verify at h
  obtain ⟨hk,hw,hw',ha,hc,he,hd,hn⟩ := of_decide_eq_true h
  have hs := hr.2.2 w k a c hk ⟨hw,hw'⟩ ha hc hd
  refine ⟨_,hn,?_⟩
  rw [iterate_add_apply,← he]
  exact hg _ _ hs

def Covered (mask : ℕ) := ∀ i : ℕ, mask.testBit i = true → Hit i

lemma one {i : ℕ} (h : Hit i) : Covered (1 <<< i) := by
  intro j hj
  simp only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  exact hj ▸ h

lemma union {a b : ℕ} (ha : Covered a) (hb : Covered b) : Covered (a ||| b) := by
  intro i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (ha i) (hb i)

def trial (r : Stamp) (z w k a c n : ℕ) : Bool :=
  verify z w k a c n r &&
    run w k n (duo k a c r.bits) (addr k a r.pos) (addr k c r.pos) r.dir r.dir

lemma check {r : Stamp} (hr : Ready r) (z w k a c n : ℕ)
    (h : trial r z w k a c n = true) : Hit z := by
  simp only [trial,Bool.and_eq_true] at h
  apply certify hr z w k a c n h.1
  intro o s hs
  have hv := h.1
  unfold verify at hv
  obtain ⟨_,hw,hw',_⟩ := of_decide_eq_true hv
  exact run_ok ⟨hw,hw'⟩ _ _ _ _ _ _ _ hs h.2

/- Between blocks on long narrow trails, many bytes of the board are
   zero. Each 16-bit record supplies a shift and a byte for the low end. -/
def unpack (n code : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f t => Nat.lor (Nat.shiftLeft (f (Nat.shiftRight t 16))
      (Nat.land (Nat.shiftRight t 8) 255)) (Nat.land t 255)) n code

-- Shared single-ant checkpoints at multiples of 200 moves.
def s0 : Stamp := ⟨0,0,0,2040,0⟩
lemma r0 : Ready s0 := seed

def s200 : Stamp :=
  ⟨100,
   0x3c0000000000000000007e000000000000000000ff000000000000000000ff000000000000000000fe000000000000000001fe000000000000000001fe000000000000000000ff00000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3c0000000000000000004200000000000000000087000000000000000000ff00000000000000000096000000000000000001a2000000000000000001dc0000000000000000008700000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1876, 0⟩
set_option maxHeartbeats 1000000 in
lemma r200 : Ready s200 := extend r0 s200 (by decide +kernel)

def s400 : Stamp :=
  ⟨200,
   0xc3000000000000000001c7800000000000000003ffc00000000000000003ffc00000000000000001ff000000000000000001ff000000000000000000fe000000000000000001fe000000000000000001ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000000184800000000000000002c1c000000000000000023f400000000000000001e000000000000000000123000000000000000000ca0000000000000000019200000000000000000009000000000000000005f880000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2044, 1⟩
set_option maxHeartbeats 1000000 in
lemma r400 : Ready s400 := extend r200 s400 (by decide +kernel)

def s600 : Stamp :=
  ⟨300,
   0x3000000000000000000070000000000000000000fc300000000000000000fc7800000000000000007ffc0000000000000001fffc0000000000000001fff00000000000000001fff00000000000000001fff00000000000000000fff000000000000000007ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3000000000000000000060000000000000000000b430000000000000000090480000000000000000541c000000000000000142f40000000000000001c10000000000000000010d600000000000000001019000000000000000009c90000000000000000060c000000000000000005e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2366, 0⟩
set_option maxHeartbeats 1000000 in
lemma r600 : Ready s600 := extend r400 s600 (by decide +kernel)

def s800 : Stamp :=
  ⟨400,
   0x180000000000000000033cc00000000000000007fde0000000000000000ff7f0000000000000000ffff00000000000000007ffc0000000000000001fffc0000000000000001fff80000000000000001fff00000000000000001fff00000000000000000fff000000000000000007ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1800000000000000000324c00000000000000007c920000000000000000b8470000000000000000f8fd00000000000000004380000000000000000168fc0000000000000001c42800000000000000010d000000000000000001019000000000000000009f90000000000000000060c000000000000000005e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2198, 0⟩
set_option maxHeartbeats 1000000 in
lemma r800 : Ready s800 := extend r600 s800 (by decide +kernel)

def s1000 : Stamp :=
  ⟨500,
   0x180000000000000000033cc0000000000000007ffde0000000000000007ff7f0000000000000007ffff000000000000000ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff00000000000000007fff000000000000000037ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1800000000000000000324c0000000000000005bc9200000000000000073847000000000000000478fd0000000000000009b38000000000000000086e3c000000000000000881f80000000000000009c6500000000000000008b99000000000000000081f900000000000000004e0c000000000000000035e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2528, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1000 : Ready s1000 := extend r800 s1000 (by decide +kernel)

def s1200 : Stamp :=
  ⟨600,
   0x3cc000000000000000007ff80000000000000000fffcc000000000000000fffde0000000000000007ff7f0000000000000007ffff000000000000000ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3cc000000000000000004ff800000000000000008cf4c00000000000000084d9200000000000000047947000000000000000435fd000000000000000981c000000000000000086c7c00000000000000088a780000000000000009c9300000000000000008bf5000000000000000081fb80000000000000004e0d800000000000000035e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1876, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1200 : Ready s1200 := extend r1000 s1200 (by decide +kernel)

def s1400 : Stamp :=
  ⟨700,
   0xc0000000000000000001c0000000000000000003fcc00000000000000003fff8000000000000000ffffcc00000000000000ffffde000000000000007fff7f000000000000007fffff000000000000007ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000000018000000000000000000294c00000000000000000c7f800000000000000086cf4c00000000000000944d9200000000000000207947000000000000003835fd000000000000007181c000000000000000046c7c00000000000000048a78000000000000000ac930000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2694, 0⟩
set_option maxHeartbeats 1000000 in
lemma r1400 : Ready s1400 := extend r1200 s1400 (by decide +kernel)

def s1600 : Stamp :=
  ⟨800,
   0x67e00000000000000000fff3c000000000000001ffffe000000000000001ffdff000000000000001fffff000000000000001ffffcc00000000000000ffffde000000000000007fff7f000000000000007fffff000000000000007ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x67e00000000000000000f813c000000000000001603c2000000000000001095070000000000000010760500000000000000106034c00000000000000944d9200000000000000207947000000000000003835fd000000000000007181c000000000000000046c7c00000000000000048a78000000000000000ac930000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2678, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1600 : Ready s1600 := extend r1400 s1600 (by decide +kernel)

def s1800 : Stamp :=
  ⟨900,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c7000000000000003834ff0000000000000071818200000000000000046f7c00000000000000048a78000000000000000ac9f0000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2358, 0⟩
set_option maxHeartbeats 1000000 in
lemma r1800 : Ready s1800 := extend r1600 s1800 (by decide +kernel)

def s2000 : Stamp :=
  ⟨1000,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe00000000000001fffffc00000000000001fffff800000000000000fffff0000000000000007ffff000000000000001fffff800000000000001fffff800000000000000f37ff800000000000000607ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c70000000000000038343f000000000000001c0d82000000000000017332bc00000000000001f211b80000000000000084b370000000000000000c0f50000000000000014c6f8800000000000001c10fe80000000000000093409800000000000000607128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2052, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2000 : Ready s2000 := extend r1800 s2000 (by decide +kernel)

def s2200 : Stamp :=
  ⟨1100,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe00000000000001fffffc0000000000000dfffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c70000000000000038343f000000000000001c0d82000000000000017332bc0000000000000c1211b80000000000000facb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2218, 0⟩
set_option maxHeartbeats 1000000 in
lemma r2200 : Ready s2200 := extend r2000 s2200 (by decide +kernel)

def s2400 : Stamp :=
  ⟨1200,
   0x3000c300000000000000777fe780000000000000ffffffc0000000000000ffffffc0000000000000fffdff00000000000000ffffff00000000000000fffffec0000000000000fffffde00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3000c300000000000000657fe480000000000000b5c0c1c00000000000008842b3400000000000008695a80000000000000080750f00000000000000806aeac00000000000009a4f392000000000000040048c700000000000004d8343f000000000000086c0d82000000000000087332bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3172, 0⟩
set_option maxHeartbeats 1000000 in
lemma r2400 : Ready s2400 := extend r2200 s2400 (by decide +kernel)

def s2600 : Stamp :=
  ⟨1300,
   0x180000000000000000033c0c30000000000000077ffe780000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x180000000000000000033c0c3000000000000006580e480000000000000b57f41c00000000000008b4003400000000000008693a8000000000000008075a300000000000000806b06c00000000000009a4f97a00000000000004005c8f00000000000004d83d9f000000000000086c0d82000000000000087332bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2686, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2600 : Ready s2600 := extend r2400 s2600 (by decide +kernel)

def s2800 : Stamp :=
  ⟨1400,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ad8d7400000000000008665a4000000000000008019b700000000000000806b2ec00000000000009a49bfa00000000000004005dcf00000000000004d83d5f000000000000086c0e82000000000000087334bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2202, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2800 : Ready s2800 := extend r2600 s2800 (by decide +kernel)

def s3000 : Stamp :=
  ⟨1500,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffff600000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ade17400000000000008666c4000000000000008017570000000000000080644ec00000000000009a4a7fa0000000000000400224f00000000000004d9335f000000000000086dd27200000000000008738aec000000000000089274e400000000000009acbf0e00000000000004a40f5600000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2034, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3000 : Ready s3000 := extend r2800 s3000 (by decide +kernel)

def s3200 : Stamp :=
  ⟨1600,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fb7ffc00000000000003fc7ffc00000000000003fc3ffe00000000000001f81ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ade17400000000000008666c4000000000000008017570000000000000080644ec00000000000009a4a7fa0000000000000400224f00000000000004d9335f000000000000086dd27200000000000008738aec000000000000089274e400000000000009acbf0e00000000000004a4094200000000000003ac669000000000000001010b1c00000000000001234cc400000000000003cc7fc400000000000003b426320000000000000108167a00000000000000f003cc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1558, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3200 : Ready s3200 := extend r3000 s3200 (by decide +kernel)

def s3400 : Stamp :=
  ⟨1700,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fb7ffc00000000000003fc7ffc00000000000003fc3ffe00000000000001f81ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa0000000000000402a44f00000000000004dbc15f000000000000086d00720000000000000873f4ec0000000000000892d8e400000000000009acdf0e00000000000004a4414200000000000003ac82900000000000000101125c00000000000001234b2400000000000003cc7ca400000000000003b425f2000000000000010815ba00000000000000f0024c00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2204, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3400 : Ready s3400 := extend r3200 s3400 (by decide +kernel)

def s3600 : Stamp :=
  ⟨1800,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fffffc00000000000003fffffc00000000000003fffffe00000000000001ff9ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa0000000000000402a44f00000000000004dbc15f000000000000086d00720000000000000873f4ec0000000000000886e8e4000000000000099ace0e000000000000049200420000000000000372129000000000000000a7325c00000000000000d00b2400000000000003013ca400000000000003ad65f2000000000000010395ba00000000000000f0024c00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2054, 0⟩
set_option maxHeartbeats 1000000 in
lemma r3600 : Ready s3600 := extend r3400 s3600 (by decide +kernel)

def s3800 : Stamp :=
  ⟨1900,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe0000000000001ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff007dc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa00000000000004c2a44f00000000000005fbc15f0000000000000bcd00720000000000000bd3f4ec00000000000009a6e8e40000000000000f9ace0e00000000000000120042000000000000103212900000000000001c47325c00000000000013780b2400000000000010c93ca4000000000000110d65f2000000000000106395ba00000000000009f0024c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2056, 0⟩
set_option maxHeartbeats 1000000 in
lemma r3800 : Ready s3800 := extend r3600 s3800 (by decide +kernel)

def s4000 : Stamp :=
  ⟨2000,
   0xc0003000000000000001d9fff800000000000003fbfffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff007dc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc000300000000000000199ffc800000000000002cb8313000000000000024903028000000000000140c34bc000000000000062de1740000000000000466b4400000000000000401e9700000000000000406e8ec00000000000005a4cbfa0000000000002cc2a44f00000000000039fbc15f00000000000013cd00720000000000000713f4ec00000000000005a6e8e4000000000000143ace0e0000000000003d520042000000000000379212900000000000001407325c00000000000019780b2400000000000016093ca4000000000000110d65f2000000000000106395ba00000000000009f0024c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3176, 1⟩
set_option maxHeartbeats 1000000 in
lemma r4000 : Ready s4000 := extend r3800 s4000 (by decide +kernel)

def s4200 : Stamp :=
  ⟨2100,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff00fdc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a6e874000000000000143acf1e0000000000003d5202c2000000000000379214900000000000001407345c00000000000019785b24000000000000160972a4000000000000110d65f2000000000000106395ba00000000000009f00e4c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1724, 1⟩
set_option maxHeartbeats 1000000 in
lemma r4200 : Ready s4200 := extend r4000 s4200 (by decide +kernel)

def s4400 : Stamp :=
  ⟨2200,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000000fffffdc0000000000000607fe180000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a68874000000000000143ac31e0000000000003d52b0c20000000000003790409000000000000014055a5c0000000000001978c724000000000000160982a4000000000000116199f2000000000000109801ba0000000000000860064c00000000000006040e180000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1576, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4400 : Ready s4400 := extend r4200 s4400 (by decide +kernel)

def s4600 : Stamp :=
  ⟨2300,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000000fffffdc00000000000006fffe1800000000000007fff80000000000000007fff80000000000000003ff0000000000000000019e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a68874000000000000143ac31e0000000000003d52b0c20000000000003790409000000000000014055a5c0000000000001978c724000000000000160982a4000000000000116799f2000000000000122101ba0000000000000b23864c000000000000069c8e180000000000000598f8000000000000000700080000000000000002610000000000000000019e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1416, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4600 : Ready s4600 := extend r4400 s4600 (by decide +kernel)

def s4800 : Stamp :=
  ⟨2400,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007ffffe180000000000007ffff8000000000000007ffff8000000000000003fff0000000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002c8fbc8f0000000000003999419f000000000000138300b2000000000000072ff56c00000000000005c68874000000000000145ac31e0000000000003d62b0c20000000000003450409000000000000013855a5c0000000000001578c7240000000000000e0982a4000000000000096799f20000000000000a2101ba0000000000005223864c000000000000719c8e180000000000004198f8000000000000004000080000000000000026610000000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2532, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4800 : Ready s4800 := extend r4600 s4800 (by decide +kernel)

def s5000 : Stamp :=
  ⟨2500,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007fffff180000000000007fffff000000000000007ffff8000000000000003fff0c00000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c7240000000000000e7182a4000000000000096299f20000000000000a28f1ba00000000000052343e4c00000000000071aa3f1800000000000041a491000000000000004019900000000000000026610c00000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1242, 0⟩
set_option maxHeartbeats 1000000 in
lemma r5000 : Ready s5000 := extend r4800 s5000 (by decide +kernel)

def s5200 : Stamp :=
  ⟨2600,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007fffff180000000000007fffff000000000000007ffffc00000000000001fffffc00000000000001fffff800000000000000ff71f0000000000000007e618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c7240000000000000e7182a4000000000000096299f20000000000000a28f1ba00000000000052343e4c00000000000011aa9f1800000000000041a4790000000000000010193c0000000000000138cf1400000000000001e26188000000000000008b30f0000000000000004e618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   940, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5200 : Ready s5200 := extend r5000 s5200 (by decide +kernel)

def s5400 : Stamp :=
  ⟨2700,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc000000000000fffffffc000000000001fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c724000000000000fe7182a40000000000012f6299f20000000000022928f1ba00000000000211343e4c00000000000237aa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1420, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5400 : Ready s5400 := extend r5200 s5400 (by decide +kernel)

def s5600 : Stamp :=
  ⟨2800,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000007ffffffc000000000000effffffc000000000000fffffffe0000000000007ffffffe000000000001fffffff8000000000003fffffffc000000000007dffffffc000000000007fffffffc000000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc0030000000000000019903c800000000000002cefd13000000000000024f05028000000000000166434bc000000000000074527740000000000000244b44000000000000002d2a7f00000000000000210956c0000000000000386a6ba0000000000002ab83c8f00000000000035bde19f0000000000000a27a0b20000000000005448756c000000000000a3068874000000000000825ac31e0000000000004f62b0c2000000000001c650409000000000000261055a5c0000000000045588c7240000000000047e7182a4000000000002ef6299f20000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3006, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5600 : Ready s5600 := extend r5400 s5600 (by decide +kernel)

def s5800 : Stamp :=
  ⟨2900,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffc0000000000000ffffffb0000000000000fffffff8000000000000fffffffc000000000000fffffffc000000000003fffffff8000000000003fffffff0000000000001fffffff0000000000007fffffff800000000000efffffff800000000000fffffffe0000000000007ffffffe000000000001fffffff8000000000003fffffffc000000000007dffffffc000000000007fffffffc000000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dc0000000000000745273c0000000000000244b40b00000000000002d2a7bc8000000000000210f571c000000000000386a6a7c000000000002ab83ca080000000000035bde1bb0000000000000a27a0b10000000000005448756b800000000000a3068876800000000000825ac3180000000000004f62b0c2000000000001c650409000000000000261055a5c0000000000045588c7240000000000047e7182a4000000000002ef6299f20000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2194, 0⟩
set_option maxHeartbeats 1000000 in
lemma r5800 : Ready s5800 := extend r5600 s5800 (by decide +kernel)

def s6000 : Stamp :=
  ⟨3000,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffc0000000000000ffffffb0000000000000fffffff8000000000000fffffffc000000000000fffffffc000000000003fffffff8000000000003fffffff0000000000001fffffff0000000000007fffffff800000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dc0000000000000745273c0000000000000244b40b00000000000002d2a7bc8000000000000210f571c000000000000386a6a7c000000000002ab83ca080000000000035bde1bb0000000000000a27a0bd0000000000005448756b800000000000a3068b6e400000000000825ac4eb2000000000004f62b012200000000001c65040a820000000000261055a452000000000045588c7084000000000047e718290800000000002ef6299f80000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2042, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6000 : Ready s6000 := extend r5800 s6000 (by decide +kernel)

def s6200 : Stamp :=
  ⟨3100,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffcc000000000000ffffffde000000000000ffffffff000000000000ffffffff000000000000fffffffc000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dcc00000000000074527012000000000000244b4ac70000000000002d2bf67d000000000000210ec38000000000000038695aec000000000002ab81ea040000000000035bdc3bae000000000000a27913fe0000000000054486e60c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2684, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6200 : Ready s6200 := extend r6000 s6200 (by decide +kernel)

def s6400 : Stamp :=
  ⟨3200,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffffe0000000000001ffffffec000000000000fffffffe000000000000ffffffff000000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f0304e00000000000016643344c000000000000745257fa000000000000244b220f0000000000002d2b97bf000000000000210f1ee20000000000003869668c000000000002ab812a040000000000035bdc3bae000000000000a27913fe0000000000054486e00c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2842, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6400 : Ready s6400 := extend r6200 s6400 (by decide +kernel)

def s6600 : Stamp :=
  ⟨3300,
   0xcc033c00000000000001ddfffe00000000000003ffffff03000000000003ffffffe7800000000001ffffffefc00000000000ffffffffc00000000000ffffffff000000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d030000000000024f01e4e48000000000016642d449c0000000000074544fd0400000000000244c9ebe0000000000002d20e8670000000000002104f2220000000000003869908c000000000002ab812b840000000000035bdf3bae000000000000a27913fe0000000000054486e00c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2828, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6600 : Ready s6600 := extend r6400 s6600 (by decide +kernel)

def s6800 : Stamp :=
  ⟨3400,
   0xcc033c00000000000001ddfffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d330000000000024f01e4e48000000000016642d3d1c0000000000074544017c00000000000244c97b08000000000002d20ed070000000000002104f7220000000000003869958c000000000002ab812d840000000000035bdf3dae000000000000a27917f60000000000054486f60400000000000a3068795c00000000000825a07dd2000000000004f6274f7200000000001c6503d6d200000000002610550492000000000045588f6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2046, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6800 : Ready s6800 := extend r6600 s6800 (by decide +kernel)

def s7000 : Stamp :=
  ⟨3500,
   0xcc033c00000000000001ddfffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000001ffffffff000000000003fffffffe000000000007fffffffc000000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d330000000000024f01e4e48000000000016642d3d1c0000000000074544017c00000000000244c97b0800000000001ad20ed070000000000026d04f722000000000004b869958c000000000004cb812d84000000000002ebdf3dae000000000000646117f60000000000052ef2f60400000000000a3bc0795c0000000000081a747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2216, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7000 : Ready s7000 := extend r6800 s7000 (by decide +kernel)

def s7200 : Stamp :=
  ⟨3600,
   0x60000000000000000000f0000000000000000061f0000000000000000ce1f3c00000000000001fffffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000001ffffffff000000000003fffffffe000000000007fffffffc000000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x600000000000000000009000000000000000006120000000000000000cc123c00000000000001c60b2e00000000000002af024d330000000000022ffde4e4800000000001be42d3d1c0000000000084544017c00000000000744c97b08000000000019d20ed070000000000025d04f7220000000000041869958c00000000000443812d84000000000002f3df3dae000000000000546117f60000000000051ef2f60400000000000a13c0795c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3324, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7200 : Ready s7200 := extend r7000 s7200 (by decide +kernel)

def s7400 : Stamp :=
  ⟨3700,
   0x7fe00000000000000000fff00000000000000061fff80000000000000ce1fff80000000000001ffffff18000000000003ffffff3b000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003fffffffee00000000007fffffffdc00000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fe000000000000000008010000000000000006100380000000000000cc10cf80000000000001c60d7118000000000002af0795330000000000022fff68de800000000001be42d43bc00000000000845443d8c00000000000744c97b64000000000019d20ed062000000000025d04f722a000000000041869958d40000000000443812d84000000000002f3df3dae000000000000546117f60000000000051ef2f60400000000000a13c0795c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2508, 1⟩
set_option maxHeartbeats 1000000 in
lemma r7400 : Ready s7400 := extend r7200 s7400 (by decide +kernel)

def s7600 : Stamp :=
  ⟨3800,
   0x7ff80000000000000000fff80000000000000061fff80000000000000ce1fff80000000000001ffffff98000000000003ffffffbb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ff800000000000000008010000000000000006101000000000000000cc10df00000000000001c60d7398000000000002af0794b30000000000022fff6c5e800000000001be42dbfbc00000000000845449bec00000000000744c9e514000000000019d20dd3f2000000000025d04ef47a000000000041869bd8ac000000000044381359b800000000002f3df29b600000000000054611a1a0000000000051ef2f9f400000000000a13c07f5c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3476, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7600 : Ready s7600 := extend r7400 s7600 (by decide +kernel)

def s7800 : Stamp :=
  ⟨3900,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b6f0000000000051ef2f9f100000000000a13c07f5c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2350, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7800 : Ready s7800 := extend r7600 s7800 (by decide +kernel)

def s8000 : Stamp :=
  ⟨4000,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003ffffffdccc0000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b690000000000051ef2f9f380000000000a13c07f5880000000000832747dd4000000000004d23f4f74c0000000001c770fd6d520000000002616550484100000000045648f6914100000000047ff18261210000000002ef6299990d00000000024928f1bb3e000000000299343e4ccc00000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1552, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8000 : Ready s8000 := extend r7800 s8000 (by decide +kernel)

def s8200 : Stamp :=
  ⟨4100,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003ffffffdccc0000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b690000000000051ef2f9f380000000000a13c07f5880000000000832744dd4000000000004d23f3774c0000000001c770fd6d520000000002616557c84100000000045648c6f14100000000047ff1ab1d210000000002ef6275c38d000000000249284fbcbe000000000299356a4ccc00000000024fabfb1800000000000261a4310000000000000230190c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1718, 0⟩
set_option maxHeartbeats 1000000 in
lemma r8200 : Ready s8200 := extend r8000 s8200 (by decide +kernel)

def s8400 : Stamp :=
  ⟨4200,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff1f000000000003fffffc1e000000000003fffffc0c000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054611ae90000000000051ef2f8b380000000000a13c07f9880000000000832744cf4000000000004d23f3634c0000000001c770fd6fd20000000002616557d7c100000000045648c6fb4100000000047ff1aa5e210000000002ef6274918d000000000249284f8cbe000000000299356a2acc00000000024fabfb0900000000000261a4310900000000000230190c1200000000000238cf140c000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2360, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8400 : Ready s8400 := extend r8200 s8400 (by decide +kernel)

def s8600 : Stamp :=
  ⟨4300,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000001ffffff80000000000001ff71f700000000000003ff618600000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc00000000024fabfd09000000000002618d808900000000000230e640920000000000023899808c00000000000143e1e6800000000000010b30f300000000000003876186000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1256, 0⟩
set_option maxHeartbeats 1000000 in
lemma r8600 : Ready s8600 := extend r8400 s8600 (by decide +kernel)

def s8800 : Stamp :=
  ⟨4400,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000003ff71f700000000000003ff618600000000000003ff00000000000000000ff800000000000000000ff8000000000000000007f80000000000000000037000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc000000000279abfd09000000000002648d80890000000000022c664092000000000000ce19808c0000000000025be1e6800000000000032b30f30000000000000017618600000000000001c100000000000000000a3000000000000000000f50000000000000000005e80000000000000000033000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   620, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8800 : Ready s8800 := extend r8600 s8800 (by decide +kernel)

def s9000 : Stamp :=
  ⟨4500,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc000000000279abfd09000000000001648d8089000000000001ec664092000000000000a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1424, 0⟩
set_option maxHeartbeats 1000000 in
lemma r9000 : Ready s9000 := extend r8800 s9000 (by decide +kernel)

def s9200 : Stamp :=
  ⟨4600,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000068454476ec0000000000c144c8d814000000000166d20c9db200000000011ed04e363a000000000082469bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2694, 0⟩
set_option maxHeartbeats 1000000 in
lemma r9200 : Ready s9200 := extend r9000 s9200 (by decide +kernel)

def s9400 : Stamp :=
  ⟨4700,
   0x180000000000000000003800c0000000000000007fffe0000000000000007ffff0000000000000067ffff0000000000000cedfffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0x180000000000000000003000c00000000000000053ffa000000000000000780090000000000000064c1050000000000000ccc8dee0000000000001c7057358000000000002ae2795f30000000000022ebf6cfe800000000001bbe2db5bc000000000068794476ec0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3330, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9400 : Ready s9400 := extend r9200 s9400 (by decide +kernel)

def s9600 : Stamp :=
  ⟨4800,
   0xcfff0000000000000001dfffe000000000000003ffffe000000000000003ffffe00000000000000ffffff00000000000000ffffff0000000000000cfffffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff00000000000000019003e000000000000002c00320000000000000021200e0000000000000080e00900000000000000e6c1050000000000000cd28dee0000000000001c7057358000000000002ae2795f30000000000022ebf6cfe800000000001bbe2db5bc000000000068794476ec0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3634, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9600 : Ready s9600 := extend r9400 s9600 (by decide +kernel)

def s9800 : Stamp :=
  ⟨4900,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000fffffffe00000000000cffffffff00000000001ffffffdff00000000003fffffffff00000000003fffffffff00000000001ffffffffe00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044a00000000000cd28dece900000000001c705734e100000000002ae2795f27000000000022ebf6cf5f00000000001bbe2db5620000000000687944768c0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3308, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9800 : Ready s9800 := extend r9600 s9800 (by decide +kernel)

def s10000 : Stamp :=
  ⟨5000,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffc000000001ffffffffff0000000000ffffffffff80000000037fffffffff8000000007ffffffffe7000000000f9ffffffff6000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d803c00000000166e20c9dab40000000011ec84e3635000000000082769bd4a7800000000325b813a43680000000046f3df335a30000000008854606ae96000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2824, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10000 : Ready s10000 := extend r9800 s10000 (by decide +kernel)

def s10200 : Stamp :=
  ⟨5100,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffff800000007ffffffffe7fc0000000f9ffffffff7f00000000ffffffffffbf800000007effffffff9f800000007ffffffffe0f00000000fffffffffec600000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434c0000000046f3df335a09c00000008854606ae95500000000811ef018b3b7800000004213cbff98968000000064327fccf40f00000000bcd23bb634c6000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2498, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10200 : Ready s10200 := extend r10000 s10200 (by decide +kernel)

def s10400 : Stamp :=
  ⟨5200,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ff80000007ffffffffe0ff0000000fffffffffec7f0000000ffffffffffe3f80000007ffffffffff1f80000007dfffffffff0f00000007ffffffffff0600000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894d800000064327fccf40ca0000000bcd23bb634c5600000008c770ad6fd23780000004616507d7c116800000049648a6fb410f000000063ff1be5e2106000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2016, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10400 : Ready s10400 := extend r10200 s10400 (by decide +kernel)

def s10600 : Stamp :=
  ⟨5300,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ff8000007dfffffffff0ff0000007ffffffffff07f0000003ffffffffff03f8000003fffffffffe01f8000003fffffffecc00f0000003ffffff1f000060000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114b80000049648a6fb410c900000063ff1be5e2105500000006f6278918d03480000014928458cbe016800000199356c2acc00f000000179abfd09000060000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1854, 1⟩
set_option maxHeartbeats 1000000 in
lemma r10600 : Ready s10600 := extend r10400 s10600 (by decide +kernel)

def s10800 : Stamp :=
  ⟨5400,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ffc000007dfffffffff0ffe000007ffffffffff07ff000003ffffffffff03ff800003fffffffffe01ff800003fffffffecc00ff000003ffffff1f00007f000003ffffff9f00003f800003ffffff9e00001f800003ffffff8c00000f000003ffffff80000006000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114e40000049648a6fb410c8e0000063ff1be5e2105390000006f6278918d032f8000014928458cbe015380000199356c2acc00d100000179abfd09000059000001648d8089000034800001ec664092000016800003a219808c00000f000003dde1e680000006000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1370, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10800 : Ready s10800 := extend r10600 s10800 (by decide +kernel)

def s11000 : Stamp :=
  ⟨5500,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ffc000007dfffffffff0ffe000007ffffffffff07ff000003ffffffffff03ff800003fffffffffe01ffc00003fffffffecc00ffe00003ffffff1f00007ff00003ffffff9f00003ff80003ffffff9e00001ff80003ffffff8c00000ff00003ffffff80000007f00007ff71f700000003f8000fff618600000001f8000fff00000000000070000ff800000000000060000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114e40000049648a6fb410c8e0000063ff1be5e2105390000006f6278918d03238000014928458cbe014e40000199356c2acc00c8e0000179abfd09000053900001648d8089000032f80001ec664092000015380003a219808c00000d100003dde1e680000005900004ad30f30000000388000fb761860000000168000f2d00000000000030000db00000000000006000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   886, 1⟩
set_option maxHeartbeats 1000000 in
lemma r11000 : Ready s11000 := extend r10800 s11000 (by decide +kernel)

-- Packed intermediate boards for splitting the longest runs.
def b12_1 := unpack 552 0x39803fd00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff3399f997b1910309a38d0109ef8f03095f8f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f7d08b18e2109478f4108b18f2108478e1d09b18d0d0a858a0109b387330c1f08857b030ac90d4780030abd081b0b5f80bd08ab08ff095d7d2309c908210a317d19092f09fb09157f0709fd087d08b17b0b0cb30837086b7d2b0917093d0ad97d4d0b0f0817087d780108430c5309597b010c9108650abb7b070cd309d909c77a070911145b7a010a21084f0be783f108ff088b08ad80010893082309f57f0109d108a5093d7f0109f109b90819831908270d918503085b0a51850109e709298605094908318a110911913f0af389010803099d8805089109890f037d810c2d103f08c36b010c0908e3128d08c95d030f070bf9098d08810987080761f3080108a70dc1094108e709e5590109c10dbb08050a930a1f0a515c010a970b4d0a3708070c390bf962af08c10d6d08750a4308c508115a0108190ea70d9509250afb08755e3f0853097b089b081508f7087f088d5b030889094308f5080708c708cd09df6215084f08e10b010a77083f0a015e010b6108a308f30d570ae9089f61090895086308e708f109ab0e5f6039084d0a2f08870a370a5109615b0108e108450915095f08110a0908e35d05086108dd0b7d08b30a8d0a0108575a090a3509cf087908790ad908d508bd5c0f084f08c30a55089108f70b9d085f55030aed085f089908fb085108bb09d1096353030957083f08d709bf09b9095b08150ac1530b093309a90a010841085708f3086909b9541108bd087f084709ab089b085108430b295101081d087b082108c508430b29098b0b1953010861085f08a308dd0b0f09f308db082d581508af0a2108cb0b070a05089f09a757090a3d0969085f1031085b0e615709089109490c9f09010805086508895701080908670f750a050d050a4957050af708990961081f0881080b0da35c71082d0a2f0a910813097109156349092b0a8f0a9d0c530a1f6103098b081711c50da7096d698b08650f0109070833081b672308f71621133f66190857160f13036c4b2b03620109f19003088d979397335500ff00ff00ff00ff00ff00ff00ff00
def b40_1 := unpack 807 0x33a7dd9e01098f9d03095f9d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c0309479d0508b19c030947593310cf340508b1593309410917310309475bb308bf0a4d0833280508b15501094f090308c908c92503094759050899080b084f0847240508b15a0108d10851105f220309475f090b99082f0861230508b15d0108690ded080722030947610b0841097b0891230508b16107080d09650863220309475e0508570d4b0861220508b1636b09f708cf09d71f0309476429080f0a8b08fb1f0508b164090a3908bd08811e0309476e0b080f09571e0508b1661308d30a1f09e91b03094769ed094108a708b91b0508b1610909c7098d086b086919030947610f0a6b088308010949190508b1601b08670bc708ed0941180309475d03095b093d0b610ac1190508b1601f082709b5085f08331b030947636f0b410a1d0cdd190508b15f010a810aaf090108931803094763090b5708c708470cff130508b161010bb7090308df0f81100309476509086d081d108109070f0508b1671308b50a810d0109070d03094766030929090d17810e0508b16c030af1086112a50c0309477361087d17f70b0508b171110a47089f08ff084d090309477001083b0b670a07100508b176690cb9095f09fd08030947710d088909e309490a0708e508b1721f087b0887088309f5099309476801089108ad09ff0c8f083f081d08b16b0f08d1084f0841084b09870821092f6a050895086f0809082708390be7082d690109130b0909b70a750809080f089b67010805091708250a9d097f0c09081d66010b53085b0a1d0a3109bd088108456a09088309150989093308c3098f08b1690709530bbb0843096708a1083f0963650110e1080f08a30835083f08d1096764010aff0f2908930bc109cb0c8b65010b0b0a5b08cd0a51090708f108fb67010cbf08a9098b091108790cfb6e0308d1091508270887096b08c709977447097709f508d508b50839082d75e9090108c50a310c1308e7700108fd0c290a3b081708b509076f01082908530eb708650ae308517103081d0af5084708e508750b057533084f0813082d081908d708cb720509d50867084d082b0aa1091f7725080f0865084b0deb0a017603096d0b35099f080109337405085308d7091b08bd090d08257405081b0c090aeb08c7094f7cdd09e1089508e3081f0b5579bf08d70a0d0a7d1269730509a908db095f0871112d730309b108030867090110037b2909e309030881100378270b9b096d09478a71099508cf08218c1308ed093f08f18b030af309e1083f95a7094d08018d010b330975951f0891085f94070b0d093394090b3508a9910108af0ec19507092108c195070901082199430d0d98130d1f9dcf08f3c300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b128_1 := unpack 858 0xf391030d010949944908810bc78a0108c909410be58b050913084108678c11084d0ac1083d8c2d0b3908358e01093309610ba5904f0d9308f908b38a6b0cc708f509c9863308dd087f09db08c7810708e30c53084f09df800508cd08e308190d618549085b0861080508078309091909b1084d089181010bff0873085309638301083309050ae10861850109d9083f08a509d7850308db094d080d08fb8acb0a19095308818c0d0a9b085108578c7f094309e509e98a030cb7083b08b989050dd1081b08698505085b08db08950949872509b509d10c41860908f908e10fb18911081f096509a18d5708790aa908a387030ed1087d081b87010a09085d0a558a010bdd0afb086f8a03087908e10ad70983861f09610add0ad708937f030b890cc309d70819840b09c9092b09ed08077d0508c5096108fd084b08c57e0f0b950aef09c30aab839f0aa7096108350921801f08490c530b6508478209099b09250a8908457f010a85080508f10ad57c030b2308bb083f0935080b7b0f090908ef088b09d109077a0b0843082f088509fd0b977a0909cb099108f90abd0965790509af0c150801082308cd7a090a0708b9081f08510933790708590bc7083d09f9083b7c1d080b0b6109030d9f7a010a4d0a310973089d08d77f150a5d08d10cf708517d1b0889093108ed082b08f37c1909cf08e5091f09b709e97b5b08c9094f0ac908370979793d097b0897089b0b77096d790b098f08a90849099d0ae17813082b0969080d0ac509717a1d09d10c8508d108d7087376010b0108630c81087509fd7601094708d10d75084f087f7907089b0add0aad08a909d37b1d08b5088708630a4708c779010ca10a9b0b8d08c17e0108e3092909b1089908d986070ad70c8f0a6982010ae9089b08a108f38505080308130b7f089980010be109110aaf0897841308d910cf0ae1877508e90b01087588030c110c030987888509150d01084587a1096715878881085f1527894d081b12038c7908e59c2d09d79ef508879601081b08319b7108339c2309d3990708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708d39d0308f5a587a5334e00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b264_1 := unpack 769 0x30aff08f38a191179870b14c7830108090f2581010a070a0109b3837309c10a110abb771908a50a6f08670aa9710108c70a1508cd083708676f0108570927089508f10a25768b08af08db083d0937740309ef088b086d09b508c76d0108a108e50a4709d109a76e03090b0a19081b11b16f0b08370a41089308b50b896f2308d90a27081b0a6708a76a010b2709d309f509510a256c19095b08810ae9080d08036f23087908ef089908ad0d416701092109a308030857099509b166010b1108ef0801088b083b0a4d66010a210979087f08f30a490871660309430a9f08f3083d08030a4d682f0969081d08db0a69088908716723093b0885086b09fd08230a4d62010a6108650a1f085f0d8908716101094b0a91099b08ed0c430a4d666308ff0bdf082f0921090908716403087b0a4f0b91088d08030a4d6529082509110863095f0c0908716319089309ad088509b30c030a4d5e01087908ab08fd0809150908715d0109c9081b0f8914030a4d5e0708b108990d49180908715a0108d10a330d2318030a4d5b0708bb08c308cd200908710ac3522509d30cf3200309270829094f4b7d08bb0cc32409087f087908e1470f082d32030805093909874adb36010905086d0ac949033701081f0a11095f420b08cd0f330e031b0308f7083f084f41070ae90d33083f08f920c7081509a34101094b098109cd088308131905081708cd0b8f3d0308030801094b088309051a2f099b0865092143030c050865080d082f1a4308270a1308814e010881084908dd1723090f09970b054e010ba109d117030897088b084508274f010d7d097f1bb708cf0839094d5001080108e5085b140908250bcf0be5500108690953085d178b08630b01089b53b30caf0a8f100108550a6908f708394d070afd0941089f1103087d0801081f0a474f1308cd0f59110108e3094d0bed083952710afd085b182f096309610d47502d0ad1091d15030a990867094508394a05091d0861088f1df308bf0a430947470308d5082b0b612007085d090508394b6f09410a092203089f0a03094747050fab099727930d0508394503082f093108c9220312030947460b0a130da936050839498b0af30af935030947440909210fdd3705083947110be108933803094740010833089108c33b0508393f0d0833081f430309473d071101450508393f1309614a0309473c030acf4d050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203095f910109a799dd9a599b7796030960ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b264_2 := unpack 1066 0x30aff08f38a191179870b14c7830108090f2581010a070a0109b3837309c10a110abb771908a50a6f08670aa9710108c70a1508cd083708676f0108570927089508f10a25768b08af08db083d0937740309ef088b086d09b508c76d0108a108e50a4709d109a76e03090b0a19081b11b16f0b08370a41089308b50b896f2308d90a27081b0a6708a76a010b2709d309f509510a256c19095b08810ae9080d08036f23087908ef089908ad0d416701092109a308030857099509b166010b1108ef0801088b083b0a4d66010a210979087f08f30a490871660309430a9f08f3083d08030a4d682f0969081d08db0a69088908716723093b0885086b09fd08230a4d62010a6108650a1f085f0d8908716101094b0a91099b08ed0c430a4d666308ff0bdf082f0921090908716403087b0a4f0b91088d08030a4d6529082509110863095f0c0908716319089309ad088509b30c030a4d5e01087908ab08fd0809150908715d0109c9081b0f8914030a4d5e0708b108990d49180908715a0108d10a330d2318030a4d5b0708bb08c308cd200908710ac3522509d30cf3200309270829094f4b7d08bb0cc32409087f087908e1470f082d32030805093909874adb36010905086d0ac949033701081f0a11095f420b08cd380308f7083f084f41070ae93dc7081509a34409082d3905081708cd0b8f3d0308032bc30833092f099b086509214303230308c30ac9094308270a13088168230a330ba3090f09970b0564050bf30ac50897088b08450827650708930b0108b708cf0839094d684f0a4b0a7508250bcf0be55d01088f089508590b8b08630b01089b5c030a9f080b0b8d08550a6908f708395f5d088f0a51080b087d0801081f0a475e190899098d080508e3094d0bed083955010a190dc70831082f096309610d4759410be30b8d09730a990867094508395409094909d50d870df308bf0a4309475001082d0981080508311107085d09050839569d091b09a308791003089f0a0309474e01095b08a108ad094116930d050839521d0837080b0dc51103120309474d010883085b08090815260508394d0708fd0b4f09452903094751eb08b709ef086b290508395181085108070855290309474a0309eb099508872f0508394f070a2f0a212f0309474a2f089b0895082d3105083946070935082d0a893103094747090a070825081732050839481908d908610acd3003094748010ab3080308c9310508394801086709fd08cd310309474c1d0b410833340508394ff30e3335030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479305083992030947930508399203094793050839920309479101099b99c99a559b6f9a2d990f99030900ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_1 := unpack 1044 0x3c90fc92dc94bc935c953c1030865c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813670308ff50010ae55c1908ff0901540708135a19090f0a0308d34a010ae5570b0b090a010b274a070813597908410d0b091148010ae5571708ed088108a108c14a070813530b085f09c109b7094149010ae551070aeb092308b709d74c070813510709610aa70825085f4b010ae54e0109b7086f088908ab0ab348070813541908cb092708c70c4946010ae54f05080509fd09c7080f0847480708134a0109a90b2b090909b1082547010ae5490108b70947089509c108f34e0708134d03085b08b708b108b3087d4a010ae54b05091f0873084d09e308854c0708134d330ba10c9908eb08ab4b010ae548110871082d0aeb09e308e54e070813471d08bb099f080508590a594d010ae547110833084b09b7096508a35007081344010b3708a3082f093108474f010ae5471509750ab30ce1093d520708134533087b08d3098108ed084551010ae53f01088b090909fd0a790a1f54070813420509d50827090709f3084752010ae5410508e50a3d09d1082f0845550708133c0108010a610823083309a358010ae53b0109450869098709b9095b5a0708134ab50925094b096f5a010ae53c15089b08b709f90a4508295a07081338050c2d096d08b1080f0a3158010ae53b45086f09bb08cb08850a855b0708133501083f093308af0a0f0ca75b010ae539250961086308ed08b308075f070813361108bf0827085708c3083361010ae535130d5308510e03690708133019082b09e908e776010ae52b0308010d05095b780708132c1709450b1309e176010ae52d4708070b6d0871790708132d43088309b1088179010ae52a0709fd08f1091f7d070813260508bf08f30ad57f010ae51703115508a308f9085f810708130d330a090a0108c30bab0b0380010ae50dff0a210a030a0b088f0a118871083109cd08e1090109c10afd08e30833832708290915088508410a7b08dd09930a2980070a4d090908070d27082d0989086308c7810908cb0b4f08270a0908830a0f085f082f81070813089f0c4b0a1f0809088309e508bf80010ae5084f0a2d0825088909950b43095582070b93087d09bd08c70f05088d0b2d840908cb081109b7097b09f108a5084508b3897108350a1f08af0b4f086f09a3088b850108390ea509050adb0843097d085f89070be908e90c8d0951086108f108d78701097709c309ff0cd9086d085b09d18b07097b08d309ad089d08e5088d0bb38a010a0b084b0a91092509b5092b09e98c0d096f08c30951088d0ae109c1087988010a89094d0a370a15089b093f086d88010947083f09b7086908830c5909e18a0108730aaf08290b4f09fb0e518c0108070a47080d0929087108010ab38c070bcb080708cd09e9081308eb087d90730a0f08fb0a39089b080d0a3f8d01080f089d0b6d083d0825080b08639339088508c10801080109870b03920108d9084b08bb0a37099da0030b23099309b70a19a30708bb0ae10ab709e3a40708990b570aa90aa59d01080309df0a9108ed08a7a00b0937096508550d3fa6830a3b09bbaf010833094f08c9b5330ac30969bf2f0ac1bf7309c1bd090bb1c035081dbf03089fc793c3037800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_2 := unpack 1503 0x2bc977c94dc9bbc1030895c10708d3bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813670308ff50010ae55c1908ff0901540708135a1909090a0308d34a010ae5570b0a350b010b274a070813560f0aa10e0b091148010ae5560b08df098108a108c14a070813530b09b708c109b7094149010ae5543908fb082308b709d74c070813510709750aa70825085f4b010ae54e0109bb086f088908ab0ab34807081351030bbb092708c70c4946010ae54f0508bd09fd09c7080f0847480708134a0109bd0b2b090909b1082547010ae54a03086b08e7089509c108f34e07081353d70a3708bd08b3087d4a010ae54b0509190883085309e308854c07081349030831085f0bbd08eb08ab4b010ae5440108170bf708dd0ce308e54e070813471d08bb086709fd08590a594d010ae547110833095309c9086508a35007081344010b3709af085d083108474f010ae5450509fd080d08910821093d52070813441908cf09eb085f092d084551010ae53f01088f0bb109e508110a1f54070813441508b309d108f708d3084752010ae5420b08c9084708770acf0845550708133c01090b08c50993082709a358010ae53b0108270a7d08f709a1095b5a070813420508b5093d094b096f5a010ae53c1508ab08cd09190a4508295a07081338050a1309050ad1080f0a3158010ae535010b8509bd0b4b08850a855b0708133501096909730845090f0ca75b010ae534010abd0c17085d08b308075f07081332010b8d082509fb08e3083361010ae5340908bd0cf708c1080369070813327108950861092974010ae52e110a9309f309397707081328010947084f0823080776010ae52b11081f0ddd08e9790708132d43088309ad08cb79010ae5280108df08bf09d7087f78070813270b087f08e7089f0a4176010ae5170312ab084708f508490887780708130d330a090c070cc509b9083f08c577010ae50dff0a210a03090508c70b7108238071083109cd08e10c0b0c4f08d308b108857f2708290a2b09150d8f09f709a7089308f17c070a4d090908070d27082d0989095b0b817d0908cb0b4f08270a0908830eed08f908757d070813089f0c4b0a1f09130a01092f082d82270aa908e108990ab10aa50ac50b2183070b93087d09e108c7132d0889089185270ab1081308f30b630bcb0cfb0801867108350a7309d70a6708af0b1b0ab1810108390a0108eb0adb09d708db08f30a178407081d095709a109c508fd0853089509e78301097709c10903097b0b5d0b310ac5850108cf087708a3081909b1093108f509f786010d5908970be108fd08ff082f0a058803099b083d0a130ae908750975084b8c090a41088909eb08910a9b088f0817880108230da108b7083d090d08cf0a858d17095708f708f908c108d308e309318a010a1d08dd081b0aa70a53083f08e18b070bcb0967086308b509dd08e9080d8f730ddf08070859096709070a758a010b7d082108af094b089909dd08678e070d0508b9088d09f109490b538f01081908490807093f096d085f08518f010825087b083308b3081f083d0907920f08db083309170ac9096f0a99930f08cf0d59080908cd082508d18f0108ad0b5d0a5908730ddb086994650bfb089108bb098708d9083d8f070d91089f09e70a9f084b08c3900709f7099908550bc5097109c39205080308210b730a9308cda48708210909098d09c39b0509010fcd08ef0ce39a0108c10d2d0ccd0801a001080f0c45099f0881aa79080f0cd1098fb2790a350813b70108e70a75bf010985c72dc7031500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_3 := unpack 1806 0x3cb33c50b0813bc010d19c2370b13bdbf0c79b81709a90803b71308c70817b9350d95b80508670badb30109570bf9b4010a570a8bbc930c17b70309970873c0470881be090a47c135089fc1230815c11d08f3c01f09cbc11308abc00b0973c011094bc1110833bf0f0a2bc01309e3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010defc123081fbc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813670308ff4d010de55c1908ff0901542308135a1909090a0308d347010de5570b0a350b010b274a230813560f0aa10e0b091145010de5560b08df098108a108c14a230813530b09b708c109b7094146010de5543908fb082308b709d74c230813510709750aa70825085f48010de54e0109bb086f088908ab0ab34823081351030bbb092708c70c4943010de54f0508bd09fd09c7080f0847482308134a0109bd0b2b090909b1082544010de54a03086b08e7089509c108f34e23081353d70a3708bd08b3087d47010de54b0509190883085309e308854c23081349030831085f0bbd08eb08ab48010de5440108170bf708dd0ce308e54e230813471d08bb086709fd08590a594a010de547110833095309c9086508a35023081344010b3709af085d083108474c010de5450509fd080d08910821093d52230813441908cf09eb085f092d08454e010de53f01088f0bb109e508110a1f54230813441508b309d108f708d308474f010de5420b08c9084708770acf0845552308133c01090b08c50993082709a355010de53b0108270a7d08f709a1095b5a230813420508b5093d094b096f57010de53c1508ab08cd09190a4508295a23081338050a1309050ad1080f0a3155010de535010b8509bd0b4b08850a855b2308133501096909730845090f0ca758010de534010abd0c17085d08b308075f23081332010b8d082509fb08e308335e010de5340908bd0cf708c1080369230813327108950861092971010de52e110a9309f309397723081328010947084f0823080773010de52b11081f0ddd08e9792308132d43088309ad08cb76010de5280108df08bf09d7087f78230813270b087f08e7089f0a4173010de5170312ab084708f508490887782308130d330a090c070cc509b9083f08c574010de50dff0a210a03090508c70b71082377010931083109cd08e10c0b0c4f08d308b108857701080708290a2b09150d8f09f709a7089308f17c230a4d090908070d27082d0989095b0b817d4108cb0b4f08270a0908830eed08f908757d230813089f0c4b0a1f09130a01092f082d7a0108070aa908e108990ab10aa50ac50b2183230b93087d09e108c7132d088908917d0108070ab1081308f30b630bcb0cfb08017d01093108350a7309d70a6708af0b1b0ab17e010b390a0108eb0adb09d708db08f30a178423081d095709a109c508fd0853089509e780010c7709c10903097b0b5d0b310ac582010bcf087708a3081909b1093108f509f78301080f085908970be108fd08ff082f0a058811093b083d0a130ae908750975084b8e9b08c1088909eb08910a9b088f081786010a370da108b7083d090d08cf0a858d81095708f708f908c108d308e309318c23081d08dd081b0aa70a53083f08e18c250acb0967086308b509dd08e9080d8f830ddf08070859096709070a758d1f087d082108af094b089909dd08678f190c0508b9088d09f109490b53979908490807093f096d085f08519799087b083308b3081f083d090790050a1b083309170ac9096f0a998f07095508bf0859080908cd082508d1925d083d08430a5908730ddb08698b010a450a73085108bb098708d9083d8c01080108bf081509e70a9f084b08c38d01092109dd0b150bc5097109c38f070a3d0a390a730a9308cd9b5509a108130909098d09c39b23088f08d508cd08ef0ce39f9f0887084d0ccd0801a361083709dd099f0881a00108c10aef0cd1098fa201082108f90a350813aec3090108e70a75bf010985c72dc7031500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_4 := unpack 1804 0x3fc981c0010907bf010907ba030d81c09308a5be430bf7b60108010877b7010a6508f7ba2108910851b3010a150c21b3010b510a11b3010add0bb9b725080109c5b7250883082db40108310905b801093109f9b70108070a11bc230c01b801080708a9c03909b1b805088f0991b80f08510951b91d08cf0811b5010ac30a51b6170b0f0811b3070b030b51b101080308070811b63f08230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b57c0830889bf23080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080b670308ff4d010de35c1908ff09015423080b5a1909090a0308d347010de3570b0a350b010b274a23080b560f0aa10e0b091145010de3560b08df098108a108c14a23080b530b09b708c109b7094146010de3543908fb082308b709d74c23080b510709750aa70825085f48010de34e0109bb086f088908ab0ab34823080b51030bbb092708c70c4943010de34f0508bd09fd09c7080f08474823080b4a0109bd0b2b090909b1082544010de34a03086b08e7089509c108f34e23080b53d70a3708bd08b3087d47010de34b0509190883085309e308854c23080b49030831085f0bbd08eb08ab48010de3440108170bf708dd0ce308e54e23080b471d08bb086709fd08590a594a010de347110833095309c9086508a35023080b44010b3709af085d083108474c010de3450509fd080d08910821093d5223080b441908cf09eb085f092d08454e010de33f01088f0bb109e508110a1f5423080b441508b309d108f708d308474f010de3420b08c9084708770acf08455523080b3c01090b08c50993082709a355010de33b0108270a7d08f709a1095b5a23080b420508b5093d094b096f57010de33c1508ab08cd09190a4508295a23080b38050a1309050ad1080f0a3155010de335010b8509bd0b4b08850a855b23080b3501096909730845090f0ca758010de334010abd0c17085d08b308075f23080b32010b8d082509fb08e308335e010de3340908bd0cf708c108036923080b327108950861092971010de32e110a9309f309397723080b28010947084f0823080773010de32b11081f0ddd08e97923080b2d43088309ad08cb76010de3280108df08bf09d7087f7823080b270b087f08e7089f0a4173010de3170312ab084708f5084908877823080b0d330a090c070cc509b9083f08c574010de30dff0a210a03090508c70b7108237c230cb109cd08e10c0b0c4f08d308b108857701080708190a2b09150d8f09f709a7089308f17c230a2d090908070d27082d0989095b0b817d4108c70b4f08270a0908830eed08f908757d23080b089f0c4b0a1f09130a01092f082d7a0108070a6908e108690ab10aa50ac50b2183230b53087d09bd08c7132d088908917d0108070a71092b08730a6f0bcb0cfb080182230ccd0a1f08af0b4f08af0b1b0ab1844108df0ba50d650a3708db08f30a178423080708bd08210ae109810853089509e7878308870b6f08fb08c508670b310ac582010a65083d083509f9082b08710a1509f7882108f3084b08250c090ac1083f0a05892308db100d098b0b73099d084b880308670a1b09bb0ae90ca3089d0897870508b3088f0f7308fd08ff0a3308f58603087708570811084f08c509fb08e1085d88070a7f087108eb099f093b08450b6f870108a908cb0c39099108f10a1108478a01089f0a190a1f08df089b0d7108e58b0b081f09bf094b096b088b0991098591d30cc108430861090d09d30821943b0bc109b10bcf084d0bb194030b1f093b095b09ef0e1b993d08ed083d095b08bb088b08d39507089b08bd0aef0875082f093d910109050a75091b08bd099d094999b108b1085f0b5d088f0bcf94010a1f08d108b70839a7010833084b0a510821ac330aff0ab30831b62f09510809b303089d0c8fb709097bc36b08f1c00f09c9c00b08cdbf0308f3c733a800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_5 := unpack 2107 0x3fc981c0010907bf010907ba030d81c09308a5be430bf7b60108010877b7010a6508f7ba2108910851b3010a150c21b3010b510a11b3010add0bb9b725080109c5b7250883082db40108310905b801093109f9b70108070a11bc230c01b801080708a9c03909b1b805088f0991b80f08510951b91d08cf0811b5010ac30a51b6170b0f0811b3070b030b51b101080308070811b63f08230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51640308ff4d010807081156030b01090154230b5154030b010b0308d3470108070811562d08010b010b274a230b51530f0bfd0d0b09114501080708115417084d088108a108c14a230b51500b087b09c109b709414601080708114e070ac3092308b709d74c230b514e0709a10aa708e5085f4801080708114b0109d7086f088908ab0ab348230b514e050ae508890ac70c494301080708114b030b1508fb0827080f084748230b51470109090b2b093909b1082544010807081146010817082308c70ac108f34e230b51490b08ad08db093108b3087d4701080708114501094308ef0bad09e308854c230b5146050ac5090f081908eb08ab480108070811493709250d7b09e308e54e230b51440308bb0995082d08590a594a010807081144090833084109d7096508a350230b5140010c3708930983083108474c01080708114203099d0853084f0861093d52230b513f0508cf0be3087109ed08454e01080708113e0708010849083d0ae90a1f54230b513c010a3f08b70a030a7308474f01080708113e0508250a4309d7082f084555230b512e330d01088708e10873083309a35501080708112ef9128b08af0ad709b9095b5a230b51250109c71005083b0a15094b096f5701080708112403098d0801086108e50d790a4508295a230b5125171457088f099d08b1080f0a315501080708112003095f0e21090909e908cb08850a855b230b511f0508b10b01082f082709c70a0f0ca75801080708111c0309470f09084908a10bed08b308075f230b511b0508b10c010a6f0a67081708c308335e01080708111803094711130c27099d0e0369230b51170508b10b030a9508b70977740108070811140309470b0308010d13093978230b51136508b10e1709450c8b0891730108070811103f09471147080709250a7179230b510f5908b11343088309c908817601080708110b090a47120709fd08fd091f7d230b510a3509b1100508bf08f30ad57c0108070b8908f3093b115508a308f9085f7c010a61098d088909290a0108c30bab0b03848308890d9708a10a030a0b088f0a117f010a61085108bd0861090109c10afd08e308337b01080709150889088508410a7b08dd09930a2980230a09094b08070d27082d0989086308c77b010df509170ba70a0908830a0f085f082f85e50879088d084b0a1f0809088309e508bf7c05088f084d0839082d0825088909950b4309557c0f08510953087d09bd08c70f05088d0b2d7c07087308c7081109b7097b09f108a5084508b37c010ac30bcd0a1f08af0b4f086f09a3088b7f17090308df0ba509050adb0843097d085f7e070b030b3d08e90c8d0951086108f108d77c0108030de108c309ff0cd9086d085b09d1833f0823095308d309ad089d08e5088d0bb38c2108f3084b0a91092509b5092b09e98d8f086f08c30951088d0ae109c108798a1b0839094d0a370a15089b093f086d880b09cf083f09b7086908830c5909e18a1b08bb0aaf08290b4f09fb0e518a070a7f0a47080d0929087108010ab3870108a908cb080708cd09e9081308eb087d8801089f0a0f08fb0a39089b080d0a3f8d05088f089d0b6d083d0825080b08639369088508c10801080109870b03920108d9084b08bb0a37099da0030b23099309b70a19a30708bb0ae10ab709e3a40708990b570aa90aa59d01080309df0a9108ed08a7a00b0937096508550d3fa6830a3b09bbaf010833094f08c9b5330ac30969bf2f0ac1bf7309c1bd090bb1c035081dbf03089fc793c3037800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b323_1 := unpack 732 0x3b02bae77ae4daebba6030895a60708d3a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5610f45070813612143010ae558010907450708134f03091b088744010ae54d0f091908a14807081348010bc30a8547010ae548050bf30a7149070813470708930d3148010ae5484f0a4b09194b070813310f116308e5085708c94a010ae531210ac30a9f0b5909654d0708132a010b49095d088f092909494c010ae52f4508131065081b08dd4f0708132f5f0e3308030a7308f14d010ae5280109570abf08a30b8d08515007081327030861081b0cf50841091950010ae5260508b30a37085108050ac75407081323030a850923086b09a3087955010ae5230b09cf0a5d08c108ad0941570708131f030a8f08f1087f080b0dc556010ae51a07081b081308670a7b080908155a0708131b37092f090f08090a4f09455c010ae51817080b098108d7087308ef086b5d07081313010a6508e30a4308a9090708555c010ae512010a190d930921096508876307081311010ab10b09081109790b2162010ae5179d0aa70859088508c1082d650708131549084f093f085708930a8964010ae50d0308470a79097108f908150817660708130b030969081b0b79081508a10acd63010ae50e59088909710827094f090308c9640308890881094b099d08c50c590bfd08cd692709530aa10b47087f0a1d0b4108336c71083f0b250833096d0ef30e33680108390af70c8f0d8389710bc10a51083308398301097309670c5f0dc78507092509370cab088786010afb086b0bf50bdf88070a2709b90c4b08818501083508eb080f089b0941881109c70c89082d0881871f098508610df508d984030881098308010887089588130ec708250ea18a1908bd08590839081f90050cc70a3909ef9225096d0a7f085d88030c4b0815088f094787030a0909570aaf09858a2d08bf0841095508798d4908fb08fb099d08d78b1508b30a4d080d08458a0309ed08b111e78b17086d08c11127890509790a190e038f2708c309c99d4708af08a59c21080d08e39d11081708819b0308f30a819c0508eb08b19d07081708d39c01094909819d03082308b5a40f08e7ac33c400ff00ff00ff00ff00ff00ff00ff00ff00
def b371_1 := unpack 929 0x3399f9900109c78f0309bd91179403095f8f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e030947935b08138901089108ff890508a708cd1cf36a030a910ba7110709496a3b09df08ed08c30e39088769490a5708a108b90d57087f69a5088d0b3108970b3d08a1671b0a2f0bf109550b250afb65010983093709c70801089709a95b030c31084f08d7080d0983088d092759030b4d0a05091708a7084309510885590509590ae90d630bcb09eb08dd5a010a91099d0bcd0ab10965089109a75701084508670bed086909330c05085d5b0b08f508af08e10a0d096709f5098f580108d50805087f088508bf08670a9b08b95401080509150a6f085508190a8508b10827520109f309470879095b09870ad5082b081d55010abb093908790b970aeb08db0979585f0e9f0987085b08b508cf0a050877577d09ed096f086f0b410bcb098108455201093708e70905083b08a1082908e90b175c170a37092b081b085d084708b308675915087f095f097308590971084508815d89084511a50cf70af30de3591d0bed08250a2b087f0bd7085308955605085b0ce10943091f08e308850c5d59490ac1098908f50a650af108ed085553010a4d0b1908110ae308cd08930f1153010d5b084d096709c509d50a230b015301089309210a0f0ad90b7d08e30c01530109f70a570a6f08f5087508a308e708ff56090881090b0a67089b08c709c70e015401080d099f089508c50815084d09c160050f05080308fd08b10993088960050ac3090509b90a3708690905653b085108c10c810ccf0bc7630308d508ff094109ff0bfb08396617089d088f08f70d890d77620109c30ae908b50a8508dd08f9660d09e3082b09eb080908b90837650508f9080509350e9b084b08075f010a25088d09c90de5094509716005080911e1080708a7080f0821600b09550b990a210a8308bd08b1623b08650ac50a21092509b10827622b089f0b5109210a650805085d621f09490b3908a10c4b0c2963030d430a0b0e9f08d90829674908df0ad70a030d1d08dd651309fd08ed1b110811620f0c4508431b15089165eb085508111c0708a15e0109070a691e05094d620f0c2729c36d0f2ac36c010875910108e9982d970f9703aa00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b425_1 := unpack 712 0xfe021c8330f010907c51f0943091b0887c33b0a4f091908a1c32508470ac30a85c35309ff0af30a71c01b0aed08130d31c20509250b4b0919be0109a708ef085708c9b30108b3087f0bf708590965b33108e7090f08450ae90949b2270859096f09cd0b5b08ddaf3b084b08090861091d087f08f1af9f08fb08b90883081308130851ab11087f081d0ae108f9084d0919ac23085d0803092108a709dd08c7a8010801084b0a850a2b08f10959b04108a7080109af0db90ac1a901090b088b088908bb0b0f0a85a9010a4708990a7f081d097b08c5af3b09e1083b09c50a430815b30309310d0b09f308ef083db18d0b690a43086909070911ae0508510a2309350acb0cc1a7010983090709910aef094109e9ac2309c10bcb0db709090873ad7108210e4d08bd0a990817ad2309c10901088d08e108150921ac71082111f7091508a10afba92309c10c01087b0a5b08ff08d1a87108210e01089909a7088308d5a62309c117310beb0dc7a77108211b1f09610b33a62309c11a071143ab7108211a010b01b02309c11d0308ffb1710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1d6710821d52309c1ce0308710821cd0108a309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd0109310821cd01080309c1cd01093d0821d4470a41d64308a1d61108d1d4010ad5d501093ddd87de27dc032000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b543_1 := unpack 944 0x3d20fd22dd21bc9010915ca0708d3c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae5ca070813c8010ae577335307081377c951010ae575b155070813640309610b9750010ae5651908910953540708135f0109cf080d080708b348010ae5644908330bd909694a070813600508f5086b0849088748010ae5550311df0949109f4b07081353030803080708f3096709b14b010ae55001086908fb08cd094f0abd4f0708135209098d0e2d08f7089b4f010ae5542909c309db0a1b09515107081356610819085b0bef08814f010ae54e0508310e830b950a81510708134d070a49089d08ad0815094950010ae550270a930cb1084b08f35407081350110ab308ff09230abb53010ae5534108c508b309ed0919550708134a05080d08a708e7098b09c954010ae54e8b097d0ba908b509e5570708134ed70995082108850b7556010ae54d8d09ff08410a47087d5a070813450311c308e1087308255a010ae54aef08350827083d0a0f5e0708134505082909bb0947095d60010ae544030abd0885094f08476307081344010a1b0a470999085b5f010ae5472b08ab08930801093562070813452108c5087908cb098162010ae53f010c8b09250887089f66070813431b08a3080f0b1b6a010ae53703080108dd0a35084f7107081334070821099709c908dd72010ae530790a210991097308d9760708132801096d086109210975081775010ae5260109ef087d08c508230ba178070813280f0a670a7d0aed090d79010ae51d330eab0b250897082f09d17b0708131a1f08e10a0f085b0913099d08e17a010ae5192d08cd09ed084f09c709ab08d17e070813130109530861083309bd0baf0aaf7e010ae50c030a3d08bb086d0817085d09fd088b830708130a03080d0a130879085109490a2d08b981010ae50c2f0903095d09970b970bbb0a1787710ac108190c7708ff08f10b6f090d08ed82010ae50c5d0bd50a9908b5087108430853890708130b210a7b082508a70cc3081309ef86010ae50a130abd093f0b4d085108bf086d89030889088508d50949088f0b130c0b08fd8e270829084708d308250a9109d9092f08118f7108350b930eeb085f08f9093d08458f270ab10bfd085f090d0aa508eb09878e07081d0aef0943082d0929082f093908578b01097709d709ed088109d708c709d9084594e708bb08bd0a030a870975092d0867948108990aff082108a5097d085b0b838d0108a7095d087b081909f709130a2f08978f090b410b1b09e308cd0ac90861099793910a5b08db08b508df083308310b89910b08970cc308410b9b08c5094908558e010c6d0b310905081109e508310b898e07093d086108a9085d083908b7081f0aad8c0108c9083508c10b7308b308f908e5098f958309b5084508a708b508ad0a3d082397e30a0108330b83086108c308099903089908970a4108f3089d0d09a10d08450a6d089b08990d039a0109330809088509fd08e3a80308cf0861095709d10aa5a50109ef0a930885092d08a7a90b0a2508b508890d3fac0508a708cf085db50508070b730935b5070a39088909b1b5010b3909790847b807087b09430855ba010b170a75c241081308dfbb010ca50a5dbb010b7d0a0bbd07096f0a01c4330a81d0ff9700ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b545_1 := unpack 579 0xf940f083f8e2b08118e4708418b0b0a498b3109318601095308fb8505097d08398101097508070873730f09010817084f0a99759308310861091d0881640708810bd309470c75090166270b210847099509890a67678d0b210979093308f709a5652108070e79081708d5081f630108150887083b0ac3096308b3620108090981084308e5082f0a09674d0cf109a108fb08c308436721089f08990ab90aad0abb66110ad908790b8d0b9708ad66270a310dcb083b0833093d60010bbd0921098b08b3086108296641084f08cd09bb0b410bbd674b086f09eb097108b70db164050969084908890841085d08d964070b1b0a930b710961085f63070a990a150a9b09270bf765030e37086d086f091d082d72390a390a1f086709276b0308ef096508bb08ff08cd6d0d082b0c0308b50c5f70a308390a9109110aef6d1108cb084b082908f1083d6a010ba30a6f0ccb0a416b0108fd08f9082308ab09ff6e050af30d290ac1090967f309a50a8709c50ac909695e010a93083d096109d10bd108e96223093b0ab108870835085508095203114309530821080d08b5097b08f1520708830a5b085f083308b508e9098d089d542d0a49084f0845084d0b89087b0c0555490ee708ef09af09f90cd50c0157a70a05080708150935085b08390b2d4b030c91093f0afb08850945098108f108134b030dc50809081b08e70a83085d08d30af74f2d0c51083909e30943091509330bf94d010abf0a5708a508370941084708a30ac94f010835084f083b0ac108b30ad1095d08034e01088908d90aa90a1709b50a1708e15c8d087709d9083b085f083d0a4308f352010bbd082108150937089910cb08a5490108810b8f08830a21085f084b0863083d08054c2508fb08ef089b0c13094b0adf096b09d54b2508ff0a7108510a91089109eb0d0d0889480908a50d1909ef09110935083309050c4d45010883080908b308010ac508150ad90b39083f4d2508b70bff084108370a4308890a0908334c0d0a7b0a6f09eb08dd08e3090f0a034e0108f908610a7d0ad50a29080308f35d9f0af3085f08730ba70ac70a314c01089908190859084f09c3087d084109810801504d0a0909cd0ad70a830a910bcd098149010c75097f09a3084d09bb08d509470c214f8108c908010bbb0869093d086909cb0951470109330a1509c309eb0f71087508a50a0146010a3309e908fd08d70a8b081308030a1708f9460108010905088b099f0967093f080f080b0a9547010f5b0a0b09e108cf08d10965095309c748010e3108fb0b5d096b080d08ed093908c94a010901080308c309ed092108a509c90edd4b0112af086d08930af709ff08710c194d010b0508b709bf09c90817091909c108f94f010c0309f908a3086b0875083d08c3083351010b1d089509f3086b08c50d115d01082709d1080b0af90bd1084d61030a09087109550a4709fb0849690f093b084908770abb0881680908dd0ad108cd096d098166010865095508fd0b530a216c150b8f0bd708910a496d170b4d0c5708bb08236e1709b90881084708e573030a330e2f09e979030f010c9b79631101092594f39403ed00ff00ff00ff00ff00ff00ff00ff00
def b558_1 := unpack 751 0x33a177a14da1bb99030895990708d397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081397010ae59907081349034e010ae5470308034a070813470b084948010ae5460909e74a070813460b083d49010ae54503540708134adb4d010ae5410b084f5007081335c30a3709df4f010ae533cf0b6508a9530708132a0109cf080f09ef53010ae529310903096108175a7129090a8108330a6f56010ae52791080108b1094d59070813080317010821087f08ab083d58010ae50919088108830ad50b6d085908335f710c8d08ff08c708d30bd10a2908255d0909570a470b8b09310a8f0823087b620509e90b3b0921093d0afb0a7f08e35c2f08c508cd08b1085909df08650b9308495ee3080d084708d308f708d708c1084d0a315701090f0ae9089b0a5f08cb09b50b77093156010a3b08770ad50cd9089b08770a4b083d5e99095708db081b0dbd0aff089309135d190847082d0a9d0bed0bfd09790a216309096f08bf099109af086108ef0b8162150afb094d0a7d08c70803081509116127082f0d510887099308bd08e708b15c010b31082f0879082d0a9b0d3b0993668f088f08f308350aaf0db709415d0109c908df08cd0895088f09a5091309f15d0308fb0897112f08e1094b084709cd611308c50a250a65080509550843098364290d090a830a270a6108bb080b663908870d17097309c7099d083b6e1f088309750949093d08d308d17c0909c308610a7b09d57c0308cd0ad9089909877c0109a509d309e90813827509bd089f09238ad50c630a89830108fd08250a15880b0ad108e708b586090ba9087708a9850908c30ad5090d8509090b09910863870b08df08d9081388070af309619f330900ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b591_1 := unpack 450 0x30a33bf030cc9c25b09c7b73f094d0a65b6210cbd084bb64108cd0b57b1010c7708d508ebaf030a75090909e5b2410989085d08ffb0490903087509a3b19d087d08e908d1a00f12990cd5095108339e9f0b090ab508f7088708a99c8d0ac10de508c308dd084794010a5f084109390acd097d08af980b098f090308990811083508ff91010803089b0805088108b1093709d5967d0a650c470bc90bdd082d9001092708790a2508db0dd309339643090b08a108050949090b080b910d081b08bd08810859089d0815081f8e6108fb08ed0ac109c908370a3508d78a130bcf095d106d0bc1080d085189090a410b3b082309070a81088309338c47091508210b53085b09010a1b09e989130845087708e30827088d092909850879870b09d70b9b08990a8f0a770b77086d883b089b08890d650937082b09330ae1860908d3098f0a8f082108930a090d5184010c45092b0a3708e30c930a610ab38831086908e708590923088709eb08eb087d8979094908fb085b097b0ad1098d0a3f870909070827093d083d09df080b086b086384010a7f08dd08fb0865091f085b08fd0a038b2708350e7d08b108e508db08019001080508010829080b089f09630981984f086708470a1508c5088d08019201095f0ee708b70819097508cd98fd08bf0859093f08bb084108f3950108e908e5098508890bc5083b9cc508b509d10913088108999c09081708c70db5089f09b19d070bf7096909a7085908c7a06708d9099908cd092d08619b01087708870869090b08e108a999030b5f0d59095b096f08a19e910b73096d087308f708c19f3b09c50abf08fd088f084196030989082f088f088909c50a11950308730811099b08650ccd0861995908a5089b085d088b09b1087d9711082508c908e708af095309079501092b08b708d3092f0a49081796010a930847086b09210e7b9b050a990899098b0a0b0967a1590a8f095109ef0849a881089d088d0a910899a88f082b0ad908870881a0010a330875087508ed0801a52309130b59086b09a1a52309b90a3308d90979a1010cd90a0309850975a2010b41080b08850c45a823092b08510873085bab4309b10d07085fa9090c3f08110a71ae3508a7089709bbad0108d50b5f09a3af010e510893b8230abb088fb72b0b2b08f9b731087d08abb60108c30ca1ba0f08c908b1b903080908b1c103083f2300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b605_1 := unpack 672 0x34500ff0308930a0308032e00ff0709790aff08c93100ffa10e9f0ac72f00ff7709670821089d3100ff910a650b452c00ff050a1f0a43082d2e00ff030a6508a5087d2800ff0109fb08a70823086f2900ff070f99085308b92b00ff090a8309e709192f00ff310853086308733100ff0109dd0b973600ff09093108153700ff03080b093b3600ff130a2f09a53200ff03089309e10ac32d00ff010a45093f09393300ff7d0b4b0b473600ffc30931093d3400ff01095709113700ff0d0a4508093200ff010d47096d3700ff4f081509e13800ff9108c70b4d2f00ff0109d508b109e13000ff0309b9084308af3500ff030b5b081f3500ff5f08010a293000ff0108c1082b08473800ff930835094b3200ff030d230afb0a0308032e00ff9d09e308030a092600ff01099b08f3080b0a072b00ff230c83093b08fd2c00ff4f0ac50887080b2700ff030b5f08670bf108932800fff1081108b3081109a92500ff170b9f0827096b08c72800ffeb08470829088908bd2900ff4109f9098509672800ff010a930bdf0dc52800ff0109b309930a1b15031400ff0108590a4b087508b7130f1560ff070b6309330c0d142d083f08f90a00ff85094b088508111001082f08830926ff01089f085109af1d51088108810980ff0f08cf08b7097719930b6909f0ff070a49082d08c314070b6f09170840ff230863080f09851001099d08ad0a40ff070927089b0875084313ad093d082eff010a6d08d10829094f09010b3909dd093bff0708130b7908ad082108390c130a6508fdfb010a6d0d8b08c509f708070b0508290a4ffa03088908810d3d0819089708c9089b08c1085ff8010a6d0801080909df0af308050a350f39fa0708130901091d08d3096108ad0979087d083bf8010a6d128308550ad90891089108dd0939f90708130d01082d08ad0ae508f1089308670807f5010a6d1319082f08d70cc509091021f60708131815098b0d5f08f308210829f6010a6d19110c8908ab08710a730a97f50708131c4d0c8108d9096f080109c9f2010a6d1801094d081708810919094f0829f30708131a0108df088f08990a43085909f9ef010a6d1f05093508c90a830be509ddf00708131e0109c30b450a9f1293ee010a6d1f0708690911082316c3f0070813230708f308830a00ff010a6d2359088f08830c00ff0708132007090d1400ff010a6d200109431600ff07081329c31400ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708133d00ff010a6d3f00ff0708d33f00ff0308dd4700ffeb4700ff4d4700ff3f4700ff032800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b614_1 := unpack 771 0x3ae00ff03b400ffb7a800ff01082f0a0316338a00ff05083508f916f98500ff0108b70d010b610bc78400ff03094908dd09e3080709258500ff0b08c90f09086908458c00fffb085d08f50a910bd98400ff03087309190bc5082308578100ff0108fb085d09a70cbf098f8200ff0308e30bc708eb085109e98300ff010ac908d508290ad508c58a00ff090a4f09ff08c90b8f8100ff0108670b5b09910a6d08e58200ff0308830e0108db0b63083f7e00ff0108210b270bd30aa30a057f00ff03080f08c108cd09a708a108718e00ff8508d50a8f088708578d00ffff088d08bd09450ce38700ff11083308e10811087309e98200ff010c070801086f0a9508c78200ff01083909b1080508ff0ccd8400ff03091d09730a0b092d9800ff6d0bb5085f08879000ff070a450cb508fd9500ff7d08a7097109ef9600ff5109bd081f08270f038100ff010869086f0f75083f08f98100ff0708e908d308530913088308138100ff0d0c050983097d080309057d00ff1708db0bcd08130833080d082f7a00ff07092b0825099708b1086f0b5d7c00ff090a8b093908490bcd09d18500ffdf0efd08e50d0f09978200ff0b08cd0f750fdd093b7e00ff0109d3088b08d90869096508fd8100ff0f0961081f08b30ca90a4f8600ff050809093908fb08c1085f8300ff010bd5091308cd0f398500ff070b890c710afd083b8800ff2309cd0b2d0add09398400ff070b9f0885091d086708078500ff2309d3080f09a910218100ff0708130b030879082108298100ff010a6d0e050e730a978000ff0708130e03082f080109c97d00ff010a6d0e0109c1094f08297e00ff0708130f010a43085909f97c00ff07086d17830be509dd7a00ff030993199f12937a00ff03092d150316c37a00ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092da500ff030993a500ff03092dae00ff93a600ff03082da600ff0b08d3a600ff07085da600ff0108fbae00ffedae00ff7bae00ff1bc700ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b614_2 := unpack 878 0x3310cf9e00ff33094109179700ff01086709fd08cd9600ff01094f080309699800ff050899080d08379700ff0108d1084908c39b00ff090a4b084308b39500ff0b0995083d0ac99600ff2d080f08510ac19200ff070a3509650a318e00ff050857090f081508598c00ff0108d508ef0b7308719200ff290a3d0a1309799200ff090be708550ab19600ff3308b1083108750e038600ff49089708370ac1083f08f98500ffe10887080b0d0b088308137c00ff03080d086b0a030955080309057c00ff0309c108070a89093b080d082f7f00ff39083b091909f30bef0b5d7e00ff0f08930b750825092d09d18200ff090bcb09af0ac9080f09977d00ff01084108cf087708630bdd093b7a00ff0509470b05086d0969096508fd7900ff0709310cc7087110a90a4f7c00ff2708c1097508010adb08c1085f7c00ff190883081508810b6d0f398600ff0d09450d870afd083b8400ff03092b0961081308dd09398300ff0308490be10ad9086708078500ff3109b10881095d10218500ff6909530d1d09a108298200ff03092b10010cbb0a978100ff0d08251413099109c97e00ff03092b163d0acf08297f00ff0d0825163b0ad909f97b00ff03092b1a4308e509dd7c00ff0d0825180f12937a00ff03092b2bc37c00ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825a400ff03092ba700ff0d0825ea03b903092bed0fb90d0825ee2bb503092bf147b50d0825f24db103092bf58bb10d0825ee030895ad03092bf10708d3ad0d0825f0010ae5a903092bf5070813a90d0825f4010ae5a503092bf9070813a50d0825f8010ae5a103092bfd070813a10d0825fc010ae59d030bacff0708139d0d094aff010ae59fc509c0ff0708139c690aa0ff010ae59503092b0a00ff070813950d08250900ff010ae59103092b0e00ff070813910d08250d00ff010ae58d03092b1200ff0708138d0d08251100ff010ae58903092b1600ff070813890d08251500ff010ae58503092b1a00ff070813850d08251900ff010ae58103092b1e00ff070813810d08251d00ff010ae57d03092b2200ff0708137d0d08252100ff010ae57903092b2600ff070813790d08252500ff010ae57503092b2a00ff070813750d08252900ff010ae57103092b2e00ff070813710d08252d00ff010ae56d03092b3200ff0708136d0d08253100ff010ae56903092b3600ff070813690d08253500ff010ae56503092b3a00ff070813650d08253900ff010ae56103092b3e00ff070813610d08253d00ff010ae55d03092b4200ff0708135d0d08254100ff010ae55903092b4600ff070813590d08254500ff010ae55503092b4a00ff070813550d08254900ff010ae55103092b4e00ff070813510d08254d00ff010ae54d03092b5200ff0708134d0d08255100ff010ae54903092b5600ff070813490d08255500ff010ae54503092b5a00ff070813450d08255900ff010ae54103092b5e00ff070813410d08255d00ff010ae53d03092b6200ff0708133d0d08256100ff010ae53903092b6600ff070813390d08256500ff010ae53503092b6a00ff070813350d08256900ff010ae53103092b6e00ff070813310d08256d00ff010ae52d03092b7200ff0708132d0d08257100ff010ae52903092b7600ff070813290d08257500ff010ae52503092b7a00ff070813250d08257900ff010ae52103092b7e00ff070813210d08257d00ff010ae51d03092b8200ff0708130803150d08258100ff010ae508091103092b8a00ff710c27110d08258500ff01097308c50e03092b8a00ff070be3120d08258900ff010aeb09470883092b9200ff6d0c4b098d08259100ff09080d08310c2b8d00ff01085d0a2908bd08259400ffef09c30827086b9400ff210a0b09b908a58f00ff010ef308dd08079200ff010ccb088d0aa59800ff7f084b081308d19700ff01093d0889087f9900ff110ac30c7d9500ff010b8d085ba300ffc5081709399c00ff3b0acb09a99b00ff090ac10ab99c00ff070adb08d59e00ff0d08ed08e3a400ff2d08ed9e00ff1d084d08c39e00ff1b08d508df9a00ff01087709b9a100ff0908ef09b99e00ff0508310af19f00ff1b08a5088d9e00ff0f084908e3a200ff2f0c13a400ff33ae00ff03a200ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b614_3 := unpack 1155 0x3ae00ff0fb000ff3fb000ff7bb100ffbda700ff0109d3a800ff0708cba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae3a800ff07080ba600ff010ae32a00ff3310cf6e07080b2800ff33094109176c010ae32100ff01086709fd08cd6e07080b2000ff01094f080309696c010ae32200ff050899080d083708336607080b2100ff0108d1084908c309f964010ae32800ff91082d094109c76607080b2000ff010869085308b509a565010ae32200ff0b098708a30ae56b07080b2000ff070a35095509916a010ae31b00ff0508570807084b08356d07080b1800ff0108d508ef092d09916c010ae31d00ff290a3d0a9708756f07080b1900ff0109470883084908a16c010ae31f00ff3308df089909797007080b1800ff090acb0c850b556d010ae31500ff07080d09070aa309370ec36107080b1300ff030b6f093508ed08b3080108c95f010ae31600ff1b0907089908a9089d08fd08076107080b1300ff070a9d09a3088b0b5b0d0d60010ae31400ff0f0895093b08d109870ab56807080b1000ff0108230a7508d5080108d908a364010ae31100ff05090d0a050b8b0aab0a1b6507080b0d00ff050947081f096b0a7508130abd63010ae30c00ff0709310ccb0807088508170a8f6507080b0f00ff2708c109610f570b3d089f64010ae30e00ff190883090308010817080309c16807080b1600ff0d09250d4b08330aaf68010ae31600ff3109d30ca1082109376c07080b1500ff6909870b6509cb08376c010ae31200ff3109d1088108e90ef56f07080b1100ff6909930f75088d08f16d010ae30a00ff03092d10010d2108fd7007080b0a00ff0d082910010a8d0b1374270bc0ff03092d140f0ac7092577e109c0ff0d0829151d08a1094f7613088cff03092d19210ec376070a2cff0d0829180f84010ae3fd03092da107080bfd0d0829a0010ae3f903092da507080bf90d0829a4010ae3f503092da907080bf50d0829a8010ae3f103092dad07080bf10d0829ac010ae3ed03092db107080bed0d0829b0010ae3e903092db507080be90d0829b4010ae3e503092db907080be50d0829b8010ae3e103092dbd07080be10d0829bc010ae3dd03092dc107080bdd0d0829c0010ae3d903092dc507080bd90d0829c4010ae3d503092dc907080bd50d0829c8010ae3d103092dcd07080bd10d0829cc010ae3cd03092dd107080bcd0d0829d0010ae3c903092dd507080bc90d0829d4010ae3c503092dd907080bc50d0829d8010ae3c103092ddd07080bc10d0829dc010ae3bd03092de107080bbd0d0829de010ce3b903092de523080bb90d0829e1010de3b503092de923080bb50d0829e5010de3b103092ded23080bb10d0829e9010de3ad03092df123080bad0d0829ed010de3a903092df523080ba90d0829f1010de3a503092df923080ba50d0829f5010de3a103092dfd23080ba10d0829f9010de39d030bb4ff23080b9d0d0829fd010de39801088b0840ff23080b990d0aa4ff010de39503092d0a00ff23080b920108a50940ff010de39103092d0e00ff23080b910d08290a00ff010de38d03092d1200ff23080b8d0d08290e00ff010de38903092d1600ff23080b890d08291200ff010de38503092d1a00ff23080b850d08291600ff010de38103092d1e00ff23080b810d08291a00ff010de37d03092d2200ff23080b7d0d08291e00ff010de37903092d2600ff23080b790d08292200ff010de37503092d2a00ff23080b750d08292600ff010de37103092d2e00ff23080b710d08292a00ff010de36d03092d3200ff23080b6d0d08292e00ff010de36903092d3600ff23080b690d08293200ff010de36503092d3a00ff23080b650d08293600ff010de36103092d3e00ff23080b610d08293a00ff010de35d03092d4200ff23080b5d0d08293e00ff010de35903092d4600ff23080b590d08294200ff010de35503092d4a00ff23080b550d08294600ff010de35103092d4e00ff23080b510d08294a00ff010de34d03092d5200ff23080b4d0d08294e00ff010de34903092d5600ff23080b490d08295200ff010de34503092d5a00ff23080b450d08295600ff010de34103092d5e00ff23080b410d08295a00ff010de33d03092d6200ff23080b3d0d08295e00ff010de33903092d6600ff23080b390d08296200ff010de33503092d6a00ff23080b350d08296600ff010de33103092d6e00ff23080b310d08296a00ff010de32d03092d7200ff23080b2d0d08296e00ff010de32903092d7600ff23080b290d08297200ff010de32503092d7a00ff23080b0e33170d08297600ff010de30e991303092d7900ff010a6108610901130d08297a00ff01080708190b010f03092d7d00ff010a61087109410f0d08297e00ff0108070b8708b10b03092d8100ff010a6108b108bd0c0d08298200ff010def0be10a03092d8b00ff47096109070a0d08298c00ff47080308cf08c3092d8c00ff6908d908310b0d08298c00ffc508ff09ed083108ad8800ff0508a508f90edf09498c00ff4b099308d9083f08258d00ff150921087109b908599200ffcb0bbd08dd08159300ff690c97093508858d00ff050a0108b5088909919100ff7d0dc708630abf8c00ff1708fd086908870bfd8f00ffe3090108cd09799200ff090825084f09e708398d00ff0309790915083508a99400ff01087b08090bb99500ff0308f109ed08d59800ff050a430ce3a300ff87097d9c00ff0b096b098b9c00ff0709d709efa100ff230bf79f00ff010af908859d00ff01090f0aa19f00ff03088d088d9e00ff0b089708c3a300ff030b039d00ff050805af00ffeda800ff2f0891a400ff070bf1a600ff090821a600ff03083fe200ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b617_1 := unpack 589 0x33d9f9d00109c7cf0309a5cd0109efcf03095fcf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce030947cf0508b1ce1b0947cf3508b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947cf2108b1ce110947c70f082108b1c4010a910947c4010bc108b1cb410c47bc1f088108a10bb1bf81080f08af0847b8010e8508870971bd1f086109210917bf2508bd083d08a9be030917084308e5c37308e5091d0f33b40508f30973096b0bc9b1030a090b5d087909b1b41108b10cf108c70893b205083b08b5096f09550877af2108410a25083708630821ac17091d093f0b8108170847a7010c5b09270a810939097dab0908bb0a4708ad081f09edac03084908a708a909db0c05b11f0949085d0a570a95ae0109e908d908070861080bb51f0adf097709e70a99ad0308bf0be7081308810805af1109a9082509db086308f1ad0f089f095108a908570be7aa030ce50a510e510a9da9030ad508470887095b097bb2f70a3508b108950c8fab0109270aa309d10a0d087dae1308830f750ce10807b04b088908f508c5082b0915af2d096d0b050ba70a33aa01084d087108c90cd70ae3aa010dd9085109e1082709efaa01092b0ae508b108d10ba3ac0108f109f709a508f70955af0308df08f3080708b1099fb69109850d3b0c15ad0b082b08770947081f08d70a33a20109230b770a5f08a9091708c9a20109390967080f09710c7908c7a0010d930829081908d30b1108bda31309790a1b0c05085b09310f0399210c5508ab09590d0109d10df993010bd108a908b90b190def08fb0bc19301090d08cb084309e708b108610a0b09119803117d0c2912af0899090d95010813086709ab0889090b08b5096308d3940108db084708c108ab08850a0308950a05970b08c10cf9087d0acd08350ba1097b93010837083308d7098d0a5b0967085909af971109f508a9094d08e50baf0b1b08859709089308c10e230975086b082b082d97010ae109b70831093f08eb0c030947a1d309590c2508cf0b99080b09799d090bd10a5108b70bb10c9708e7a1c10b73080708d1087d08650ccda30f08cf0903099b080d0809082dabc30c01082f08d1094f0801be51092b092f0881bd53081b086d0b51bc3908ff0ca50803b8010a9108d508850835b8030927080508070849ba050af30b8309cdba070a7d0bff08b3bf4108131073c043091fce130973d1339700ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b689_1 := unpack 688 0x34200ff094200ff214200ffbd3900ff1908513800ff130aad3900ffb108ed3500ff130b1f3500ff150c193500ff270aff3800ffa508e73800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b08013600ff290a613800ff9b080d3600ff290a6d3500ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d3800ff1308613600ff050a8d0800ff0330130861190fee0308c326050a8d1b21ee0b08792613086114010907ea010aa124050a8d0d03091b0887f10708ef0ac3161308610d0f091908a1eb0308b30c1908eb10050a8d0a010bc30a85ee3708590a0108a9101308610c050bf30a71e701085d094f080308070c050a8d0d0708930d31ec3d0bbd0901089f0d130861104f0a4b0919e70109ed09370ee10b050a8d0c6308e5085708c9e60108a708031005109b0c830a9f0b590965e80709c9087108790a0308290a6b095d088f09290949ee990a890a390a89089b080b0b330965081b08ddeb010ab90aa708350ac90bef09430a830a7f08f1e50108670c9d081d0831089b0bc70989086f0b930851e60308830c450873086d0a47084108c90a15084d0919e70108210ea10ebb09b10925085b09bf091d08c7e901088708b3097708ef082109830abb08cb08f10959f701089d0a0f08ed131508df0bb90ac1f503088108110e99108d087f0b0f0a85f501092d0ac308e30d03089f097d097b08c5ff870a4b09410f0909db0a430a54ff230a570ae10e010861085308ef083dfa07083709b3080d0b0108c109d909070b44ffe308a7099f0f35081708d908610882ff3109950ab50a0508c508a7094109e9f8010a530adf08650801096d091309090873ff730b9d0a7d0c050b1b0b990817fc0108a90a23083f0a0108bb087108150921fb0108e90a07086d0a0108ed086d08a10afbfb03082708e708950c01087f0adb08ff08d1fd0f0bd509cd0e01089f09a7088308d5fd2d08950bbd186b0aeb0dc7f90108ef087b08c31607087b0b410898ffa10a7f1901084108010cc0ff1b09b5092513010f011300ff830c49192708ff1100ff2508a71d031900ff0309df0883a500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b736_1 := unpack 520 0xc31003763f25c912f9768123bb09a70bc16503083709011b01097d096b09116403096509051c01095308c9097f620109cd08c108831701094d090308e562010a9d080508091de9096709336a5f0a010a071c250821083769030825080909f717210b01094971a109d5080913070807083508996a07085908ff080716270bbb09596a15086908c9082516370abf0abd6501087f0809091d19270d0b083d63010de508630921100108f5090f09fd670b093d093f097d16790b9509196505080509430b9d1201087f0999095963010ad30c3509db16370bbb0901650d0b570a0709a1161d082f0b0162030eeb091f0bad1711086b0961600108e708450cb30849155d0b7b0851630f08cf08bb093508590f0108e909c3082d64190817084d09d10897110508030d5360010e6b080b089308a7110308230c7361010b930919093f088d192708ff6a0908c3085f080109071603730511d90a2f09398b3108630a0d088908c78b450833086508d10ab989250bcf087d08b9094789450c07106508398723099908290c0f0947861509b3080f0e050839851108e309190e030947810708030979130508397f0308811d030947832122050839810f23030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a4030947a5050839a403095fa30109a7abddac59ad71ac35ab058000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b738_1 := unpack 783 0x3a7030803a10b0849a00909e7a00b083da003aedba00b084f95c30a3709df94cf0b6508a98d0109cf080f09ef6b3f23310903096108176c811f090a8108330a6f5d03083709012191080108b1094d5c03096509051a010821087f08ab083d5a0109cd08c1088310030ad50b6d085908335a010a9d080508090f0708d30bd10a290825615f0a010a070e0b09310a8f0823087b60030825080909f70e21093d0afb0a7f08e365a109d508090e4109df08650b93084964eb0aff08830881080708d708c1084d0a315f15086908c908250d2508fb09b50b7709315901087f0809091d14cb081b08770a4b083d57010de5086309210e0109f30aff089309135b0b093d093f097d0f11089f08fd09790a215905080509430b9d113908a3080108ef0b8157010ad30c3509db114b08ab080308150911590d0b570a0709a10e0b09b3097d08e708b157030eeb091f0bad0fe10ab90c3b0993560108e708450cb30849080309a5087b0ab709415b0f08cf08bb093508590a17081b0939091309f15701089109e908ad081909e10adb08930c4709cd56010e6b080b089308a708050a0d08890883098357010b930919093f088d0b1b08b70811084f080b5c0908c3085f08010803088108ed09db098f08bb5c0511d9080b08c70a81087f0adb08f508d15a030bb1088108b10ae30881089f09a7089108d55f450833086508d10ab90e35089d084108c75f250bcf087d08b9094711ef09c50ab361450c07106508390a050d8308676423099908290c0f09470a090c070801641509b3080f0e05083909010a010821661108e309190e0309470a13100d63070803097913050839091f0f13630308811d0309470eff08f36921220508397d0f23030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a0030947a1050839a00309479f010997a7c9a855a969a82da70fa7031500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b740_1 := unpack 725 0x3fa5819403083709019203096509052e0f08335a0109cd08c108832a21089959010a9d080508091f0113015f5f0a010a071f0308e30ac15c030825080909f71401088709270ac765a109d50809120108930b7109255f07085908ff080717bb08010b456215086908c90825179f0acf09695d01087f0809091d1c950a1908075b010de508630921120108270a6308d55d0b093d093f097d19e909d50a395b05080509430b9d18090d41098b59010ad30c3509db10010cc3085108af5b0d0b570a0709a10f0108e30b6b084559030eeb091f0bad13170c8b081d590108e708450cb308490f0108b5087f08a75c0f08cf08bb09350859144d0a030b395b190817084d09d108970c0108f30da5086755010e6b080b089308a70f0f081308df0a4d55010b930919093f088d0e0109eb082b080d5c0908c3085f08010907131b09a90b415a0511d90a2f0939153f089509415d3108630a0d088908c71511086908115e450833086508d10ab90c010877082508035d250bcf087d08b909470d0708a5088508355c450c07106508390d050803080708495a23099908290c0f09470b010891088309cd5a1509b3080f0e050839122708ff08335b1108e309190e0309470e03123359070803097913050839770308811d0309477b2122050839790f230309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c03095f9b0109a7a3dda459a569a42da303a3032300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b740_2 := unpack 1135 0x3a30308035dcf400b084955c308ed3f0909e74d0308cb08370803370b083d515b08a10d093603540308d709430a371c031fdb4e01098308490a251d09160b084f4e05085f08bd09031e210cc30a3709df53e30ce50903180108cb08cf091909d351090977086508f91d350be7088708bb50010a47085709770bc30f0508910803096109055009080d0aad09c1094913e1098108330bc3090f4c81087709fd080108b70ccd094308fb086309150a21440109030f8708af0825093308b10bcb08d509dd0cb743010ac908c30be50903080b0ad50af7082b0bd30ccf48230a99081309bd0b3108250abb12a30929088944010db5094908c509e90a2b08050aaf08a30acd0b01491308150991083508d90c1d093d0afd0a2709d109d74703083f087d08650a3f0d21086f08b30dfb082d09994a010c5d087d0b050861091f085f09590c8d0a2d490508c508890b6708a308cb095f08b5086108470987082f4501082f08030a0d09cb08990acb081b0947094b082908ed480508ed08d70e830883096109f3096b08a908970ad3470108250aeb0cfb0b93084b08cf08ff0aa10813093b4a09082f0845091508b30853083f08a30c3d094109154f2308e708dd089508950991083308ab0b350a2709914c11094508d30a2b08fb096d081508990abd08790b1746010e0d0861094508930d9d0a970bb309e90cd746010e9309190ceb08e50881089508eb0897093f090948010807080d09f90c150bc5091b0a730899098f08554c090b030861087f08a7094f08b7094d0a3f094d09694901084b0bc10969080f08cb0a8309c509ab09830a2d49010949089b099d09190d5708b7092b080b08d9090f4c050823083d098308c90b8b08b508b7081109830a8351430f390b39099d08d708f309db088908c152010bb3082508190a79094d089f09a70bc908215301099b10050fa70923085908d30853080d5a8508c309130b0308230987087b0ced08ab55070a3b0a331453088908410a110da7583908db080f1001089108a90b0309dd08b15401092508c31ba708111187088f5ff31e01089108b30e0308435f0327a7080f0f13880309470aff08f38b0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c0309479d0508399c03095f9b0109a7a3dda459a571a435a3053f00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b774_1 := unpack 643 0x308331800ffcf0890ff031159088eff01088108890aa5ff0109d30b2b09a0ff0708bb08430c90ff050aa308bd089cff0b0a6908b50842ff0108b10a930b40ff11089509630a33ff33098b0b3d0879fffd084f0b6f0941f90708d7083b08090905fb090d8b09b90815ff4508b50abd09c3fc1f0c0d09df0ac1f803088d08bf0b750887f7010aeb0881082f095ff903082308bb098308a6ff05090709b90827fe010c2f09030881fe070c2d086d0911fd070d410bed0908ff81090508990922ff3f09010a6708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110a00ff010a0708410a00ff010a1908110c3ffd010c1d0b210b13f9010a190b890d49f9010a07084108410847ff4108910ba308e5fa010a01099f0a71fe010a1908250a61ff010b630819082712031433dd0908790861083512090b7f0949da0108410ad308810e010821090b0847e1a108930afd158b09050903db01087b081f08770f010835084b0879e121090f09b10f19097908a908d7e271085708450a01088d0eef088de105081b0ad7080109d708790bd1e3270895090709b10c3f088f0bc9df0f0825087509f908250865093b0ae1de050a9309a10c290cff08530905e339085b098d09e909a10a8509e7e6e5088909e70925082d09f308cde571081d086708cb0bb90ae7084fe203082308e5084f08ff08990855088fe20508bd08fd080f0c0d096b0ad9e20308c30c43085308cf08dd09f1ea65095109ff08a509b3093d08fbdf0108e308550cd508f108dd086508a5e5fd088308690915088f0a830b43e2130cfb081b0a2f09df09c10823e40308bf0839095d09a50a370ae5df0508891035083308e70a7b0985df070809120d08530807083f09efde010959168f081b0ca5094de6cb1107087d0833094b0865ea130d0308e50a7d09a10975ea190d6f08ad08830beb0929ea010a3f0af5094f0a9d09c7f2f708e108e7082d085d0853f20f08210e9d091b0991f04f08e508bb094308630861ed0708030cab0827080708cdf009080f0c6109a70a11f6310bdf0a3b09650879fa450857098908c30851f60508ed08c90a0d0acdf70909e509bb08f108a3f7050829086b08330a63fb250bb5084f0ab0ff9b08990a49f7030f230933094ff23f08f90f47093308c5ed3308830813090509130a31ec190981088108410cb3080fe80109d30d2508e3088709c3f145086f080b08a30881f921089908b10e21f7010f1708570b0ff8010d19092709c0ff130849084f08f4ff0111110a9eff010ad90833085fff01091b09e908390800ff87097109bb0900ff890a9d0ae4ff01096b0abf091cff010829090708a10a00ffeb0bdf0a80ff0108010b7f08e0ff010a8d0a090980ff0f0ac708130d00ffed0809083f0a00ff210ec30c00ff0f8d00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b774_2 := unpack 1314 0x31e00ff2b1c00ffdd1300ff0109ef1200ff03095f1200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff0309471200ff0508b11100ff03094794030833750508b194030af97203094788030e0b0ac7710508b18701088108890aa56f0309478c2d0ac109b5720508b188010abb084308096e03094791a50bef08676d0508b1934d096d09a16b0309478c0308f10a930b73680508b18f05089509630b99650309478f210a8b0c7b0871640508b18c07087f096308690a4d610309478d0708c90a010919084f610508b1911f0d730839093361030947940f088508530a37630508b18e010d4908c9087f08cb5d0309478f0108cf0ce908f50a955c0508b198f30a270ceb08af5a03094799610a15098509d35c0508b19a0308c7094b09895c0309479c0108090dbb0823580508b19a0109c108770887087d550309479c03088109b1087d08a9540508b19f0708f908ef0859081151030947a0030b090e4d0841500508b1a9010a4908b108114d030947aa010bc7084d08414c0508b1ab010b0d0971081149030947b34d0e8d0841480508b1b0030b790831081145030947bd01080d0841440508b1bf010831081141030947c101080d0841400508b1c301083108113d030947c501080d08413c0508b1c7010831081139030947c901080d0841380508b1cb010831081135030947cd01080d0841340508b1cf010831081131030947d101080d08410a0f260508b1d30108310811080925030947d501080d08410a8d220508b1db1308110ba122030947d9010a350c510a53180508b1df1308110a730a3915030947dd010a350ee708f7140508b1df0108310f5b083d12030947e1010cd508cb08fd140508b1e3010ac90a2d080b11030947e5010b7d08dd0929100508b1e701083708e90b610e030947e901080f091f08090f0508b1f7290bfb0e030947ef2f09db0845110508b1ef1f0a770a910d0f0947ed310a4d085308a70a1108b1ed3308e9085b0be108e109afee5f080108b1088f084b0bedeb0108d50bfb09110949091bee1308cd08ab08090a3109a9f025080108ed094b091708d7f0090865092f091d084b080df4fd0a990cb1080908c1f03f08dd082f08a9083f0aa1100f1233cd010839080709510ad1089b1127097f0949ca1108c70c2708fd09b108050b01081b090b0847ccd109d508b70851097f08e50b0108d908350903c9090c310b130af90acb08830daf09130879c90b09390bdf092908b509a30833094d0bc908d7c60708030923096d083f08d1085309df089109df088dc40108ff089b09970b05089908350baf0a010ad1c803082d0b35088f08d5086109db0bf70a270bc9cb7108ab09d90b25081509bd081509bd08ab0ae1c401090f08350dff0a15081109a509210b530905c7090893087b081b08a509df09d509ab0ee509e7ca23093f08f90a7d0a2708c10925082109f308cdcc470b7b0bf10a7309a108fd0bb90ae7084fcea1083b0a430829080b0af908ff08990855088fc7010b510afb0d5708d509ed0c0d096b0ad9c803088708f509ad0a8709c90a9308cf08dd09f1cc07102b0a4708190a030ce509b3093d08fbcc2108010991089108390e8b08f108dd086508a5ca0f0901090d08af090f09fd0855088f0a830b43d3010a9908e1098f0993092f09df09c10823d933081309d70b2308bd09a50a370ae5dc010949088508130ab308e70a7b0985de0508b313fd08530807083f09efdd01081508bf088308cf081b0ca5094de327143108fd0833094b0865e6330901085308d50a7d09a10975e729080108e9089d08830beb0929e20308b90c8f0815094f0a9d09c7e8490b350fe7082d085d0853e301089308a908bf0d9d091b0991e7010937089508db094308630861e70108fd09d909cb0827080708cdeff50ab90be109a70a11ee0509610a6b0a3b09650879f173090708e7098908c30851f51308ef09c90a0d0acdf61d0a4909bb08f108a3f6030819096b08330a63f601081708d5084f082cff250a690a49e93310cf0e450803094fea33094109170e8d083308c5e401086709fd08cd090509b30a31e501094f0b1908a7081108f3080fe90508990cd3081108f10ac3ee0708450a97087fff010a8909cd08f5088ff90508a50875095b0941f6010a2108e109e109cdf807080d082b09bf0823f50508570c25084508d3fa6b09f70a3b0873fd050a4f0a8908dbfb0509890a370c9cffa3090d091b08d9f9010909086b090f0899f901097b081508a90811f9070a650c450b41f6010961080509bf0a29f5010bab092308190821f601093f0ae308050821f801087708b1099908f8ff4908250bf108baff53094d091f094cff4908f509a708c6ff13080d0a8f0a80ff230903094f0a00ff47093308c50c00ffa10ac30a40ff010b5908870880ff03088709c30a00ff0308811800ff211a00ff0f8600ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b832_1 := unpack 703 0x30e0390010881089909d98f030a0b083308018c6109d10b6f083d86030909087b08ab08a18a2d0a5d0ad308f98ef108f9093d09218e5d08fd0dcf08f3860b084f091f08ad0a3984070a9b090f096d0901223f60010a5108010af50a25238168870b0509cb089b1a010b37651b0955098f0c130c0308030807094963350ad108b108810831080f094f0edb6519094d098708e1097309910a63084b08915d0109e7080708630a9b098509750b050b255d010a07085308a3086708e30905084b089108515e0108090871082b0cf908890949087d08690a730833550f083d09f7080f0dfd080d0ec10875087d08995b0509170aa309b7080908ef0949080908070961590508cf080d09f708e909a108610b8b08810ac15b1b08890adb094908f508930817087908550af75a0f08cb08e109fd0a07096909b5086308eb09655c370b4d0859097908c10c4909ff08fb098f5701082f095108d109ed083508d9085d087308ff08eb5ded09a50df50b1f0821098311bb087d4d030a890865101708df08090fa908b108e109114e0708d708f90a190ae50ac70a7508f30873098f08bf525909a30847081508c5085508430d3f082f086508155385093d09a90ad1089b0811091b08b908b70823099d4b010b0b082109950ae309ff0a130b390811081909674b010b030933097508d908350a2f0a7908a90ac309895009085b0a7708e309f90a93082b086f089908990aff5411086d0a13085b093f0a3d0c17088d091b0c1152190805083708d30903089909e1092308e70a0f09dd54f308330df308ad0a13084509f108f90b1108f351010c47081f098708ab08e70935085f0811083f08bf552708b5081b0c0b0a9109a5098f09fd086b0a0f4f0109a308d90c31083708dd0aa50867087b090f0cb34c010dd90d750a6b0a4f091508b10d9f087d09694b010a1f09a309190c590b5508cf086f09f5094b09c14d09089708610835094d08790983085108f9087f093908d14a010bc508f508a50cf7081b0ccd09bf085108df0af94a01080509d50a570889095508a10c2b0adf0a810a954a010c8d0913090709490e0108fb0a4b0c210add4b01091b08d30a0708f1098b0d11080909e5080508434f010ad908d109bf09d908d10a050959088309550bd556a70827082f0be708dd0d310899080b08370b8955e109fd08390925084b0d0b09b30a7908a309cd4e0108050cdd0c4b09d90b01099108990c7108335543098108530ac309490d1f09670f2309d350010e670989084f0bf5106911070813550110f1087709af08d70e0911010a6d56010e7d08850a9b08790e031307081357010d590943093909551e010a6d5d73098909b108a90a691e0708135c030afd08b70a890a2d1b010a6d64010bd709310a0f1d070813680f08b3084f0a031b010a6d6b170beb290708136c03080929010a6d6b0b0a9d2a0708136b070c5126010a6d702708e1270708137005081125010a6d7129081f260708136f070bc123010a6d769f29070813763327010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708139d010a6d9f0708d39f0308dd9e03092ba78da79fa733be00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b868_1 := unpack 528 0x3223f8303120f1281852d10210901093709037c4b08c308870e490ae708b373050b0d0913080708b108c9088979a709d30d1308cb08f9082772050e05081b0d71080509a3741d08ed0823092509f308cb08b97449082d08f308d7085f08350b37711f0c7f09b708c5089f083f081d6f0508d109bd0899089b09910ac3752509ef0ad308330c370a8b7527080508c7091d092509a508c3758f089b095f08df08e5089108a1744308df0ab50849087b084f08c16e010bc108eb09230bc709f909c57327083f08c109fd09db0891089171030a1509a30c1f08a909e508a7720f0813089b09c90b9509c5081174c7096708cb08a108dd09c509876d0508090d9b0b6708f9097708ff6f1108e70a4d097b09fd08830a4b735308770a3b08f3086d085309d775d50a03092b09670a550b477101099708fb08130bcb09a9086d710108470a3d08bd0acd088f086f7201084f0bdb0a030bc70831790f0fc30a6709c708a509c97303092308ad08350de50d9771090a2d091d08d90a3508c7087775e908650bc70b07083b0b8d6f01082908f108c9093b0b75091f7301093908590887085309d5090f7403107b092b08cd0b770825741d083308a508470a61090b080575190867084508d709a7084b08f5740b0a21099708e90edf099f72010ac70af508ab088d080b087d7ac9090708a50841086b08397b0108930b670a8308ab08d18165086d080308970e117d0f08fb0a010bc70ccd7901082108b308a5097d0bf37b0508bd088f0aaf089908b37a010a29096108d30b8d8623085d08c509d70809821308b108590ce908e176c30e7708d9080508050aa76f0308c90801090509030ce3092d6f0509470e8109710c4f091f70030a8108670b33082d083d0add732f08e1080908e10a9108a1090d6e01081f086314610c05080d76af0b11150f08b9086d700308b309ad1c050865700308b1091b1f39760708a908971d070a156c010a1b0b071a010c896f3f080b08071f0f082d6c0709310a81260f724908cf082923037335087509c1950f091508c1950109b50821930b08350b0d910308830c1f9509083f08f39bc36200ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b868_2 := unpack 690 0x33a7c90c03920109c10c099101093d0f930e03080380c30c0909b708330a09790308db09650b0508cb086108cf741d08230d4b0803090508f509436f1d080109b109590b7708f9093170110a2509a508db09ef09750c756d110bcb0acd08a3086d09650c296a030a7b08df09bb0a7508cb081b08d96b070b0108a9087708350837084509dd6d1508b308d309b50acd0ea908b96f4b080d091d0c290811091f087f6f230b070a050991083709c309c56a07083908670a67095b08590899095572fb0acf09a1085709f908b109b571150999085f0a77091d09f709e16c01087b089d08a50969097708e109396d0509b309d90a33084d0b050a996b01091308a708fb0987082b090308f9703308010aef09cb086b0b0108376e0b0c7f090f094b08050985098f6f1108910ae30ab50a4f083d09df729f0eaf089709690bc70a27780b0a73093b0ab909a309cf6c030cd90877081d08bd09a108176f01090508f30a2f09f709010ef96c01082d086d08250aeb0827084b0875700b097d0a57088509910a2b0987700d0b010ac508d9085308db0a3b6f010e7909ff082d083909d108276e010a0309d508210c6f084509e56e01093f08a709bd08a509830a15783108ab085b09ad0c1f0ab97591089d088f089f08b5086509c9721108410fbd098d09050cd1721f087108210a21083d0929087370050925082f08af0949086108a36c010969082d08bf0ca7087508310931580311070929088308110ca708bf08350807590f0f7f0a5508b108830bd309cf08650873580b099d0d17083b0b15089b083d094d0b27590909f10a01099308430891080f0bb5081509d75605081b0b07088309590805097f0a5f09e308ff54010d290cd5084308bd08d708cb080908e708c156070ab5082709030ac5095b08f908a50a7b08ef593b092509a109830803096b08f5089b08ad0ae95401080108b108b108b3093d08bf09930d810c915c8708c1099b08a30d7f088d086d09bb0bbd55010b6f08950b9d0857089f09cf098708e3082b57070801091d08430af708bb084f081509910a2358050855088f087108f50a5109750cb908116367086f09b10bed0b350a8d09f509975f01094d0955087508a9088f0aab0bc5081d5e050873095308a50a6108910941082f098d580108850bbf0911082509c50b0708a108f1083b5603090f08f9087108670f2b08b50825086908fb540109db0a03094b085b08f508b10a610ad50a1b540108210813084b0b6908bd0a810b0308ff0a1b5705082b0821088d09af08db08e71001093160750917090b08eb085708b5150709735d6f08e3086508c70abd081b1a2508155505088f09310a6309d708551c0d0a8952010d7d0a910877088f09911c03082d5a890899084d08b109970871220f5be3087908f5086f081309cd2103593309090ac10819081508437b5f08130883086708850a2b7d95081708930da10a2980bf0a7708c90b81096d7c0308d909b3089f10c379010979081709cf12037a0109310881990f09c3a6f3a00708759f010889a62da503a503e900ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b872_1 := unpack 906 0xf3b0010979a8c111c7900312090b7f0b25910909010d710c4109b38e270c0708ed0ee10b978b25080f08730971090b0ae58a050b07082f0915086d0add8a05081f0b8b0a57093f0a417a030c010989084909110885083d09377701094308c90a1108a90a210cab085d7a13089309d70831099d08c7086b08457a0108eb0aa1081d0a3308c508ff0d097a090909081d091709a70c19083308477b2f0ed308770861085d08db087b083976c309e90abb0a830aab0845094b0b476e330c01081b09270e1b083b08d9081508396ee309170b9b08f309d5096b0a27089f0b476b5508c10a790bed084f08530805083b09bd083964010bbb08d90a7b099708df092f0d5f0813094769370cd508070975093d089108df08d50ac50839692108190b13086d08d308570bbb083b096309476607098b0a7d08770e5308d30adb087b080508396101089d0827080b08a50a3109bf091d085b0b0309475f010abb082708cf0b7509bf08bf08cd08230c0508395d010d8b082d097b099309af0897098f08070a0309475c010f0f0acb0b1309a90df1083308930b0508396257087b080d08c909f309750833092708cd0b0309475e010a21081d08cf0a710bed089f0d190f05083960a1083d087d0add0acd08c70b7b0a690f03094759050a21081709f70871096709a309c5086f1205083956010a19093f08f10a6b09170889082f1c0309475c4d0a8d08f90967080b0a7108c52005083955070a710871082908250849097108f92003094755130a21081b0a4908c10a390b29230508394f01081509a5084309df085708690b8324030947558f09bf0ccb0ced0d9b2e050839500508d5086b08a508b5089b08b7300309475349086f099f09130bff08dd3105083952530905085d09190a5d09e5310309474b01094b082708fd0a6508df08d9330508394e13081309e30c810aeb086d33030947508d0a9f09210b810d033605083948010bef09790c4709db0891370309474a0509130b6108a1083109953a05083947010cb30b7908830f8d3b03094747070a3b0cc30a0f0bb13f050839450308811d5308413e03094749211f1909c140050839470f200308e1410309476d3f44050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b003095faf0109a7b7d1b859b971b835b70fb7039800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b872_2 := unpack 1225 0x3bb33b001093db107082fa8010885081d18f392090a991401097994910a890ac111c78f0909e10a990b7f0b258d01084908ab0a710c4109b3811908810851087509ed0ee10b9780f9090b090709630971090b0ae5790109c7090f081d0a6f0915086d0add7903099f0b3d08ab08ab0a57093f0a416c330f5d092309550a5109110885083d09376cc90d3b092f0801088108290a210cab085d670b0a1308e9099508a30a2908cd08c7086b084568010b350b0b087708cb0877080d08c508ff0d0969090b210863081709430889080b0c19083308476ed9083908c30a5b090f0849089d08db087b083967170827095b0dc70823084908b30845094b0b476407086f0a210a41084f09c9085d083b08d908150839620108e5086908cb09cd08cf08c109ab0a27089f0b4764090b970ffd084308010ab30805083b09bd083967990aa109350861083909b7082f0d5f081309475f0708410d2108010ba708f3085108df08d50ac508395e0f087b0bdf099708b7097909170bbb083b0963094760bd0c0308ab08850a2d09ab08d30adb087b080508395f89086f08690ba5087b0afd08bf091d085b0b0309475801093308b308cb086b089f0c2f08bf08cd08230c0508395701089309110a15092908af0a6f0897098f08070a0309475b57092509f509310a690ac90cf1083308930b0508395a1f09530993081b08f9087b082d0833092708cd0b03094753010af30fe308bb08910929086d089f0d190f0508395305084909a30867082b089b087f08870b7b0a690f030947552109fd097f08650b130aa70aa309c5086f1205083950030839099d08830a49089108af0989082f1c03094754550809099f09970a81095b08e108c5200508394d010821084308ef0b43081708d7088108f920030947524709490897097d08a308d908c90a29230508394b010cc7090108270bf30fc50a8324030947504308e1080f08d708a909df0893300508394d09091908e509270901083708bd300309474b030a6508630ab10ba908af08952f0508394e0d08fb095b10fd08af0b0f2e030947490108f50c4b08270a27097b0985300508394b170823082d086b0ba9084908cd3203094746010b4b091b086b093d09510a17330508394601094709d508af0c4b0815094533030947480f0a1108670861092b083908a336050839481f0a090b6d099309e90af73703094744010acb0867088508a7088b08013b050839450308551761084109153b0309474a2d13030ecb08193e050839410109911e07088340030947410308811f0109e5400508394781280341030947453f280344050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b0030947b1050839b003095faf0109a7b7d1b855b969b82db703b703d900ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b953_1 := unpack 815 0x32100ff092300ff871f00ffa51800ff1908571a00ff9908691600ff590bd10e00ff010a1f08110d00ff0108550bc11000ff1308a308c10b00ff0108470cc10b00ff010ad50a871200ffa70b510d00ff010ad708f10f00ff05083108310d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010f03fd0108350a01110f08f3f505083108010b0308ef0819f10108350a190a010b570841f105083108130a610de30821ed01083508050949092109c30abbef530b8b0ae10b95090b0849e70108350c530f490b230b07eb530a45094b08a90827096108ddea4d0841082708fb0f1308f9eb0508310b89098b0d71081d086fe94d08410b49092f095b096b0895e85308110c2908cb080508bf0875ea4d08410a03080d0887081d0937eb530811121309650a19080fe94d08410e01087508f108430a03e6530811133f0b4308370b33e54d0841132d0a0f08a50847e95308111553085309cb0875e84d08411101085f08e5084508bfe553081112050863088b081b09d7e34d084119c508ad095f0951e35308111e4f0e850833e2350841130109190975097b09e9df3508111cb90cfd09790879db350a4d160d0977080f0bff086ddb53091d14010b230955095909e1d501080108951931084109330e51d7010929088b19a50b630a010ab3d70108470825150b09a10a4b08eb087dce030e21082712030945083d0c8d0a3fcf030901080708eb0e010829099f08ab086b0863d22d09690d2112e109bd096b08fd0a03d00708bf0865088b0c19090309c9081b0801dd2b10f50fd9080d099908f30a81dc5b09c90e1f085b0c6f08bd084b0801d6010b270bb70963089109910907086708cdd80b08a708b908130aab0aa9097d083109f3d50109a908f70ef508fb0c290d0909c3db0f08b709cb083708bb089d09fd0809e0010ad708d908650a2f09df099b0883e30508c909cb0bc1080908230961ef4509470a550a090875092de90108690a11084509430a830939f0db097508a109cb08190dedec05094d096f098708b509370871ea030abd09f509d10867091d0831ea0308630861098b099709fd0929ec150b1d08dd08a508d308b9087fef070b8108870bf509af09d9e90b08eb09b30b0f0857080108f9efe1095708410d8b0b230881eb09081b090509f308470a510845ea030bc1080908d108d7084d0831f53d084b08bf08830b090889f5290ae1093708cd08f708c3f41908cd080708730afb08d9f50d08070a2509b9088d0a81f52f084508ff0a8b083f09e7f0050aff0915086d08010c31f1010859080d0859087108c9f50109590d4b09e108eb0891ef01087908870ecd0a8108f1ef010bb30d3b0cf10bd1f101099b08070cab08210881f20109170a2708e9090908e1f303089f086108810a810961f83908db0e09100ff5010b970e030f00fff31f00ff030c00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b953_2 := unpack 890 0x32100ff092300ff871f00ffa51800ff1908571a00ff9908691600ff590bd10e00ff010a1f08110d00ff0108550bc11000ff1308a308c10b00ff0108470cc10b00ff010ad50a871200ffa70b510d00ff010ad708f10f00ff05083108310d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff05083108010d00ff0108350a010f00ff0508310d20ff01089908351040ff03097d08310d20ff01086708b50a190c00ff4909210a190f00ff83093b08090d00ff870bd108650d00fff90a3108ad1933f37d095708510c19088308c9ed050bb10b35081b0a910bc7eb03080d08b70ac308a908750a65f3a9086308c508b109410841ef010897082f08f3085508950801f37b08630b3d08f908730941f3bd090709b112970869f14d0823086b0a8d0b0b095df053080d08e3089d08d708bb09e9eb1308550895084d0a6708090b47e7050ac7088708e909190b3708ddea1309a10b7708bb0a2d08bd0871ea5308110a890af108a5095d084fe30108350909081d086708ef0a6508ade95308110ce90ac911270a51e54d08410f9508ab09c70bd90849e35308110e4b097d08190b5f0ad9e24d084108010981080f0b93097b0851e15308110d130a450ca30a870921e04d08410b01080109cb0a3708f10851e05308110c010983088b086509bf086de04d08410f090a330a3f0a8d0a65df5308110c010b0708910a4b084908e1d3030a35084113830ba90ccd093d080dd1030a35081112410899086d085908230a35d42d08510ad309610b1109b50ca5089b08f1cf01080508870999089f08310df909070887095dd1030871089509b3090f086f086309f50abf08b7d875083109e1098109c709bf08db0a0708abd3050907094b0df30817080d0a3f08ed0977d3c1088908270a4108fd098f08dd0805098508b9cc03080108a308f508ad08e30947080f08410a0b0869cf2d09690801080b08eb08cd0b7108a909910b2dcc0708a3092b0bb308e10b3509f908eb0921090fd12d08ed08f50b1709290bbf09330d410803d15109c30a0108f1086d0995096509590881d507098b0bb7096308f908a309350cbf08e1d9c108eb08910831089908990b7908490a91d7370ca7080309250863086508e308e90a01da530903082d09c308f5087f09c908c90901d81308a5096b08330a9708a7082d0a190979d5010e0d0a3d0d5d0b33081111c3de87095d095909510a570b91e601086908ff08e1084f0d070ca7ea1b09f309a709730a390815089de905082b09710a4708b508170815f1cb098908370b5908c7092def1b0b6b085908a9084d089508ade80509830b350acb08a908d308b9ec0108f50a910987089b0853087fe50109fb0ab508050875082309eb08b9e507091709a108a1098b084108410807e609090b0b0d080d0d21083f08b5e5030aa108c50b2709af08f10939f19b09a908470c530b130865e80308fd0b6108d70a6d09970a41ec7b0ad708ed08bb084708930971eb1108e1089b0a4d09eb08930951ea050935096f09b70ae1083b0891ee6b087f0a010aaf0cc70821e9030b9508e1085f0abf0827087fe801086b0b5b08e3083f0865097dee09080d08f109cd0eb509c3ed0108510a630b2509970b8df207095509e309470829088ff315087d0b7908130a090991f00f081108d108d509a30bbff2050a25084f085508470abbf6290ac909d10a4908f3f8050a87093b0b110845fe6108f308b70a250965fb0908a509b30b8508affff3089308ff08030899ff5109e3162dfc0308ed1f60ff3f1f60ff034c00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b958_1 := unpack 1098 0x3b22bb0dda701098fa603095fa60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b187031e03094762031f0f0c93190508b1640f20490b4916030947640b0843172308b108130a03090508b1684b0a930d010a3109630b01084309476bab09490d010a690bfb08ff08a508b16b170b4711330a9109010b4b09476507083b0aa50e3b08d5099708af083d08b1671b08290be30805090f083708c90a6d09475403120b08230b2f0945084d084f08750cbb08b14e0f080913250853081109730baf08ab089d09cf08474e090ab715b708690a8d0cf108f9082d0a6d09b151470865100108d3095108cd090f0ac1098b089d08a3524308a70a0f08f708d3085709ef083d095508e308db09054d010bfb08a10bd5082908d1081f08f508830ce908a709d94d03096308790a7f0aed0aef0a7f08d50805089f099b081d4e0b08cd08610a6308670bc3099f080b081d08ad0a35082b5245088b0885083b0b830afd084109a50c1308710a87521308610d4508c50dcf088d089508d9086d09e108ad564908dd0c6b08cd08850a9d09cb08c70a13088509e9554f0cff08510ce108c70b970f2d08f90961086756a109390bd909450857088b09ad08d90a8f096308315633081108c308b30ab108e708290a6308fb0a1d083d5511088b08a908d10959088f08650831082f08150b890ad34c0108490c0708590a410abf0d3d0c5d09e30aff08e94c030c4f09a90a8f0a6909310add08b908a5089b08d708c14c01093708e708410a770cc9091d0859097d095109cb08414c01094108bd097108cb09f50813080508f90af50d5709214a0108e1083b093d0b79093b09b7095508c508d10e91088d4d0b0a3f084b0a4d095b089b081d0807096309ff096f095f4c01082f0da108b5087d0bf508fd08830927084d08b509b355ad095d086f091d087b09390951087f08ad087f08115a63083908c70809090f08e3084108e50a6309d1096156050a1d09350adb097f08f508a7087509390993089158090b5b080d084d0b85085709e70a2909930c2f56010a370d59086b0867095f0cd308e3086708cd612708d3086f09ad0849091d0af308ff083109f35d010953097f0b6908010ab508ed09f7084909c364e90bb708270cc3089d08570a93082969070ce70b3f0a2d083d084b0c6b08836d230a070a0d093b081d0c3d0b9b72130d3b0b010b7b080d0ae709bd6d010819093908490869087f086908910a89701108db0a9309c10a2508fb091f09656f050a050973080b0a4d08110af308f373210d3b08d3089d0a170a350a836e0108c3097d08e708ad087d08df0807760108c10d3b08770a030a8f087177010c93087f0977083b0a590b31790f09ef0893086d082f08190ee77a01092508d10a9b0a0308f5083d7a010a5b0895085d08c108b9086d7d01091309a90af108fd082f08917b010cb308f1082b0863092f08277f270ad10a4d091f0b39080d8181095d08bd080b0aaf08817d010821089b08890b0b092308017c01098909870a4f0865084d08077f0708070837080308a108b5080d822d0cc709710c2309e1800110390809089908230981843d0857082f0cbd089308f17f030c4d09bb08fb08610b097d0b08e508ed0887080f08070a2980710bdf0857093f094d0a397e090a8108f1095909310c0984c908310937081d08410903840308050ac50905087194070937128d9301094f12c39a3314037100ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b958_2 := unpack 1580 0x3ae03b22bb0dda70109efa603095fa60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a50309475e032403240508b15e030a3308f3174b1e0309475f0508bf0b1913410893190508b15e01082b0e010d070e491603094762c50a2d09410d09093108130a03090508b152c30b07088509e708470a0109f109630b01084309474c0308090a0b086d081b099f0b0109690bfb08ff08a508b14e0b08070909085109670a8b0d530a9109010b4b09474c010bfd0905091309450a09093d08d5099708af083d08b1532115a708b308df0be9080f083708c90a6d094754c90a0308fd0825091309870acd084f08750cbb08b1517d088f0a6508250893089708c10aaf08ab089d09cf08474b01081508290e9509ed085b094708f108f9082d0a6d09b14b010c050bb3085908a9083108ad090f0ac1098b089d08a34c010959082f0a6508330b6d0a6d093d095508e308db09054f070843095f093b0969080b088b093508830ce908a709d953b70895089108cb08af09ef0a3708d50805089f099b081d4e0909c90af70ae1085d08030993080b081d08ad0a35082b4f0f09d9093b09e10c1109fd084109a50c1308710a87531508b70d130c810837088d089508d9086d09e108ad52030be30b1109b508c90b9d09cb08c70a13088509e9553708cd0a5d0a950ccf0b970f2d08f9096108674c010a4309bf099909b50a17088b09ad08d90a8f0963083152a508e50d9108e50951086708290a6308fb0a1d083d4e010b21087b0bd50963093b08650831082f08150b890ad350250923094d08590961093b0d3d0c5d09e30aff08e94d0508b7081d08970995088708110add08b908a5089b08d708c157dd086b09eb0ba30849091d0859097d095109cb0841531109130a6b09c308950813080508f90af50d5709214d0d09ed08b5087908b109d709b7095508c508d10e91088d4d0908d908d108d50c2909bb081d0807096309ff096f095f51230a830b8f0a2f0c3508fd08830927084d08b509b353110ab70807088f09f50a390951087f08ad087f08115705089708e50bd909a108a3084108e50a6309d1096157050815096908b30a470a7508a70875093909930891582d0a4508a5083708cb0c5709e70a2909930c2f57150b890915085d09ff0a5f0cd308e3086708cd58010acd0d51080b08230c1d0af308ff083109f35c0908950c7708970a350ab508ed09f7084909c35e11090b0a5f081b08a50a6d08570a9308296a570a31092309210c51084b0c6b08836b5f0891084b08d912e7093d0b9b6b01099f08cb08c1088b0839096b0ae709bd6c050a5f0a7f0a2508a30c5508910a89708d086b08b90b610821087b0bf709656901090b081108730cb908fb084d080b08f36e110aed08e10845080d0b270a4909836e0f0801085d08b909ff087d0813087b740108bf0c0708cb0825080d0823081574030c070bbd0a390b5309ef096f79b708230a5908730c4f0b9508136e09083d08f908870855089f087d0a6908196f3b08e50bcb080d0b0109f508f30aad6a01097b09410a730f91095108b909496b01088b091f084f0a9d09af08910875085970010f57087f08ed08e308a5083309116f0110d50aab09fb085d0a9d0bf56f010c310bcd08f9089908cf08dd088f71070835081d09c708bd087108170c557a6709e708470a510a4f089908fb7a050c2f085f08fd08a708f709ed750b0acd0af508f30ac908c308a376010a73090b088f0a55099f0d2174010b7b09cd0ccd08050b5f081574010835083708b50f310ce108557b89090508f50bef086908a108e974010a09086308e1089909f110a575010ae109710937081d08410d337ec70ae50ac5090508710b037f070a270937128d89010a21094f12c38e0f0c3314037100ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b958_3 := unpack 1938 0x33b0f9a70109c7a60309bdabbba803095fa60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a5030947a60508b1a50309475e032403240508b15e030a3308f314090c03150309475f0508bf0b190d010b490809140508b15e01082b0e010d0709190a811103094762c50a2d09410d090bc708030883090508b152c30b07088509e708470a0109f10ac10a41084309474c0308090a0b086d081b099f0b0109690bff08df08a508b14e0b08070909085109670a8b09050ac90a5f0e4b09474c010bfd09050809089109810a8f087509a30a59083d08b1532115a708b308df0be9080f0adb08ab08ad094754c90a0308fd08250b4d0b7308350af3089d08bb08b1517d088f0a65094b0827095f0d9508f50c93084f08474f1109a50a810aab08b509d9081f08c708e50837088509b14b010f2b08b3085908a9083108ad0c79088308cb08b508a3524b0a990b6508330b6d0a6d093d0955084308bd09054f07084308470a3b0969080b088b093508830c79086b09d953b7089b088108cb08af09ef0a3708d5080508bb096b081d5025089309d70ae1085d08030993080b093b09af08c5082b500b09b1085b09810c1109fd084109a50b0b09550a874b0109e3086b0c190c810837088d089508d9086f09d908ad4e0308e508cf081d0bb508c90b9d09cb08c7090909f909e94c010bdd096708b909950ccf0b970d0b09cd0a010867502508050859089509b50a17088b09ad08d90a7f096308314b01136f095d08e50951086708290bc70835091d083d4e010b7d0fad0853093108db095309250b950b890ad350290a09083d08590961093b0d3d0c3d09e30aff08e94d050873080d08970995088708110837086d0983099b08d708c152550aad09dd09c50a69094308ab0ba90a1109cb08414d030bad0e6b09c3089508130a1708d508490d5709214b030bf908a5087908b109d709b70aab09570a3f0a91088d4a0d09230ad308d50c2909bb081d0c6108630faf095f4b190bdb0845088f0a2f0a0d087f0a01086109cf081509b34701086f0c6d09c308c708bd0987083108770b5b09510811548d08dd0aa508ad0895080d0bdb0b21092108ef0a6155850bcb08e90813081108c709e308e70b8309e3091154170afd089f082d09f909c10b3b08fd0bed0889084f59330f8f083d08af08f10851084d08b9093f08a75d0b09590a37083308230a0708fb0aff083b088b5e1b0905087f086709f908a909d309ab090909c55d010c59087b088b08c50aa3086908850a8d09f364450ed10843089308850a5109d109d709ff5e010c610947085f0847080709030a57088709995f010a6508dd08fd09010873093f09d90969088f6963087d0889089508d108df0abf0b4309bd652d096d091908a908c909250e41088b09a15f0109a70b6f0c77083f08fb089f08e508c508955f0111fb0851080f08430ca1088d097d09e5610111f308f3085109cf08ef08b509810811680f0f6d08fd083109a708ff0e550b996b7308ef0817089b09a109670b7b08e508d16f5d0a7308630aed099f08c50a1709c96201095708a30af10a910dbf082508490ad96afd0889082f099d09b5087d091309b708636b51085308bd08c70af9088108fd08c508a76b0f089b09ed09751115099908a908a76c070db70c35085f082b090108d708d16b0109030839092d08af08ad08990a0108d96b010a0108c50dd7097d086d0bc70ab169010819084f0a65082b08db0c7b08d508f56d130809083f089708850821096b089f08f372870a1b086108dd0833099d09bb08b76c0109390845096d08f70bc908c708e3740908d909230ba70995085308f1082176f509b50a5d0bcb08050bff0815751109390877096908d3081108910855721309470a6d0aa908ff08cb08d108e970070859094b08230919087d0a7f0ba56f0108010a3108870837092f0a370a337001082308030ae30885097b09090a0377f30a1d089909170b0508c57f3b098109dd0a2f0d1108a97f210c0f0d870f0f08ed7e0f12030881160f96211803960f7900ff00ff00ff00ff00ff00ff00ff00ff00
def b999_1 := unpack 967 0x3b600ff2bb400ff47b400ff4db400ffbbac00ff030895ac00ff0708d3aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae5ac00ff070813aa00ff010ae536037600ff070813280912c37000ff010ae5260f0aff08f37400ff0708132737117908036a00ff010ae529890a0d0d096c00ff0708131e010a570a010ca16c00ff010ae51a030af108c10c0b08cb6c00ff0708131d63087708b708af09996c00ff010ae51a250a0909b9089d08136f00ff0708131701081f09f708ad0e356c00ff010ae51301092b08f3093909b708e96e00ff07081313050949095509530a2508eb6a00ff010ae50f01085d09b50b8b0d9508296c00ff0708130d01084109290ef50a370a076a00ff010ae50b0108330ac7080b0a5f083f08e56d00ff0708130a010b7b0c7d08dd09b109616f00ff010ae50a03098508850837087d08ed09497000ff0708130c150abb0c2509f509ef08616e00ff010ae5115d09370913085d082108dd7100ff0708130d0109630a2309df08e1080d7100ff010ae50a05095d08e508fd08a50d3b7400ff07081308050bef0a0708ed08f509217400ff010ae50b4109a70989081308dd0b077800ff710e2909bb08f309730981091d7900ff27082b0ae7088708eb08f10bbd08077400ff07092308bd0a2508530a870929081d7800ff13089b0a450b6708f10801094508077300ff0309cb0a1908d50a710a510811081d7900ff51091f08fb0a7f08c308bb0a4508076f00ff0108df081508c30851099309cf0911081d7700ffef09a109b708b7080f08030d4508077300ff23096309f1084f08e308030d11081d7200ff0708b9088508dd0c31184508077800ff41085f08130b491711081d08037000ff73089b09fd0a291911084108097100ff2f08d108e7089b1b11081d08e76d00ff09083908fd08a71b010ba108c57000ffe508450c3921110bc56c00ff0108ef37450ad96d00ff0d08d52f01081108617300ff213101081708f16600ff0109f73c89080d6800ff070979392308916300ff0108e9081b33010b795c00ff610881080b090f330109315800ff0308c90cb70a0934010c295500ff0509470bcf421108a95700ff190905088940010a295900ff2f08e10801410108295500ff010bfb0bd747635d00ff5708810829a200ff3b0ad30859a000ff3b09210a91a100fff508330ae19900ff010a1b080308619d00ff3f080b0dd99f00ff7108890c019a00ff010827097909599a00ff0108ab08ab09019f00ff0f0b570901a300ff1508a90861a100ffb309a109119b00ff030883080308ada200ff9308ff0833a400ffc30e03de00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b999_2 := unpack 1271 0x330a33a400ff0308f308c9a800ffb90cf7a300ff0908510825a500ff27087b08c3a200ff1108c10a9da300ff21085f098ba000ff0508590ab1a600ff810ba5a500ff0109d9081ba100ff0509290875a000ff010bed08d3a200ff29091709a19e00ff0709330cc1a000ff09097709f5a400ff330d27ae00ff2108ffac00ffd30815a400ff01085d08f3a300ff01095308cba200ff010a7d08aba200ff0109410973a300ff030809094bac00ff210833aa00ff170a2bab00ff2309e3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080b27030aff08f36d00ff010ee3281911797300ff43080b250b14c76d00ff010ee3210108090f257400ff43080b1e010a070f2b6f00ff010ee31e33089b0c410cb96e00ff43080b1d63084b08b708b109996800ff010ee31c9508f109b908a1080d6f00ff43080b1a03090708bd09f9081f6a00ff010ee3160f0abf0ac7082708f97200ff43080b11010ba909550aa508136f00ff010ee313110db5081109e908f57300ff43080b0d01085509290d7b0973087f6a00ff010ee30e0909230be109c511c17000ff43080b10510bc108f7087509c708c16a00ff010ee30b0708dd08850837087d08ed08257100ff43080b0e5308fb0a0909bd085d08ed6d00ff010ee3115d09370b4d09e90a3b7400ff43080b11730a61081b09ff0a217000ff010ee30a05095d08e508fd08a50d077400ff43080b08050bef0a0708ed08f5091d7000ff010ee30b4109a709890a4f09ed08076e00ff010b610801099508df089908cd0801081d7000ff010907080f0973090708eb08f10bc508077400ff430a1b087b099508530a870931081d7000ff01080308430b9d0a6708f10901084508076e00ff010b550aff092308470a450c91081d6f00ff010c7108050881097f108d0a4508077200ff870ccb089d091109dd089f0a11081d7100ff2108df0ead099b081308330e4508076a00ff010e9909630b1f08a31611081d6c00ff010b11096109e308011d4508076a00ff010e61085f0e811c11081d08036400ff010b6108cd08bb08011d11084108096400ff01080309fd093b08cd1e11081d08e76a00ff730827097f09f31c010ba108c57000ffe508450bc322110bc56c00ff0108ef37450ad96d00ff0d08d52f01081108616900ff030a213101081708f16600ff0109f73c89080d5800ffc310070979392308915800ffc90b0108e9081b33010b795200ff0109ed0981080b090f330109315800ff1308e90cb70a0934010c295500ff09099f0bcf421108a95800ff4908a5088940010a295700ff1d0a910801410108295900ff0908410ad747635400ff01091708d108299c00ff07107308599f00ff270a5d0a919f00ff370abf0ae19e00ff270d0b08619800ff0108f5090f09d99f00ff790b9509019a00ff01087f099909599f00ff370bbb0901a000ff1d082f0b01a200ff11086b0961a000ff5d0b7b08519a00ff0108e909c3082d9d00ff0508030d539e00ff0308230c73a600ff2708ffa800ff038700ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b999_3 := unpack 1334 0x330a33a400ff0308f308c9a800ffb90cf7a300ff0908510825a500ff27087b08c3a200ff1108c10a9da300ff21085f098ba000ff0508590ab1a600ff810ba5a500ff0109d9081ba100ff0509290875a000ff010bed08d3a200ff29091709a19e00ff0709330cc1a000ff09097709f5a400ff330d27ae00ff2108ffac00ffd30815a400ff01085d08f3a300ff01095308cba200ff010a7d08aba200ff0109410973a300ff030809094bac00ff210833aa00ff170a2bab00ff2309e3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee3ac00ff43080ba600ff010ee325038700ff43080b27330aff08f36d00ff010ee32001086f11797300ff43080b254514c76d00ff010ee31e610b710f257400ff43080b1dcd0b0b0a0109b36b00ff010ee31605088d089d0c410b976f00ff43080b171108190ac3087b0ae56b00ff010ee31711095f081908cd0add7200ff43080b196708410831085f0a416b00ff010ee3160f0a730afb083d09377100ff43080b11010813082509ad08ab085d6c00ff010ee30f010bd30a71093b08457700ff43080b0d0108530a4f0b1b0d096f00ff010ee30b0108210aa308890aed08477500ff43080b0c050a7909570863086308396f00ff010ee30d1f0d3b0a6f09a50a477500ff43080b0a05082108ad0a9d082108a70bd36700ff010ee3115109f7091908ad0b2309196d00ff43080b0c030899094108ab08a508490ae16700ff010ee30d2908630981088b083b080508816e00ff43080b08050be50a7f08f9088908030c4f6500ff0109070a610805085709b3083d0b15088108a16500ff010b610d2909bf0b9b0bd3080108bf08416500ff010907080f0973092108ab09fd083d0ae3089d6c00ff430a1b087b0853099f085f091308990af30d335b00ff010a0d0a31113309fb098508970afb088f08f96200ff85085308fb0dbf082f08170d4b082908c908975a00ff0108070a41085f085f09a50b350a170885091108496000ff870b6508c313dd0829094b080d08d108355d00ff010cef088109b9081d08e5085908a70a5708e309155c00ff010a090893081d0bd3092308730c9709d10cad5d00ff010b1109610923087f0b4b0ac10c35087709375300ff030a010e61085f0e8109871175088f08ef09674b00ff3f08f910430b7309dd08810a4d11a308f508270a214500ff33088308130801080309fd081d08e7092b0b0108110a830865086f4400ff650803090509030899083908fd08e708a7139709bb090308df3d00ff0109d30801082f13e508450bc30a21145708f1083d083b4400ff45086f0b5d0c0108ef1909132b0939084f0a0d4400ff21089908b1130d08d515031107083f0cc509a14000ff010f1708570e030a212b270b9d082f08c93e00ff0109010891083b0a0109f72f3b08c308230ba93d00ff010969095308fd0b0709792f19083309a5086d3e00ff011111094f0c09081b337b0a0f09633f00ff010ad9082b085f0b03090f3405099508933f00ff01091b087509391409360b08e54d00ff43089f0b3b4a050c2b4800ff11094b0c394f5308a94300ff01096b096f08874a030ca54700ff0909910da155f34800ff0708590b2957034800ff010c110a97a000ff090a6909c9a300fff3081f0829a300ffed080909f9a100ff21090509dda000ff0f1293b200ffc3d400ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b1002_1 := unpack 1023 0x30aff08f3b4191179b10b14c7ad0108090f25ab010a070a0109b3a803089b0c410b97a7cd0aa3087b0ae5a00108c70a1508cd0adda31508710979085f0a41a48b08af08db083d0937a4dd08f1086d08ab085d9e0d080f0951093b08459f03090b0a19081b0d09a1b308710a190aed08477c031d010a7b08210ae3086308397a0318030d410aed096f09a50a477c2d0a0f0c390819095b08810ae9080d0839790f08190825082308a3087908ef089908ad0c47740308570d65094b092109a30803085709950839763b081d0bcd08310b1108ef0801088b083b09476f0109bb082d08df09a10a210979087f08f3092508396f03094108330975082309430a9f08f3083d080309476a030c8708d909e30aab08cd094709ed088d0ac508396d730b03097708d909e3093b0885086b09fd082309476823089308e30bf30a150a6108650a1f085f0c450839620108ff08e508cb0acb083d094b0a91099b08ed0c430947610109dd09cb095f0c63096308ff0bdf082f092108050839642509cb08d708f5080b0a83087b0a4f0b91088d08030947610909cb0aff099f0be50829082509110863095f0b05083961150a430a39090f089308d9089309ad088509b30c03094756030daf08f50a5909cd0b09087908ab08fd080914050839560f080508d508e109f509a5084109c9081b0f8914030947562d091b0a2909030e4909a708b108990d49170508395001095909bb0941088b09c7087309110a330d23180309475415085d0cb5080d08710e43087b08c308cd1f050839520908070a4308dd080108a709730bd30cf320030947511d0861081d08b5091d09190b71083b0cc3230508394e0709810aaf088908350851090d082d32030947538909e108a3090d0991081508a9370508395115080d0acb08e1094b08ab088b380309474a0309e3092f0b9708c5085d095f3d0508394803095908cd080508c1096f09f5410309474501086f082b0823098708bd0c5f43050839460708a7080b089d088709070a3d430309474a2d080b0901092f080f08cd490508394101096509d3083f09d30855089d4803094747eb084508b90ac708df08cf4c05083940010e0b083309c10a430b21480309473f0108230aa30a5509dd082908a14905083944f30ccb0bdf08b708eb08354903094743ed0cbb09a909fb086308a74c050839412109150b630afb0859084b4d0309473e0708830a3108990c31083f51050839430109810a330d43088751030947460309ef080f0971099d540508394303082d0ac308cf09f556030947457d08bb0cc30c9558050839410f082d150708c15603094744db1a09081157050839430318030a8d570309473c0b08cd1f935a0508393a070ae91d335b0309473b09082d7a050839390308037b0309473f037e050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc03095fbb0109a7c3ddc217c63fc1037d00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b1002_2 := unpack 1256 0x30aff08f3b4191179b10b14c7ad0108090f25ab010a070a0109b3a803089b0c410b97a7cd0aa3087b0ae5a00108c70a1508cd0adda31508710979085f0a41a48b08af08db083d0937a4dd08f1086d08ab085d9e0d080f0951093b08459f03090b0a19081b0d09a1b308710a190aed084774030803080315010a7b08210ae308630839720308030a0f0e030d410aed096f09a50a47742d095b09250c390819095b08810ae9080d0839710f086f08390805082308a3087908ef089908ad0c477005085509f308e5094b092109a308030857099508396ecb08330bdd08cd08310b1108ef0801088b083b09476603093f0967082108df09a10a210979087f08f309250839630109c908af0cfd0975082309430a9f08f3083d0803094762010bab08c108a30ae30aab08cd094709ed088d0ac508396509087708db0a250ad909e3093b0885086b09fd08230947660d0a4f082d0bdb0a150a6108650a1f085f0c450839642f083f0bfb0dff083d094b0a91099b08ed0c430947633b0a8d095d08c70ae3096308ff0bdf082f0921080508395e01092509e50d9d080b0a83087b0a4f0b91088d0803094762c909190ac709ad0ae50829082509110863095f0b0508395b05085f094f08a70afd081308d9089309ad088509b30c03094755010b65083108a50ab90f09084908ab08fd0809140508395ad1085d09dd0d890815084109c9081b0f8914030947540b088f09c30bff08b708a909a708b108990d49170508395413090508d50e61094f087309470a330d2318030947530b09ad0a1d0a21085f0d21090708c308cd1f0508395209082f0a0b08ed089b08c10ae50ab30cf3200309474f070a81080f08b90825088b0c3f09d30cc3230508394e07094109550b6508f909930acd360309474d03086508c3082f08b70945096b081336050839513d086d097d087d089b087d09cd39030947490108df08250959088308d30a8908e1390508394803087d09b9093908d1098308ed09873803094747050be90859080f080b08bd091f08453a0508394b090c1d089b08170ad309f7080b3a030947475508610e350aad08b7088b094b3d0508394207084b09d30aff096f0979085b08533d0309474001090f0bb70a9f0a15089d087f08593d05083947b30a59089b095d0acd0b3109313c0309473f0108570aa30bab0b9508b308f508f93e050839437b0c65088d08970ae308250d5d3e03094744330bbb09a909a90bfb085909754005083940bf081508430a670a750aaf0e57400309473a07090d09c30819089b08fd0823081b0899410508393b090a350d43083709650895094d0859400309473e61088309ef080f093d0b9b08450821420508394303082d096108e3089d0e5508b942030947457d08bb0cdf084d0811089d080544050839410f082d0d0708b10805090508854503094744db1417088f09770acb4a05083943031671081f09b30a8d480309473c0b08cd0d010d1d09910df9490508393a070ae90b010af70881098d091d490309473b09082d0b010b090d370b8b4c05083939030803148708ed0acb08374d0309473f03120f1203083f52050839690353030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc03095fbb0109a7c3ddc459c571c435c3051900ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b1002_3 := unpack 1464 0x3bd3f08f9b6011573ae610f810a97a5330c43087d0ae5a7e3090d09e70bdd9f0109af0c79084b0a41a48b08ff08db08150937a4df0821086d08fb085d850f190109110851094d08c58a21190108d10ac908e50a09888717030ae90b37099f084774030c310ce3179708410aef0847083972030ef1091109730f83080d096f09c50a476f010869086d09df082709810a430881096b096d0839710f086d088508a909270c2f097b08e50adb0c47700508530811082309130a0109a3091108a108a508396d6509dd0899094309c70c5108ef082f089f084309476a3108e309430a8d088b09850b4f0c1f08d7080508396959085709d709ef08950f830827084708dd0a83094762010b8308d5099d0b0d0ab10969081f08a708b90905083965090af309cd0951097708ab093b088708eb086909030947671b09b308ab099308c308e108850895084109490b050839620b08d50931095108f5092708cb0a9108ed09410c03094765ed08430c61083b0883084b08ff0bc10ac10f0508395e01092f08690839087508cd082b084b0a530833130309475f190ca10925094508fd09490831098f0bdd13050839590109ad09cf098d08050a9709a1098d080f08931403094755010919096308110b6909390a130955085308e31705083954030845086108910b8d0acb0d5908490a791c030947530508c708dd0839083b08a909a508fd0893094f20050839541308030a3d086d08370e790823089308c520030947530b08550861087f093108f1088f0c1f0a31230508394f010a970837082f082b0b7d0a610ab3080f240309475239090309fd0a250c45083f086d0ac32905083951391101097b08510ad509d5360309474d0309cb0807093508750a650e2336050839513d086b085f086708d3099d0a3138030947490108df0a9d08cf084f08310885091b390508394803087d09b9097908ef0a3f08bf08ff380309474705081d082b0831088509d3086b0b353a0508394b09080108d9099d0975097d0c8b3a0309474755086109010869089d08af0885087b3d05083947e9086d0967090d09db08ff08db0a63380309474001090f0bb708270801084f084f08ed08993905083947b30a59089b095d095b08f30973080138030947431509e50bc509b1094b0a6f084b08993a050839437b0a19086309cb089d08c109410b653a0309474319088b08b5099508490d9b082d08c93c05083940bf0a550b63097108d508450917099b3c0309473a070c6b0b63083309ff08530d0508933e0508393b090a350c21089b0899085b0a7d0b813e0309473fc30ddd08e108e308d10817092508e140050839461909d3080f0be7093d084f08f541030947457d08bb0cdf0999085b081708af43050839410f082d117b0d4709e90a294203094744db14170887092708d7086944050839430312070a4508ed094908ef440309473c0b08cd0d010d1b09d7085508e5460508393a070ae90f1308dd0b83080f08db460309473b09082d0b010c110ad708cb080f49050839390308030d010b7d0aef08ad083d490309473f031107088d09170a5f092949050839530108a10841080b09c148030947530508810841080b08c14a05083950010a7f087b084d08214a0309475647085b09410a0d4c05083955110873121f4d03094754a709bf088708f3500508394e07090d0acf5b0309474c01094f6805083953c369030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc030947bd050839bc03095fbb0109a7c3ddc459c31dc2038a00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b1004_1 := unpack 612 0x331733100f76030ac917c9102d771909c70e0109c710b76d0108070a650e010925101b0d2d5c0308df09491401081109e5082b0d815f49092308591983099508170d195c230e170a2f0d0109c9087d0b170a575b21094f095308c10a010a4909c908e70c055c2308f5084f08810e07086708dd084f0823603709250a9909530a1708f109010a4308f159050a3108f50c7d0a87091d0d3f081d08515601082108970e9b0be10a810a450b1708a95ed50aed08950809098308190a7d08110a8f5c110e5d0e370c01088108d5082b08115a03086109bd084b09850e23088908730bb35c07082f097508f5092908010831091708550ac358010a71083709bb08f9090109df084508a309fd5d390bf70a5b08c9080108a90a3f09b508115a1b08c308a5083d08ab0a05080f092d09b508f1570708d30867091708e90a010a19093b09a909c1530109c50a4f090f08210b01099908a108950b8158230aed0a2909210f0308c708bf087f0a015711082b08f908c708e50c0b09190acb10c15a810a7d0a4d08610981082b0a45086f0c21580908010a090849086f090908fd0a5508a30851580309d10d8f0db30a0909e70a6d0db9624508d1090b096f08050811085d08d509e1612f08a50b97088f0843081909e309b108b15d07092b088b083b08a50911087d0855081908615b0508650841081d0ac50a250b1308dd0c2159010ab909dd0d570921092f09fd089f09c1602b08df0a4b08a309e1093f082f0839093f60590cc30afd0985080509f1085b098b600108bb09f9084d08290901093b082108ed6c150875085b0883080108c10921086363010b61087f0821090b08070b450c39660508c1081508ef08f10801080b089f095f660908d70889085909e9090708830e7d66590a770855083108cb1301084365090aa10a8508b10a8d12010bd564130a8708c708530a2714070b896649091108370863092b152309cd5f01098908e908e1083f08ef1571083361030b9f0cbd081b0839142309d361010ba9080d088f08231507081366010aa90c2708e517010a6d670108150887081708051607081368010bd30e25082912010a6d6e1509b30a3d096d130708136f1108e3082f0bc311010a6d6d070d671003130708136d03088126010a6d73212a070813730f28010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708139b010a6d9d0708d39d0308c5a5bba533a70cff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b1005_1 := unpack 594 0x33b40310c9b1010a8709c7af010ae50a65b20908750b2fb0050a470a81b4a108db0807b2ff09950805af2708b70981ac0108750a3b0b83a5010a0308d908eb0993a31d089f08fb08870919a16b0ad50859098308c19d190ad308df08cd0c819a0508b909a3087508d70841870311010937086b09eb08a3093d7a090e0f110d091d083308ed08830863770108e708ff0899083d0915098709ab083f08537d370f1b08610c5d083b081108c10a2981890b1f08510b3b098d084b0a290949818715090ae1083108490a4109c97d3b09c10a130a050a2d0d150ac5089f73010899085108bb086308eb08d5099908c7089708c17203088d0b510aab0aa308f108290935094108d174d50869097708f70a5b080708b909cb084d0b816f0908bb086f08bd086d083d091d0ad50801084909fd6e090837085108f9096508fb0a9109df089b08d308bf724b08b70fa70ad108cb0ea50ddb0cbb700508f108e5082b0b130acb09770a0708df080f77510b9308430bbd0a7d0809086b08410897089f6f070877080308e30af109e5086b08f708e108e90ae572170ac10ae3084708f10ba1081f08c308510bff718108e30a2f09b30c8d0a850aa508250821088963030a1d080d08290af90835087d0be508f10a97089f087f6103090309a908af092308e90893081509b108490c050a87610508a10a1909f9082908bb08130953080308c50c290901652508d308e70cbb085f085909d109df0a310e71086968a90889084d09c90811084309130ab3080f104f0829640508cf0915093708d709430843088709c31333082d66b509b308ad08c30897087108a30881230f61050a51092f087d0803088d0805092125036001083108bb08a308210ba30a35080f86010bd509f1082f09ed08bb08599321083b0813088108fd08f50889932108c70a8108170aa50b258f010ac9091b080508f7086b082595230aa30bed093308bb08e990010a7508570853093509db08a197a1086b08bd08f70bdd099190010a0109370a9d0c1509499671087709f10a4908cb09bf9639085908af0891091b08159a110bb108d70cd308379b0708c30ad30ac70baba5ef0aa7083b0c97a493089108a508ef0817a0210aa1094d097308039f230d0f0805080908259a010d0309c90ab309639b010d190ac50829093d9c010b790a05090b0949a0090f010c3b08039f0311010a4b09e5b2030895094db305097908f1b00108d90b11b10108210901b961097fbc03e300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00

/- Combine the singleton masks by a balanced tree of unions. Every leaf
   has its own kernel computation. In check, the arguments after the shared
   checkpoint are the index, width, pitch, two shifts and number of pairs
   of moves. The final move is horizontal. -/
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 50000 in
lemma complete : Covered 0xffe757f50807ffdc5ff6c03ffebf2f7761fff1f7fdde0fff9f5fffb87ffdbb9ffba3afaf6fffdcdffdcf7d2fe8fffffffea187dfddff9a6f9f1ffffffff07feff5e7e7a1e6ffeffd2a07eefffffef01fffbfbbfb007dffffffca017fffffbfe017fffff7b781fffffffffc07eff6fdff803fffffffb907fffffffff01fdffffffe013e7efffef8 :=
  (union
    (union
      (union
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r8800 3 126 126 5922 1135 6719 (by decide +kernel)))
                    (union
                      (one (check r8800 4 93 93 4185 838 3590 (by decide +kernel)))
                      (one (check r8600 5 83 83 3569 748 1614 (by decide +kernel)))))
                  (union
                    (one (check r5200 6 80 80 2880 321 187 (by decide +kernel)))
                    (union
                      (one (check r5000 7 83 83 3237 748 2073 (by decide +kernel)))
                      (one (check r4400 9 153 154 20527 16524 4046 (by decide +kernel))))))
                (union
                  (union
                    (one (check r3000 10 80 80 2000 81 656 (by decide +kernel)))
                    (union
                      (one (check r2400 11 80 80 1840 81 294 (by decide +kernel)))
                      (one ((
                      have g12_1 : Good 151 152 7960 b12_1 7036 23345 1 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g12_0 : Good 151 152 18520 (duo 152 5610 2571 s1600.bits) (addr 152 5610 s1600.pos) (addr 152 2571 s1600.pos) s1600.dir s1600.dir :=
                        link 1760 _ _ _ _ _ g12_1 (by decide +kernel)
                      certify r1600 12 151 152 5610 2571 18520 (by decide +kernel) g12_0)))))
                  (union
                    (one (check r1600 13 80 80 1520 81 1922 (by decide +kernel)))
                    (union
                      (one (check r1000 14 80 80 1520 241 2061 (by decide +kernel)))
                      (one (check r1000 15 80 80 1200 81 90 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r200 16 80 80 1040 81 100 (by decide +kernel)))
                    (union
                      (one (check r200 17 80 80 880 81 94 (by decide +kernel)))
                      (one (check r0 18 80 80 720 81 223 (by decide +kernel)))))
                  (union
                    (one (check r0 19 80 80 560 81 79 (by decide +kernel)))
                    (union
                      (one (check r0 20 80 80 400 81 40 (by decide +kernel)))
                      (one (check r0 21 80 80 240 81 5 (by decide +kernel))))))
                (union
                  (union
                    (one (check r0 22 80 80 80 81 3 (by decide +kernel)))
                    (union
                      (one (check r0 23 80 80 80 241 35 (by decide +kernel)))
                      (one (check r0 25 80 80 80 561 57 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r0 26 80 80 80 721 47 (by decide +kernel)))
                      (one (check r200 27 80 80 80 881 1670 (by decide +kernel))))
                    (union
                      (one (check r400 28 80 80 80 1041 978 (by decide +kernel)))
                      (one (check r400 29 80 80 80 1201 594 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r1400 30 80 80 80 1361 188 (by decide +kernel)))
                    (union
                      (one (check r3000 33 84 84 84 1933 1574 (by decide +kernel)))
                      (one (check r3800 34 80 80 80 2001 612 (by decide +kernel)))))
                  (union
                    (one (check r4400 35 80 80 80 2161 149 (by decide +kernel)))
                    (union
                      (one (check r5000 36 82 82 738 3035 3550 (by decide +kernel)))
                      (one (check r5000 37 82 82 738 3199 1190 (by decide +kernel))))))
                (union
                  (union
                    (one ((
                      have g40_1 : Good 165 166 4873 b40_1 42965 10322 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g40_0 : Good 165 166 13273 (duo 166 3795 9772 s8800.bits) (addr 166 3795 s8800.pos) (addr 166 9772 s8800.pos) s8800.dir s8800.dir :=
                        link 1400 _ _ _ _ _ g40_1 (by decide +kernel)
                      certify r8800 40 165 166 3795 9772 13273 (by decide +kernel) g40_0)))
                    (union
                      (one (check r8600 49 171 170 12881 6764 3770 (by decide +kernel)))
                      (one (check r8600 50 109 109 5801 2098 1969 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5200 51 84 84 3024 339 5646 (by decide +kernel)))
                      (one (check r5000 52 81 81 2754 327 186 (by decide +kernel))))
                    (union
                      (one (check r5000 53 85 85 3145 768 1473 (by decide +kernel)))
                      (one (check r4400 54 151 152 21616 17667 6434 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r4000 55 112 112 3472 787 2861 (by decide +kernel)))
                    (union
                      (one (check r2400 56 80 80 1840 83 281 (by decide +kernel)))
                      (one (check r2000 57 92 92 1932 95 976 (by decide +kernel)))))
                  (union
                    (one (check r1400 58 80 80 1520 83 473 (by decide +kernel)))
                    (union
                      (one (check r1400 59 80 80 1360 83 129 (by decide +kernel)))
                      (one (check r600 60 80 80 1200 83 727 (by decide +kernel))))))
                (union
                  (union
                    (one (check r600 61 134 134 9975 8370 2255 (by decide +kernel)))
                    (union
                      (one (check r200 62 80 80 880 83 144 (by decide +kernel)))
                      (one (check r0 63 80 80 720 83 90 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r0 64 80 80 560 83 68 (by decide +kernel)))
                      (one (check r0 65 80 80 400 83 60 (by decide +kernel))))
                    (union
                      (one (check r0 66 80 80 240 83 590 (by decide +kernel)))
                      (one (check r0 67 80 80 80 83 7 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r0 68 80 80 80 243 119 (by decide +kernel)))
                    (union
                      (one (check r0 69 80 80 80 403 77 (by decide +kernel)))
                      (one (check r0 70 80 80 80 563 82 (by decide +kernel)))))
                  (union
                    (one (check r200 71 80 80 80 723 393 (by decide +kernel)))
                    (union
                      (one (check r200 72 80 80 80 883 21 (by decide +kernel)))
                      (one (check r400 73 80 80 80 1043 558 (by decide +kernel))))))
                (union
                  (union
                    (one (check r600 74 80 80 80 1203 1486 (by decide +kernel)))
                    (union
                      (one (check r1000 75 80 80 80 1363 1135 (by decide +kernel)))
                      (one (check r1400 76 153 154 2907 5682 11557 (by decide +kernel)))))
                  (union
                    (one (check r2600 78 80 80 80 1843 115 (by decide +kernel)))
                    (union
                      (one (check r4200 79 143 143 9630 13065 5151 (by decide +kernel)))
                      (one (check r4400 80 155 154 25809 29816 5329 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r4400 81 80 80 80 2323 157 (by decide +kernel)))
                    (union
                      (one (check r5200 82 123 123 890 4583 4221 (by decide +kernel)))
                      (one (check r8400 83 85 85 765 3488 933 (by decide +kernel)))))
                  (union
                    (one (check r8800 84 87 87 783 3744 2865 (by decide +kernel)))
                    (union
                      (one (check r9400 92 132 132 6513 1238 1718 (by decide +kernel)))
                      (one (check r8800 93 103 103 5562 1653 4815 (by decide +kernel))))))
                (union
                  (union
                    (one (check r8800 94 94 94 4230 851 2461 (by decide +kernel)))
                    (union
                      (one (check r8600 95 89 89 4005 984 8076 (by decide +kernel)))
                      (one (check r5200 96 86 86 3096 349 5646 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5000 97 84 84 2856 341 345 (by decide +kernel)))
                      (one (check r4600 98 164 163 6124 1565 4239 (by decide +kernel))))
                    (union
                      (one (check r4400 99 82 82 2214 87 149 (by decide +kernel)))
                      (one (check r4200 100 82 82 2050 87 242 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r2600 101 84 84 1932 89 675 (by decide +kernel)))
                    (union
                      (one (check r2000 102 102 102 2142 107 1174 (by decide +kernel)))
                      (one (check r1400 103 91 91 2002 369 7567 (by decide +kernel)))))
                  (union
                    (one (check r1400 104 80 80 1360 85 675 (by decide +kernel)))
                    (union
                      (one (check r600 105 80 80 1200 85 165 (by decide +kernel)))
                      (one (check r600 106 80 80 1040 85 487 (by decide +kernel))))))
                (union
                  (union
                    (one (check r200 107 80 80 880 85 257 (by decide +kernel)))
                    (union
                      (one (check r200 108 80 80 720 85 599 (by decide +kernel)))
                      (one (check r0 109 80 80 560 85 404 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r0 110 80 80 400 85 108 (by decide +kernel)))
                      (one (check r0 111 80 80 240 85 270 (by decide +kernel))))
                    (union
                      (one (check r0 112 80 80 160 165 493 (by decide +kernel)))
                      (one (check r0 113 80 80 80 245 73 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r0 114 80 80 80 405 150 (by decide +kernel)))
                    (union
                      (one (check r0 115 80 80 80 565 149 (by decide +kernel)))
                      (one (check r200 116 80 80 80 725 16 (by decide +kernel)))))
                  (union
                    (one (check r200 117 80 80 80 885 351 (by decide +kernel)))
                    (union
                      (one (check r200 118 80 80 80 1045 130 (by decide +kernel)))
                      (one (check r1000 119 80 80 80 1205 144 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1000 120 80 80 80 1365 243 (by decide +kernel)))
                    (union
                      (one (check r1400 121 80 80 80 1525 139 (by decide +kernel)))
                      (one (check r1600 122 80 80 80 1685 695 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r3000 123 80 80 80 1845 64 (by decide +kernel)))
                      (one (check r3000 124 87 87 87 2180 848 (by decide +kernel))))
                    (union
                      (one (check r4400 125 80 80 400 2485 481 (by decide +kernel)))
                      (one (check r4400 126 80 80 80 2325 147 (by decide +kernel))))))))))
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r5000 127 82 82 738 3203 1258 (by decide +kernel)))
                    (union
                      (one ((
                      have g128_1 : Good 165 166 5754 b128_1 78983 39008 1 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g128_0 : Good 165 166 11514 (duo 166 66495 71812 s8400.bits) (addr 166 66495 s8400.pos) (addr 166 71812 s8400.pos) s8400.dir s8400.dir :=
                        link 960 _ _ _ _ _ g128_1 (by decide +kernel)
                      certify r8400 128 165 166 66495 71812 11514 (by decide +kernel) g128_0)))
                      (one (check r9200 129 113 113 1043 4890 1464 (by decide +kernel)))))
                  (union
                    (one (check r9400 130 163 162 21929 27766 5212 (by decide +kernel)))
                    (union
                      (one (check r9400 136 136 136 6983 1278 1804 (by decide +kernel)))
                      (one (check r8600 139 91 91 4459 1190 5230 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7000 140 86 86 3268 351 739 (by decide +kernel)))
                    (union
                      (one (check r5200 141 86 86 3096 351 139 (by decide +kernel)))
                      (one (check r5000 143 85 85 2720 347 170 (by decide +kernel)))))
                  (union
                    (one (check r4400 144 84 84 2268 91 191 (by decide +kernel)))
                    (union
                      (one (check r4200 145 84 84 2352 343 4898 (by decide +kernel)))
                      (one (check r2600 146 80 80 1840 87 632 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r1600 147 80 80 1680 87 768 (by decide +kernel)))
                    (union
                      (one (check r1600 148 139 140 13633 11120 2613 (by decide +kernel)))
                      (one (check r1400 149 90 90 1800 367 3525 (by decide +kernel)))))
                  (union
                    (one (check r1400 150 80 80 1200 87 138 (by decide +kernel)))
                    (union
                      (one (check r200 151 80 80 1040 87 123 (by decide +kernel)))
                      (one (check r200 152 80 80 880 87 138 (by decide +kernel))))))
                (union
                  (union
                    (one (check r200 153 80 80 720 87 606 (by decide +kernel)))
                    (union
                      (one (check r200 154 80 80 560 87 284 (by decide +kernel)))
                      (one (check r0 155 80 80 400 87 86 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r0 156 83 83 249 90 842 (by decide +kernel)))
                      (one (check r0 157 80 80 80 87 101 (by decide +kernel))))
                    (union
                      (one (check r0 158 80 80 80 247 766 (by decide +kernel)))
                      (one (check r0 159 80 80 80 407 111 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r200 160 80 80 80 567 14 (by decide +kernel)))
                    (union
                      (one (check r200 161 80 80 80 727 606 (by decide +kernel)))
                      (one (check r200 162 80 80 80 887 62 (by decide +kernel)))))
                  (union
                    (one (check r400 163 80 80 80 1047 128 (by decide +kernel)))
                    (union
                      (one (check r400 164 80 80 80 1207 678 (by decide +kernel)))
                      (one (check r1200 165 80 80 80 1367 94 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1200 166 80 80 80 1527 219 (by decide +kernel)))
                    (union
                      (one (check r2400 167 80 80 80 1687 522 (by decide +kernel)))
                      (one (check r3000 168 89 89 89 2054 1084 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r4200 169 159 160 21942 25789 5680 (by decide +kernel)))
                      (one (check r4400 170 81 81 81 2194 181 (by decide +kernel))))
                    (union
                      (one (check r4400 171 163 164 15159 19758 7117 (by decide +kernel)))
                      (one (check r5000 172 84 84 840 3367 3815 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r9200 173 93 93 840 3823 1004 (by decide +kernel)))
                    (union
                      (one (check r9200 183 100 100 4709 918 919 (by decide +kernel)))
                      (one (check r8600 184 104 104 4680 945 4219 (by decide +kernel)))))
                  (union
                    (one (check r7000 185 94 94 3854 667 4069 (by decide +kernel)))
                    (union
                      (one (check r5200 186 106 106 5406 2023 2409 (by decide +kernel)))
                      (one (check r5200 187 88 88 2992 361 490 (by decide +kernel))))))
                (union
                  (union
                    (one (check r4400 188 168 168 6216 1521 3980 (by decide +kernel)))
                    (union
                      (one (check r4400 189 88 88 2640 361 1361 (by decide +kernel)))
                      (one (check r4200 190 86 86 2150 95 244 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r2600 191 85 85 1955 94 458 (by decide +kernel)))
                      (one (check r2000 192 106 106 2226 115 3975 (by decide +kernel))))
                    (union
                      (one (check r1600 194 81 81 1377 90 263 (by decide +kernel)))
                      (one (check r600 195 81 81 1215 90 157 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r600 196 81 81 1053 90 378 (by decide +kernel)))
                    (union
                      (one (check r200 197 81 81 891 90 498 (by decide +kernel)))
                      (one (check r200 198 81 81 729 90 96 (by decide +kernel)))))
                  (union
                    (one (check r200 199 81 81 567 90 1032 (by decide +kernel)))
                    (union
                      (one (check r200 201 81 81 243 90 52 (by decide +kernel)))
                      (one (check r200 202 81 81 81 90 124 (by decide +kernel))))))
                (union
                  (union
                    (one (check r200 204 81 81 81 414 753 (by decide +kernel)))
                    (union
                      (one (check r200 205 143 144 715 1588 7059 (by decide +kernel)))
                      (one (check r200 206 81 81 81 738 62 (by decide +kernel)))))
                  (union
                    (one (check r400 207 81 81 81 900 855 (by decide +kernel)))
                    (union
                      (one (check r400 208 81 81 324 1305 3455 (by decide +kernel)))
                      (one (check r1000 209 81 81 81 1224 579 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r1000 210 81 81 81 1386 2254 (by decide +kernel)))
                    (union
                      (one (check r1400 211 81 81 81 1548 222 (by decide +kernel)))
                      (one (check r3000 213 88 88 352 2297 5023 (by decide +kernel)))))
                  (union
                    (one (check r4200 214 83 83 83 2084 256 (by decide +kernel)))
                    (union
                      (one (check r4400 215 144 144 1296 5049 3762 (by decide +kernel)))
                      (one (check r4400 216 147 146 15069 19166 5645 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7000 217 88 88 352 3001 738 (by decide +kernel)))
                    (union
                      (one (check r9200 218 106 106 969 4370 1281 (by decide +kernel)))
                      (one (check r9200 226 138 138 7083 1298 1811 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r9200 227 183 182 18173 10904 3412 (by decide +kernel)))
                      (one (check r8800 228 111 111 5217 1010 2943 (by decide +kernel))))
                    (union
                      (one (check r8600 229 97 97 4369 888 8733 (by decide +kernel)))
                      (one (check r7000 230 151 152 6214 1057 6463 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r5200 231 100 100 3900 711 753 (by decide +kernel)))
                    (union
                      (one (check r5200 232 90 90 3060 371 429 (by decide +kernel)))
                      (one (check r4400 233 170 169 6346 1625 8435 (by decide +kernel)))))
                  (union
                    (one (check r4400 234 90 90 2700 371 935 (by decide +kernel)))
                    (union
                      (one (check r4400 235 88 88 2200 99 388 (by decide +kernel)))
                      (one (check r2600 236 83 83 1909 94 699 (by decide +kernel))))))
                (union
                  (union
                    (one (check r2000 237 93 93 1953 104 1086 (by decide +kernel)))
                    (union
                      (one (check r1800 238 93 93 1767 104 4971 (by decide +kernel)))
                      (one (check r1600 239 87 87 1740 359 2803 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r1400 240 83 83 1245 94 131 (by decide +kernel)))
                      (one (check r600 241 84 84 1092 95 1807 (by decide +kernel))))
                    (union
                      (one (check r600 242 83 83 913 94 99 (by decide +kernel)))
                      (one (check r200 243 83 83 747 94 138 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r200 244 83 83 581 94 524 (by decide +kernel)))
                    (union
                      (one (check r400 245 83 83 415 94 675 (by decide +kernel)))
                      (one (check r400 246 83 83 249 94 233 (by decide +kernel)))))
                  (union
                    (one (check r200 247 83 83 83 94 45 (by decide +kernel)))
                    (union
                      (one (check r400 248 97 97 111 316 4682 (by decide +kernel)))
                      (one (check r400 249 93 93 652 1035 4762 (by decide +kernel))))))
                (union
                  (union
                    (one (check r400 250 83 83 83 592 77 (by decide +kernel)))
                    (union
                      (one (check r400 251 83 83 83 758 372 (by decide +kernel)))
                      (one (check r400 252 83 83 83 924 493 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r800 253 83 83 83 1090 244 (by decide +kernel)))
                      (one (check r1000 254 83 83 332 1505 1288 (by decide +kernel))))
                    (union
                      (one (check r1000 255 83 83 83 1422 3054 (by decide +kernel)))
                      (one (check r1400 256 84 84 84 1607 645 (by decide +kernel)))))))))))
      (union
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r2600 257 180 179 288 3879 7992 (by decide +kernel)))
                    (union
                      (one (check r3000 258 83 83 83 1920 155 (by decide +kernel)))
                      (one (check r4200 259 85 85 340 2391 587 (by decide +kernel)))))
                  (union
                    (one (check r4400 260 85 85 85 2306 184 (by decide +kernel)))
                    (union
                      (one (check r5000 261 90 90 360 2891 2356 (by decide +kernel)))
                      (one (check r5000 262 86 86 344 2935 247 (by decide +kernel))))))
                (union
                  (union
                    (one (check r9400 263 93 93 837 3824 767 (by decide +kernel)))
                    (union
                      (one ((
                      have g264_2 : Good 155 154 5040 b264_2 22352 65193 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g264_1 : Good 155 154 10320 b264_1 53046 63365 1 1 :=
                        link 880 _ _ _ _ _ g264_2 (by decide +kernel)
                      have g264_0 : Good 155 154 15360 (duo 154 60994 66241 s9400.bits) (addr 154 60994 s9400.pos) (addr 154 66241 s9400.pos) s9400.dir s9400.dir :=
                        link 840 _ _ _ _ _ g264_1 (by decide +kernel)
                      certify r9400 264 155 154 60994 66241 15360 (by decide +kernel) g264_0)))
                      (one (check r9200 271 138 138 7081 1298 1778 (by decide +kernel)))))
                  (union
                    (one (check r8800 272 102 102 4998 931 1031 (by decide +kernel)))
                    (union
                      (one (check r8800 273 96 96 4512 877 1610 (by decide +kernel)))
                      (one ((
                      have g274_5 : Good 201 200 3753 b274_5 15142 13985 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g274_4 : Good 201 200 7353 b274_4 7964 126185 1 0 :=
                        link 600 _ _ _ _ _ g274_5 (by decide +kernel)
                      have g274_3 : Good 201 200 10953 b274_3 133820 108501 1 1 :=
                        link 600 _ _ _ _ _ g274_4 (by decide +kernel)
                      have g274_2 : Good 201 200 15033 b274_2 107696 5195 0 0 :=
                        link 680 _ _ _ _ _ g274_3 (by decide +kernel)
                      have g274_1 : Good 201 200 20313 b274_1 66292 19559 0 0 :=
                        link 880 _ _ _ _ _ g274_2 (by decide +kernel)
                      have g274_0 : Good 201 200 30873 (duo 200 10106 2919 s8600.bits) (addr 200 10106 s8600.pos) (addr 200 2919 s8600.pos) s8600.dir s8600.dir :=
                        link 1760 _ _ _ _ _ g274_1 (by decide +kernel)
                      certify r8600 274 201 200 10106 2919 30873 (by decide +kernel) g274_0)))))))
              (union
                (union
                  (union
                    (one (check r5200 276 94 94 3666 671 273 (by decide +kernel)))
                    (union
                      (one (check r5000 277 101 101 4040 1023 5287 (by decide +kernel)))
                      (one (check r4400 279 170 169 7196 2815 10959 (by decide +kernel)))))
                  (union
                    (one (check r4400 280 168 167 5600 1605 6523 (by decide +kernel)))
                    (union
                      (one (check r2600 281 89 89 2047 102 2848 (by decide +kernel)))
                      (one (check r2000 282 95 95 1995 108 2693 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1600 284 85 85 1700 353 2573 (by decide +kernel)))
                    (union
                      (one (check r1600 285 85 85 1275 98 425 (by decide +kernel)))
                      (one (check r1400 286 88 88 1147 104 1124 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r600 287 85 85 935 98 429 (by decide +kernel)))
                      (one (check r600 288 85 85 765 98 164 (by decide +kernel))))
                    (union
                      (one (check r600 289 85 85 595 98 526 (by decide +kernel)))
                      (one (check r400 290 85 85 425 98 229 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r400 291 85 85 255 98 469 (by decide +kernel)))
                    (union
                      (one (check r400 292 85 85 85 98 477 (by decide +kernel)))
                      (one (check r400 293 85 85 85 268 210 (by decide +kernel)))))
                  (union
                    (one (check r400 294 85 85 85 438 339 (by decide +kernel)))
                    (union
                      (one (check r400 295 85 85 85 608 148 (by decide +kernel)))
                      (one (check r800 296 85 85 85 778 125 (by decide +kernel))))))
                (union
                  (union
                    (one (check r800 297 85 85 85 948 479 (by decide +kernel)))
                    (union
                      (one (check r800 298 85 85 85 1118 630 (by decide +kernel)))
                      (one (check r1000 299 85 85 85 1288 664 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r1200 300 85 85 85 1458 359 (by decide +kernel)))
                      (one (check r1200 301 92 92 92 1761 698 (by decide +kernel))))
                    (union
                      (one (check r2200 302 85 85 85 1798 434 (by decide +kernel)))
                      (one (check r3000 303 121 121 864 3539 11053 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r4000 304 87 87 87 2188 171 (by decide +kernel)))
                    (union
                      (one (check r4400 305 88 88 352 2653 1724 (by decide +kernel)))
                      (one (check r5000 306 92 92 368 2957 2132 (by decide +kernel)))))
                  (union
                    (one (check r9200 308 131 131 1346 5551 1915 (by decide +kernel)))
                    (union
                      (one (check r8800 317 187 186 23431 16006 4288 (by decide +kernel)))
                      (one (check r8600 318 193 192 9513 2232 7757 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7000 319 94 94 3760 391 2410 (by decide +kernel)))
                    (union
                      (one (check r7000 320 101 101 4444 1025 12141 (by decide +kernel)))
                      (one (check r5200 321 96 96 3744 687 274 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5200 322 94 94 3196 391 2847 (by decide +kernel)))
                      (one ((
                      have g323_1 : Good 174 173 4217 b323_1 43981 10174 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g323_0 : Good 174 173 11657 (duo 173 6494 1665 s4400.bits) (addr 173 6494 s4400.pos) (addr 173 1665 s4400.pos) s4400.dir s4400.dir :=
                        link 1240 _ _ _ _ _ g323_1 (by decide +kernel)
                      certify r4400 323 174 173 6494 1665 11657 (by decide +kernel) g323_0))))
                    (union
                      (one (check r4400 324 172 171 6076 1645 6480 (by decide +kernel)))
                      (one (check r4400 325 97 97 4559 2246 6714 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r2000 327 87 87 1827 102 219 (by decide +kernel)))
                    (union
                      (one (check r2000 328 94 94 2068 391 3307 (by decide +kernel)))
                      (one (check r1800 329 87 87 1479 102 2466 (by decide +kernel)))))
                  (union
                    (one (check r1600 330 157 156 3196 1027 6771 (by decide +kernel)))
                    (union
                      (one (check r1600 331 87 87 1131 102 268 (by decide +kernel)))
                      (one (check r800 332 87 87 957 102 78 (by decide +kernel))))))
                (union
                  (union
                    (one (check r800 333 87 87 783 102 103 (by decide +kernel)))
                    (union
                      (one (check r600 334 87 87 609 102 559 (by decide +kernel)))
                      (one (check r600 335 87 87 435 102 262 (by decide +kernel)))))
                  (union
                    (one (check r600 336 87 87 261 102 237 (by decide +kernel)))
                    (union
                      (one (check r600 337 87 87 87 102 207 (by decide +kernel)))
                      (one (check r800 338 87 87 87 276 239 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r800 339 87 87 87 450 257 (by decide +kernel)))
                    (union
                      (one (check r800 340 87 87 87 624 217 (by decide +kernel)))
                      (one (check r800 341 87 87 87 798 571 (by decide +kernel)))))
                  (union
                    (one (check r800 342 87 87 87 972 239 (by decide +kernel)))
                    (union
                      (one (check r1000 343 93 93 93 1224 2258 (by decide +kernel)))
                      (one (check r1200 344 87 87 87 1320 468 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1200 345 88 88 88 1511 1799 (by decide +kernel)))
                    (union
                      (one (check r1400 346 87 87 87 1668 625 (by decide +kernel)))
                      (one (check r2400 347 87 87 87 1842 321 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r3000 348 91 91 1001 3018 4125 (by decide +kernel)))
                      (one (check r4200 349 149 149 1393 4984 5710 (by decide +kernel))))
                    (union
                      (one (check r4400 350 90 90 360 2715 483 (by decide +kernel)))
                      (one (check r9200 352 147 146 5657 10052 3103 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r9400 361 167 167 9921 2924 2410 (by decide +kernel)))
                    (union
                      (one (check r8600 363 106 106 4982 971 9947 (by decide +kernel)))
                      (one (check r5200 366 96 96 3456 401 152 (by decide +kernel)))))
                  (union
                    (one (check r5000 367 105 105 4200 1067 6651 (by decide +kernel)))
                    (union
                      (one (check r5000 368 173 172 5765 966 4008 (by decide +kernel)))
                      (one (check r4400 369 174 173 6146 1665 7036 (by decide +kernel))))))
                (union
                  (union
                    (one (check r3600 370 92 92 2300 109 1571 (by decide +kernel)))
                    (union
                      (one ((
                      have g371_1 : Good 151 152 5404 b371_1 9019 51598 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g371_0 : Good 151 152 15004 (duo 152 3931 604 s3600.bits) (addr 152 3931 s3600.pos) (addr 152 604 s3600.pos) s3600.dir s3600.dir :=
                        link 1600 _ _ _ _ _ g371_1 (by decide +kernel)
                      certify r3600 371 151 152 3931 604 15004 (by decide +kernel) g371_0)))
                      (one (check r2000 372 97 97 2037 114 1381 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r1800 373 163 162 25973 23074 10118 (by decide +kernel)))
                      (one (check r1800 374 92 92 1564 109 1087 (by decide +kernel))))
                    (union
                      (one (check r1800 375 100 100 1500 117 2214 (by decide +kernel)))
                      (one (check r1600 376 89 89 1157 106 3558 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r1600 377 89 89 1068 195 792 (by decide +kernel)))
                    (union
                      (one (check r800 378 89 89 801 106 72 (by decide +kernel)))
                      (one (check r800 379 89 89 623 106 100 (by decide +kernel)))))
                  (union
                    (one (check r800 380 92 92 644 293 1350 (by decide +kernel)))
                    (union
                      (one (check r800 381 89 89 267 106 97 (by decide +kernel)))
                      (one (check r800 382 89 89 89 106 119 (by decide +kernel))))))
                (union
                  (union
                    (one (check r800 383 89 89 89 284 350 (by decide +kernel)))
                    (union
                      (one (check r1000 384 89 89 89 462 525 (by decide +kernel)))
                      (one (check r1200 385 89 89 89 640 217 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r1200 386 89 89 89 818 201 (by decide +kernel)))
                      (one (check r1200 387 92 92 92 1029 1066 (by decide +kernel))))
                    (union
                      (one (check r1200 388 89 89 89 1174 307 (by decide +kernel)))
                      (one (check r1200 389 89 89 89 1352 208 (by decide +kernel))))))))))
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r1400 390 89 89 89 1530 113 (by decide +kernel)))
                    (union
                      (one (check r1400 391 99 99 99 1898 1627 (by decide +kernel)))
                      (one (check r3000 392 89 89 89 1886 64 (by decide +kernel)))))
                  (union
                    (one (check r3800 394 91 91 91 2292 681 (by decide +kernel)))
                    (union
                      (one (check r4800 395 96 96 384 2897 2908 (by decide +kernel)))
                      (one (check r8400 396 114 114 1044 4253 3410 (by decide +kernel))))))
                (union
                  (union
                    (one (check r8400 397 96 96 864 3761 4483 (by decide +kernel)))
                    (union
                      (one (check r9400 398 112 112 1021 4622 910 (by decide +kernel)))
                      (one (check r8600 408 122 122 6466 1849 6654 (by decide +kernel)))))
                  (union
                    (one (check r7200 409 98 98 3920 411 1723 (by decide +kernel)))
                    (union
                      (one (check r5200 411 100 100 3900 719 274 (by decide +kernel)))
                      (one (check r5000 412 100 100 4000 1019 2761 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r4600 413 178 177 6642 1705 8934 (by decide +kernel)))
                    (union
                      (one (check r4400 414 98 98 2940 411 927 (by decide +kernel)))
                      (one (check r4400 415 98 98 2744 411 978 (by decide +kernel)))))
                  (union
                    (one (check r3600 416 94 94 2162 113 287 (by decide +kernel)))
                    (union
                      (one (check r2000 417 91 91 2730 929 1558 (by decide +kernel)))
                      (one (check r1800 419 91 91 1547 110 1265 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1800 420 104 104 1560 123 811 (by decide +kernel)))
                    (union
                      (one (check r1800 421 91 91 1183 110 1212 (by decide +kernel)))
                      (one (check r1600 423 91 91 819 110 1364 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r800 424 91 91 637 110 129 (by decide +kernel)))
                      (one ((
                      have g425_1 : Good 222 223 6278 b425_1 60536 17487 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g425_0 : Good 222 223 12758 (duo 223 54469 53596 s800.bits) (addr 223 54469 s800.pos) (addr 223 53596 s800.pos) s800.dir s800.dir :=
                        link 1080 _ _ _ _ _ g425_1 (by decide +kernel)
                      certify r800 425 222 223 54469 53596 12758 (by decide +kernel) g425_0))))
                    (union
                      (one (check r800 426 145 146 34075 33802 7871 (by decide +kernel)))
                      (one (check r1200 427 106 106 106 125 1435 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r1000 428 91 91 91 292 40 (by decide +kernel)))
                    (union
                      (one (check r1200 429 91 91 91 474 176 (by decide +kernel)))
                      (one (check r1200 431 91 91 91 838 533 (by decide +kernel)))))
                  (union
                    (one (check r1200 432 91 91 91 1020 490 (by decide +kernel)))
                    (union
                      (one (check r1200 433 97 97 97 1280 1692 (by decide +kernel)))
                      (one (check r1400 434 95 95 950 2299 5927 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1400 435 94 94 94 1617 1027 (by decide +kernel)))
                    (union
                      (one (check r2200 436 94 94 94 1805 365 (by decide +kernel)))
                      (one (check r2200 437 91 91 91 1930 312 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r3800 438 100 100 100 2319 1969 (by decide +kernel)))
                      (one (check r4000 439 93 93 372 2623 5153 (by decide +kernel))))
                    (union
                      (one (check r7800 440 98 98 392 2959 837 (by decide +kernel)))
                      (one (check r8200 441 106 106 956 3943 2910 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r9400 442 165 165 1549 6518 2435 (by decide +kernel)))
                    (union
                      (one (check r10800 443 124 124 1759 5746 899 (by decide +kernel)))
                      (one (check r11000 444 116 116 1059 5022 162 (by decide +kernel)))))
                  (union
                    (one (check r8800 452 110 110 5610 1231 10446 (by decide +kernel)))
                    (union
                      (one (check r8600 453 122 122 6466 1851 6637 (by decide +kernel)))
                      (one (check r7200 454 100 100 4000 421 648 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7200 455 161 161 8211 2758 10787 (by decide +kernel)))
                    (union
                      (one (check r5000 457 99 99 3366 417 216 (by decide +kernel)))
                      (one (check r5000 458 100 100 4100 1321 1807 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r4600 459 178 177 6286 1705 8739 (by decide +kernel)))
                      (one (check r4400 460 98 98 2450 119 230 (by decide +kernel))))
                    (union
                      (one (check r3600 461 98 98 2254 119 655 (by decide +kernel)))
                      (one (check r3600 462 98 98 2058 119 596 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r2000 463 97 97 1843 118 1988 (by decide +kernel)))
                    (union
                      (one (check r2000 464 93 93 1581 114 149 (by decide +kernel)))
                      (one (check r1800 465 93 93 1395 114 1499 (by decide +kernel)))))
                  (union
                    (one (check r1800 466 93 93 1209 114 859 (by decide +kernel)))
                    (union
                      (one (check r1800 467 96 96 1056 117 1179 (by decide +kernel)))
                      (one (check r1800 468 103 103 927 124 1466 (by decide +kernel))))))
                (union
                  (union
                    (one (check r1800 469 155 154 2381 1478 9048 (by decide +kernel)))
                    (union
                      (one (check r1600 470 93 93 465 114 296 (by decide +kernel)))
                      (one (check r1200 471 93 93 279 114 670 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r1200 472 93 93 93 114 68 (by decide +kernel)))
                      (one (check r1200 473 93 93 93 300 353 (by decide +kernel))))
                    (union
                      (one (check r1200 474 93 93 93 486 171 (by decide +kernel)))
                      (one (check r1400 475 98 98 98 707 1951 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r1400 476 93 93 93 858 94 (by decide +kernel)))
                    (union
                      (one (check r1400 477 93 93 93 1044 1265 (by decide +kernel)))
                      (one (check r1400 478 93 93 93 1230 145 (by decide +kernel)))))
                  (union
                    (one (check r1400 479 93 93 279 1602 1608 (by decide +kernel)))
                    (union
                      (one (check r2200 481 93 93 93 1788 547 (by decide +kernel)))
                      (one (check r3000 482 93 93 93 1974 147 (by decide +kernel))))))
                (union
                  (union
                    (one (check r3000 483 93 93 93 2160 976 (by decide +kernel)))
                    (union
                      (one (check r8200 485 103 103 927 3626 5689 (by decide +kernel)))
                      (one (check r9200 486 112 112 1008 4165 4877 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10600 487 117 117 1067 4598 411 (by decide +kernel)))
                      (one (check r10600 488 126 126 2165 6218 570 (by decide +kernel))))
                    (union
                      (one (check r10800 489 121 121 1228 5363 352 (by decide +kernel)))
                      (one (check r11000 490 122 122 1361 5774 238 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r8800 497 105 105 5145 968 1361 (by decide +kernel)))
                    (union
                      (one (check r7200 499 102 102 4080 431 967 (by decide +kernel)))
                      (one (check r5200 501 102 102 3672 431 164 (by decide +kernel)))))
                  (union
                    (one (check r4600 504 105 105 3675 968 790 (by decide +kernel)))
                    (union
                      (one (check r4400 506 104 104 4264 1999 4956 (by decide +kernel)))
                      (one (check r3600 507 115 115 3680 1403 12998 (by decide +kernel))))))
                (union
                  (union
                    (one (check r3600 508 97 97 1843 120 313 (by decide +kernel)))
                    (union
                      (one (check r2000 509 95 95 1615 118 360 (by decide +kernel)))
                      (one (check r3600 510 103 103 2266 847 3856 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r2000 511 95 95 1235 118 515 (by decide +kernel)))
                      (one (check r2000 512 95 95 1045 118 702 (by decide +kernel))))
                    (union
                      (one (check r1800 513 95 95 855 118 664 (by decide +kernel)))
                      (one (check r1800 514 95 95 665 118 867 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r1800 515 99 99 495 122 4145 (by decide +kernel)))
                    (union
                      (one (check r2000 517 95 95 95 118 222 (by decide +kernel)))
                      (one (check r1200 518 95 95 95 308 256 (by decide +kernel)))))
                  (union
                    (one (check r1400 519 95 95 95 498 111 (by decide +kernel)))
                    (union
                      (one (check r1400 520 95 95 95 688 176 (by decide +kernel)))
                      (one (check r2200 521 98 98 98 905 475 (by decide +kernel))))))
                (union
                  (union
                    (one (check r2200 522 95 95 95 1068 1261 (by decide +kernel)))
                    (union
                      (one (check r2200 523 95 95 95 1258 216 (by decide +kernel)))
                      (one (check r2200 524 105 105 630 2123 7701 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r2200 525 95 95 95 1638 703 (by decide +kernel)))
                      (one (check r3000 526 95 95 95 1828 641 (by decide +kernel))))
                    (union
                      (one (check r3000 527 95 95 95 2018 494 (by decide +kernel)))
                      (one (check r3800 529 97 97 97 2448 1289 (by decide +kernel))))))))))))
    (union
      (union
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r8200 530 102 102 408 3083 138 (by decide +kernel)))
                    (union
                      (one (check r10600 533 114 114 1035 4706 201 (by decide +kernel)))
                      (one (check r10600 534 132 132 2799 7310 668 (by decide +kernel)))))
                  (union
                    (one (check r11000 535 120 120 1095 5438 152 (by decide +kernel)))
                    (union
                      (one (check r11000 536 126 126 1659 6470 296 (by decide +kernel)))
                      (one (check r8800 541 158 158 8102 1491 2184 (by decide +kernel))))))
                (union
                  (union
                    (one ((
                      have g543_1 : Good 210 209 5179 b543_1 58139 6900 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g543_0 : Good 210 209 14299 (duo 209 10766 2849 s8600.bits) (addr 209 10766 s8600.pos) (addr 209 2849 s8600.pos) s8600.dir s8600.dir :=
                        link 1520 _ _ _ _ _ g543_1 (by decide +kernel)
                      certify r8600 543 210 209 10766 2849 14299 (by decide +kernel) g543_0)))
                    (union
                      (one (check r7200 544 107 107 4283 456 2786 (by decide +kernel)))
                      (one ((
                      have g545_1 : Good 149 149 11483 b545_1 4403 5288 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g545_0 : Good 149 149 23243 (duo 149 7152 2111 s7200.bits) (addr 149 7152 s7200.pos) (addr 149 2111 s7200.pos) s7200.dir s7200.dir :=
                        link 1960 _ _ _ _ _ g545_1 (by decide +kernel)
                      certify r7200 545 149 149 7152 2111 23243 (by decide +kernel) g545_0)))))
                  (union
                    (one (check r5600 546 104 104 3744 441 1689 (by decide +kernel)))
                    (union
                      (one (check r5000 549 104 104 3120 441 767 (by decide +kernel)))
                      (one (check r4600 550 102 102 2550 127 281 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r4600 551 104 104 2704 441 1067 (by decide +kernel)))
                    (union
                      (one (check r4600 552 104 104 2496 441 3079 (by decide +kernel)))
                      (one (check r3600 553 102 102 2448 637 1232 (by decide +kernel)))))
                  (union
                    (one (check r3600 554 99 99 1980 421 349 (by decide +kernel)))
                    (union
                      (one (check r2000 557 97 97 1067 122 468 (by decide +kernel)))
                      (one ((
                      have g558_1 : Good 161 160 4323 b558_1 48246 4777 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g558_0 : Good 161 160 11763 (duo 160 4886 3631 s2200.bits) (addr 160 4886 s2200.pos) (addr 160 3631 s2200.pos) s2200.dir s2200.dir :=
                        link 1240 _ _ _ _ _ g558_1 (by decide +kernel)
                      certify r2200 558 161 160 4886 3631 11763 (by decide +kernel) g558_0))))))
                (union
                  (union
                    (one (check r2000 559 97 97 679 122 631 (by decide +kernel)))
                    (union
                      (one (check r2000 560 105 105 525 130 1583 (by decide +kernel)))
                      (one (check r2200 562 97 97 582 607 3621 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r2200 564 97 97 97 510 120 (by decide +kernel)))
                      (one (check r2200 565 159 160 21306 22291 5938 (by decide +kernel))))
                    (union
                      (one (check r2200 566 100 100 2600 3425 1128 (by decide +kernel)))
                      (one (check r2800 567 97 97 97 1092 240 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r2800 568 104 104 107 1380 3162 (by decide +kernel)))
                    (union
                      (one (check r3000 569 97 97 388 1771 812 (by decide +kernel)))
                      (one (check r3000 570 97 97 97 1674 205 (by decide +kernel)))))
                  (union
                    (one (check r3000 571 97 97 97 1868 150 (by decide +kernel)))
                    (union
                      (one (check r3800 573 99 99 99 2302 856 (by decide +kernel)))
                      (one (check r8200 574 104 104 936 3457 1974 (by decide +kernel))))))
                (union
                  (union
                    (one (check r8200 575 104 104 416 3145 126 (by decide +kernel)))
                    (union
                      (one (check r9400 576 108 108 972 4021 1436 (by decide +kernel)))
                      (one (check r10400 577 137 136 4171 8276 1072 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10600 578 137 137 3044 7453 764 (by decide +kernel)))
                      (one (check r10800 579 118 118 1073 5110 152 (by decide +kernel))))
                    (union
                      (one (check r10800 580 136 136 3157 8078 626 (by decide +kernel)))
                      (one (check r11000 581 124 124 1381 6118 230 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r11000 582 142 142 3727 9432 1111 (by decide +kernel)))
                    (union
                      (one (check r8600 588 227 226 13449 4888 8369 (by decide +kernel)))
                      (one (check r7400 589 106 106 4240 451 956 (by decide +kernel)))))
                  (union
                    (one (check r7200 590 189 188 31997 25632 9320 (by decide +kernel)))
                    (union
                      (one ((
                      have g591_1 : Good 202 202 8397 b591_1 10166 8543 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g591_0 : Good 202 202 17277 (duo 202 9090 2653 s7200.bits) (addr 202 9090 s7200.pos) (addr 202 2653 s7200.pos) s7200.dir s7200.dir :=
                        link 1480 _ _ _ _ _ g591_1 (by decide +kernel)
                      certify r7200 591 202 202 9090 2653 17277 (by decide +kernel) g591_0)))
                      (one (check r5200 592 106 106 3604 451 168 (by decide +kernel))))))
                (union
                  (union
                    (one (check r5200 593 106 106 3392 451 2678 (by decide +kernel)))
                    (union
                      (one (check r5000 594 106 106 3180 451 251 (by decide +kernel)))
                      (one (check r5000 595 105 105 2940 447 193 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r4600 596 106 106 2756 451 4527 (by decide +kernel)))
                      (one (check r4600 597 108 108 2592 459 2237 (by decide +kernel))))
                    (union
                      (one (check r4600 598 108 108 2268 351 363 (by decide +kernel)))
                      (one (check r4600 599 107 107 2033 348 366 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r4600 600 113 113 3051 1496 4522 (by decide +kernel)))
                    (union
                      (one (check r3600 601 107 107 2461 1204 1954 (by decide +kernel)))
                      (one (check r3600 602 101 101 1111 128 2186 (by decide +kernel)))))
                  (union
                    (one (check r3600 603 108 108 1728 891 1776 (by decide +kernel)))
                    (union
                      (one (check r3600 604 101 101 808 229 1043 (by decide +kernel)))
                      (one ((
                      have g605_1 : Good 327 327 4998 b605_1 12937 48190 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g605_0 : Good 327 327 10518 (duo 327 28776 27495 s2000.bits) (addr 327 28776 s2000.pos) (addr 327 27495 s2000.pos) s2000.dir s2000.dir :=
                        link 920 _ _ _ _ _ g605_1 (by decide +kernel)
                      certify r2000 605 327 327 28776 27495 10518 (by decide +kernel) g605_0))))))
                (union
                  (union
                    (one (check r2200 606 99 99 297 126 903 (by decide +kernel)))
                    (union
                      (one (check r3600 607 101 101 606 633 1468 (by decide +kernel)))
                      (one (check r2200 608 99 99 99 324 1878 (by decide +kernel)))))
                  (union
                    (one (check r2200 609 99 99 99 522 378 (by decide +kernel)))
                    (union
                      (one (check r2200 610 99 99 99 720 719 (by decide +kernel)))
                      (one (check r3800 611 118 118 4602 5573 2123 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r3800 612 101 101 101 1138 2333 (by decide +kernel)))
                    (union
                      (one (check r3800 613 101 101 101 1340 261 (by decide +kernel)))
                      (one ((
                      have g614_3 : Good 431 430 3862 b614_3 9442 55127 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g614_2 : Good 431 430 8182 b614_2 54256 72921 1 1 :=
                        link 720 _ _ _ _ _ g614_3 (by decide +kernel)
                      have g614_1 : Good 431 430 12502 b614_1 70374 85001 0 0 :=
                        link 720 _ _ _ _ _ g614_2 (by decide +kernel)
                      have g614_0 : Good 431 430 17062 (duo 430 62120 68167 s3800.bits) (addr 430 62120 s3800.pos) (addr 430 68167 s3800.pos) s3800.dir s3800.dir :=
                        link 760 _ _ _ _ _ g614_1 (by decide +kernel)
                      certify r3800 614 431 430 62120 68167 17062 (by decide +kernel) g614_0)))))
                  (union
                    (one (check r3800 615 161 160 217 2804 8317 (by decide +kernel)))
                    (union
                      (one (check r3800 616 101 101 101 1946 292 (by decide +kernel)))
                      (one ((
                      have g617_1 : Good 216 216 6006 b617_1 37179 29450 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g617_0 : Good 216 216 14886 (duo 216 1577 5924 s3800.bits) (addr 216 1577 s3800.pos) (addr 216 5924 s3800.pos) s3800.dir s3800.dir :=
                        link 1480 _ _ _ _ _ g617_1 (by decide +kernel)
                      certify r3800 617 216 216 1577 5924 14886 (by decide +kernel) g617_0))))))
                (union
                  (union
                    (one (check r7800 618 106 106 424 2783 1227 (by decide +kernel)))
                    (union
                      (one (check r7800 619 179 180 716 5063 7889 (by decide +kernel)))
                      (one (check r9400 620 110 110 990 3877 2515 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10600 624 136 136 2883 7534 668 (by decide +kernel)))
                      (one (check r10800 625 122 122 1111 5530 210 (by decide +kernel))))
                    (union
                      (one (check r10800 626 140 140 3531 8878 678 (by decide +kernel)))
                      (one (check r11000 627 128 128 1683 6830 266 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r11000 628 139 139 3088 8953 564 (by decide +kernel)))
                    (union
                      (one (check r9400 631 203 202 27055 18600 4903 (by decide +kernel)))
                      (one (check r8800 632 118 118 5782 1091 3624 (by decide +kernel)))))
                  (union
                    (one (check r8600 633 149 149 7034 1401 1869 (by decide +kernel)))
                    (union
                      (one (check r7600 634 108 108 4320 461 745 (by decide +kernel)))
                      (one (check r7400 635 108 108 4104 461 6991 (by decide +kernel))))))
                (union
                  (union
                    (one (check r6200 637 109 109 4033 792 1245 (by decide +kernel)))
                    (union
                      (one (check r5200 638 108 108 3456 461 1186 (by decide +kernel)))
                      (one (check r5000 641 111 111 3996 1583 3136 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5000 643 108 108 2376 461 684 (by decide +kernel)))
                      (one (check r4600 644 109 109 2071 356 366 (by decide +kernel))))
                    (union
                      (one (check r4600 647 104 104 1872 861 1119 (by decide +kernel)))
                      (one (check r4600 648 116 116 4408 3509 8586 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r3800 649 108 108 1404 785 1171 (by decide +kernel)))
                    (union
                      (one (check r4600 650 105 105 1575 1184 2464 (by decide +kernel)))
                      (one (check r4600 651 108 108 648 461 1145 (by decide +kernel)))))
                  (union
                    (one (check r3800 652 136 136 4098 4127 5252 (by decide +kernel)))
                    (union
                      (one (check r5200 653 110 110 1320 1569 3907 (by decide +kernel)))
                      (one (check r5400 654 108 108 432 893 332 (by decide +kernel))))))
                (union
                  (union
                    (one (check r5400 655 108 108 648 1325 2659 (by decide +kernel)))
                    (union
                      (one (check r3800 656 103 103 103 956 1119 (by decide +kernel)))
                      (one (check r5600 658 108 108 432 1757 274 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5800 659 108 108 756 2297 3138 (by decide +kernel)))
                      (one (check r5800 660 108 108 432 2189 209 (by decide +kernel))))
                    (union
                      (one (check r7800 662 108 108 972 3161 1443 (by decide +kernel)))
                      (one (check r7800 663 108 108 432 2837 823 (by decide +kernel))))))))))
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r9400 664 112 112 1008 3725 1931 (by decide +kernel)))
                    (union
                      (one (check r10200 665 118 118 1069 4166 796 (by decide +kernel)))
                      (one (check r10400 666 122 122 1109 4554 348 (by decide +kernel)))))
                  (union
                    (one (check r10400 667 133 132 4712 8701 1451 (by decide +kernel)))
                    (union
                      (one (check r10600 668 135 134 2624 6941 612 (by decide +kernel)))
                      (one (check r10800 670 139 138 3260 8257 626 (by decide +kernel))))))
                (union
                  (union
                    (one (check r11000 671 126 126 1149 5966 162 (by decide +kernel)))
                    (union
                      (one (check r11000 672 143 142 3928 9637 654 (by decide +kernel)))
                      (one (check r11000 673 134 134 2703 8360 566 (by decide +kernel)))))
                  (union
                    (one (check r11000 674 138 138 2925 9026 464 (by decide +kernel)))
                    (union
                      (one (check r8600 679 113 113 5085 1048 1018 (by decide +kernel)))
                      (one (check r7600 680 113 113 4859 1048 1066 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r5600 685 110 110 3080 471 1097 (by decide +kernel)))
                    (union
                      (one (check r5200 687 110 110 2640 471 398 (by decide +kernel)))
                      (one ((
                      have g689_1 : Good 321 320 5671 b689_1 40607 32984 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g689_0 : Good 321 320 13351 (duo 320 21067 15978 s5000.bits) (addr 320 21067 s5000.pos) (addr 320 15978 s5000.pos) s5000.dir s5000.dir :=
                        link 1280 _ _ _ _ _ g689_1 (by decide +kernel)
                      certify r5000 689 321 320 21067 15978 13351 (by decide +kernel) g689_0)))))
                  (union
                    (one (check r5200 690 110 110 1980 471 449 (by decide +kernel)))
                    (union
                      (one (check r5000 691 110 110 1760 471 399 (by decide +kernel)))
                      (one (check r5200 692 110 110 1540 471 965 (by decide +kernel))))))
                (union
                  (union
                    (one (check r5200 693 110 110 1320 471 263 (by decide +kernel)))
                    (union
                      (one (check r5000 694 110 110 1100 471 501 (by decide +kernel)))
                      (one (check r5200 695 110 110 880 471 263 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5200 696 110 110 880 691 2497 (by decide +kernel)))
                      (one (check r5200 697 110 110 440 471 272 (by decide +kernel))))
                    (union
                      (one (check r5400 698 110 110 440 691 564 (by decide +kernel)))
                      (one (check r5400 699 110 110 440 911 552 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r5600 700 110 110 660 1351 2981 (by decide +kernel)))
                    (union
                      (one (check r5800 701 110 110 440 1351 196 (by decide +kernel)))
                      (one (check r6000 702 110 110 770 1901 4033 (by decide +kernel)))))
                  (union
                    (one (check r5800 703 110 110 770 2121 1506 (by decide +kernel)))
                    (union
                      (one (check r5800 704 110 110 440 2011 711 (by decide +kernel)))
                      (one (check r5800 705 143 142 3345 5648 3514 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7800 706 110 110 440 2451 284 (by decide +kernel)))
                    (union
                      (one (check r7800 707 110 110 440 2671 197 (by decide +kernel)))
                      (one (check r7800 708 181 182 1629 5664 9748 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10200 709 121 121 1097 4032 533 (by decide +kernel)))
                      (one (check r10400 710 118 118 1067 4166 218 (by decide +kernel))))
                    (union
                      (one (check r10400 711 124 124 1127 4630 353 (by decide +kernel)))
                      (one (check r10400 712 126 126 1147 4958 426 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r10600 713 133 132 3648 7903 978 (by decide +kernel)))
                    (union
                      (one (check r10600 714 135 134 2894 7481 690 (by decide +kernel)))
                      (one (check r10800 715 137 136 6500 11427 1250 (by decide +kernel)))))
                  (union
                    (one (check r10800 716 139 138 3538 8813 678 (by decide +kernel)))
                    (union
                      (one (check r11000 717 132 132 1471 6782 238 (by decide +kernel)))
                      (one (check r11000 718 143 142 4214 10209 712 (by decide +kernel))))))
                (union
                  (union
                    (one (check r11000 719 138 138 2371 8474 397 (by decide +kernel)))
                    (union
                      (one (check r8800 723 115 115 5405 1068 1136 (by decide +kernel)))
                      (one (check r8600 725 136 136 11853 7262 4456 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r7600 726 127 127 5207 1176 6402 (by decide +kernel)))
                      (one (check r6400 727 171 171 5814 717 6829 (by decide +kernel))))
                    (union
                      (one (check r6000 728 118 118 3782 511 6135 (by decide +kernel)))
                      (one (check r6000 729 112 112 3360 481 700 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r5600 730 112 112 3136 481 4286 (by decide +kernel)))
                    (union
                      (one (check r5600 731 112 112 2912 481 2380 (by decide +kernel)))
                      (one (check r5600 733 184 183 5024 1763 12138 (by decide +kernel)))))
                  (union
                    (one ((
                      have g736_1 : Good 173 172 4572 b736_1 30048 51431 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g736_0 : Good 173 172 9372 (duo 172 46766 44735 s5200.bits) (addr 172 46766 s5200.pos) (addr 172 44735 s5200.pos) s5200.dir s5200.dir :=
                        link 800 _ _ _ _ _ g736_1 (by decide +kernel)
                      certify r5200 736 173 172 46766 44735 9372 (by decide +kernel) g736_0)))
                    (union
                      (one ((
                      have g738_1 : Good 169 168 7654 b738_1 16840 50969 1 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g738_0 : Good 169 168 15334 (duo 168 50418 49107 s5400.bits) (addr 168 50418 s5400.pos) (addr 168 49107 s5400.pos) s5400.dir s5400.dir :=
                        link 1280 _ _ _ _ _ g738_1 (by decide +kernel)
                      certify r5400 738 169 168 50418 49107 15334 (by decide +kernel) g738_0)))
                      (one (check r5600 739 112 112 1120 481 421 (by decide +kernel))))))
                (union
                  (union
                    (one ((
                      have g740_2 : Good 165 164 5244 b740_2 35091 87524 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g740_1 : Good 165 164 10284 b740_1 67757 88174 0 1 :=
                        link 840 _ _ _ _ _ g740_2 (by decide +kernel)
                      have g740_0 : Good 165 164 15564 (duo 164 85031 84408 s5400.bits) (addr 164 85031 s5400.pos) (addr 164 84408 s5400.pos) s5400.dir s5400.dir :=
                        link 880 _ _ _ _ _ g740_1 (by decide +kernel)
                      certify r5400 740 165 164 85031 84408 15564 (by decide +kernel) g740_0)))
                    (union
                      (one (check r5800 741 112 112 672 481 757 (by decide +kernel)))
                      (one (check r5800 742 112 112 448 481 292 (by decide +kernel)))))
                  (union
                    (one (check r5800 744 112 112 448 929 859 (by decide +kernel)))
                    (union
                      (one (check r6800 745 112 112 448 1153 282 (by decide +kernel)))
                      (one (check r6800 746 114 114 1254 2199 7668 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r7600 747 112 112 448 1601 331 (by decide +kernel)))
                    (union
                      (one (check r7800 750 137 137 7423 9648 6314 (by decide +kernel)))
                      (one (check r7800 751 112 112 448 2497 187 (by decide +kernel)))))
                  (union
                    (one (check r7800 752 181 182 724 4397 7718 (by decide +kernel)))
                    (union
                      (one (check r10200 754 118 118 1065 3930 250 (by decide +kernel)))
                      (one (check r10200 755 131 131 1195 4634 655 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10400 756 122 122 1105 4554 254 (by decide +kernel)))
                    (union
                      (one (check r10400 757 128 128 1165 5038 404 (by decide +kernel)))
                      (one (check r10600 758 130 130 1185 5378 362 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10600 759 133 132 3914 8435 1032 (by decide +kernel)))
                      (one (check r10800 760 135 134 3164 8021 626 (by decide +kernel))))
                    (union
                      (one (check r10800 761 137 136 6774 11975 1326 (by decide +kernel)))
                      (one (check r11000 762 139 138 3816 9369 654 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r11000 763 136 136 1789 7534 296 (by decide +kernel)))
                    (union
                      (one (check r11000 764 143 142 6073 12354 1527 (by decide +kernel)))
                      (one (check r9600 766 120 120 6123 1118 522 (by decide +kernel)))))
                  (union
                    (one (check r9400 767 207 206 34625 26420 5097 (by decide +kernel)))
                    (union
                      (one (check r8600 770 124 124 5332 1151 1115 (by decide +kernel)))
                      (one (check r8600 771 117 117 4797 1088 577 (by decide +kernel))))))
                (union
                  (union
                    (one (check r6400 772 114 114 3876 491 405 (by decide +kernel)))
                    (union
                      (one ((
                      have g774_2 : Good 281 282 4286 b774_2 85274 21727 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g774_1 : Good 281 282 11246 b774_1 18944 7089 0 0 :=
                        link 1160 _ _ _ _ _ g774_2 (by decide +kernel)
                      have g774_0 : Good 281 282 21566 (duo 282 8430 1133 s6000.bits) (addr 282 8430 s6000.pos) (addr 282 1133 s6000.pos) s6000.dir s6000.dir :=
                        link 1720 _ _ _ _ _ g774_1 (by decide +kernel)
                      certify r6000 774 281 282 8430 1133 21566 (by decide +kernel) g774_0)))
                      (one (check r6000 775 139 140 3892 567 10775 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r5600 776 114 114 2964 491 309 (by decide +kernel)))
                      (one (check r6000 777 114 114 2736 491 364 (by decide +kernel))))
                    (union
                      (one (check r5600 778 114 114 2508 491 1119 (by decide +kernel)))
                      (one (check r5600 779 114 114 2280 491 973 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r5600 780 114 114 2052 491 1131 (by decide +kernel)))
                    (union
                      (one (check r5600 781 114 114 1824 491 818 (by decide +kernel)))
                      (one (check r5600 782 114 114 1596 491 1073 (by decide +kernel)))))
                  (union
                    (one (check r5800 783 114 114 1368 491 952 (by decide +kernel)))
                    (union
                      (one (check r5600 784 114 114 1140 491 4552 (by decide +kernel)))
                      (one (check r5800 785 167 166 1392 763 5707 (by decide +kernel))))))
                (union
                  (union
                    (one (check r5800 786 114 114 684 491 1101 (by decide +kernel)))
                    (union
                      (one (check r5800 787 146 146 3387 3422 2986 (by decide +kernel)))
                      (one (check r7200 789 114 114 456 947 401 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r7200 790 169 170 1014 2069 4265 (by decide +kernel)))
                      (one (check r7800 792 124 124 7068 8343 7466 (by decide +kernel))))
                    (union
                      (one (check r7800 793 114 114 798 2201 2527 (by decide +kernel)))
                      (one (check r7800 794 119 119 481 2182 930 (by decide +kernel)))))))))))
      (union
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r7800 795 114 114 570 2429 1016 (by decide +kernel)))
                    (union
                      (one (check r7800 797 114 114 456 2771 146 (by decide +kernel)))
                      (one (check r10200 799 126 126 1143 4202 381 (by decide +kernel)))))
                  (union
                    (one (check r10400 800 125 125 1133 4418 433 (by decide +kernel)))
                    (union
                      (one (check r10400 801 135 135 1233 5048 615 (by decide +kernel)))
                      (one (check r10600 802 128 128 1163 5038 450 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10600 803 132 132 1203 5462 362 (by decide +kernel)))
                    (union
                      (one (check r10800 805 133 132 3648 8435 726 (by decide +kernel)))
                      (one (check r11000 807 137 136 7048 12523 1284 (by decide +kernel)))))
                  (union
                    (one (check r11000 808 139 138 4094 9925 712 (by decide +kernel)))
                    (union
                      (one (check r11000 809 141 140 3731 9926 1111 (by decide +kernel)))
                      (one (check r9600 813 198 198 14533 7046 2526 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r8800 815 119 119 5117 1108 863 (by decide +kernel)))
                    (union
                      (one (check r8600 816 119 119 4879 1108 710 (by decide +kernel)))
                      (one (check r8600 817 119 119 4641 1108 594 (by decide +kernel)))))
                  (union
                    (one (check r6400 819 116 116 3480 501 1814 (by decide +kernel)))
                    (union
                      (one (check r6000 820 116 116 3248 501 240 (by decide +kernel)))
                      (one (check r6400 821 116 116 3016 501 5335 (by decide +kernel))))))
                (union
                  (union
                    (one (check r6000 822 116 116 2784 501 462 (by decide +kernel)))
                    (union
                      (one (check r6000 823 116 116 2552 501 284 (by decide +kernel)))
                      (one (check r6000 824 116 116 2320 501 4665 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r6000 825 179 178 3457 1002 12593 (by decide +kernel)))
                      (one (check r6000 826 116 116 1856 501 1176 (by decide +kernel))))
                    (union
                      (one (check r6400 827 119 119 2023 870 1042 (by decide +kernel)))
                      (one (check r6000 828 147 147 1764 625 6351 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r5800 831 116 116 812 617 384 (by decide +kernel)))
                    (union
                      (one ((
                      have g832_1 : Good 168 168 8040 b832_1 23624 8183 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g832_0 : Good 168 168 16200 (duo 168 19656 19693 s7800.bits) (addr 168 19656 s7800.pos) (addr 168 19693 s7800.pos) s7800.dir s7800.dir :=
                        link 1360 _ _ _ _ _ g832_1 (by decide +kernel)
                      certify r7800 832 168 168 19656 19693 16200 (by decide +kernel) g832_0)))
                      (one (check r7800 833 119 119 833 1108 2853 (by decide +kernel)))))
                  (union
                    (one (check r7800 835 116 116 812 1545 478 (by decide +kernel)))
                    (union
                      (one (check r7800 836 146 146 2658 3863 9745 (by decide +kernel)))
                      (one (check r7800 837 138 138 1932 3349 13282 (by decide +kernel))))))
                (union
                  (union
                    (one (check r9000 839 119 119 1071 2774 1282 (by decide +kernel)))
                    (union
                      (one (check r7800 840 119 119 479 2420 884 (by decide +kernel)))
                      (one (check r10200 842 126 126 1141 3698 354 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10200 843 128 128 1161 4014 378 (by decide +kernel)))
                      (one (check r10400 844 142 142 2153 5598 5606 (by decide +kernel))))
                    (union
                      (one (check r10400 845 137 137 1251 4850 610 (by decide +kernel)))
                      (one (check r10400 846 135 135 1231 5048 555 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r10400 847 132 132 1201 5198 405 (by decide +kernel)))
                    (union
                      (one (check r10600 848 132 132 1201 5462 285 (by decide +kernel)))
                      (one (check r10600 849 135 134 1541 6134 414 (by decide +kernel)))))
                  (union
                    (one (check r10800 850 133 132 1785 6574 393 (by decide +kernel)))
                    (union
                      (one (check r10800 851 133 132 4446 9499 1189 (by decide +kernel)))
                      (one (check r11000 852 135 134 3704 9101 657 (by decide +kernel))))))
                (union
                  (union
                    (one (check r11000 853 137 136 8829 14578 2099 (by decide +kernel)))
                    (union
                      (one (check r11000 854 139 138 5901 12010 1527 (by decide +kernel)))
                      (one (check r9600 859 207 206 31727 24350 4636 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r8800 860 121 121 5203 1128 668 (by decide +kernel)))
                      (one (check r8800 861 121 121 5808 1975 11853 (by decide +kernel))))
                    (union
                      (one (check r8600 863 121 121 4477 1128 557 (by decide +kernel)))
                      (one (check r6400 864 159 159 4770 675 7366 (by decide +kernel)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one (check r7200 865 118 118 3304 511 2265 (by decide +kernel)))
                    (union
                      (one (check r6400 866 118 118 3068 511 9790 (by decide +kernel)))
                      (one (check r6400 867 118 118 2832 511 5462 (by decide +kernel)))))
                  (union
                    (one ((
                      have g868_2 : Good 165 166 8726 b868_2 40331 35744 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g868_1 : Good 165 166 17606 b868_1 43345 45986 0 1 :=
                        link 1480 _ _ _ _ _ g868_2 (by decide +kernel)
                      have g868_0 : Good 165 166 26726 (duo 166 36795 33846 s6400.bits) (addr 166 36795 s6400.pos) (addr 166 33846 s6400.pos) s6400.dir s6400.dir :=
                        link 1520 _ _ _ _ _ g868_1 (by decide +kernel)
                      certify r6400 868 165 166 36795 33846 26726 (by decide +kernel) g868_0)))
                    (union
                      (one (check r6400 869 118 118 2360 511 1705 (by decide +kernel)))
                      (one (check r6400 870 118 118 2124 511 1327 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7200 871 118 118 1888 511 840 (by decide +kernel)))
                    (union
                      (one ((
                      have g872_2 : Good 185 184 4844 b872_2 37419 100388 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g872_1 : Good 185 184 9884 b872_1 72941 101088 0 0 :=
                        link 840 _ _ _ _ _ g872_2 (by decide +kernel)
                      have g872_0 : Good 185 184 14924 (duo 184 94221 92420 s7200.bits) (addr 184 94221 s7200.pos) (addr 184 92420 s7200.pos) s7200.dir s7200.dir :=
                        link 840 _ _ _ _ _ g872_1 (by decide +kernel)
                      certify r7200 872 185 184 94221 92420 14924 (by decide +kernel) g872_0)))
                      (one (check r7800 873 118 118 1770 865 1594 (by decide +kernel)))))
                  (union
                    (one (check r7800 874 163 163 1793 854 5120 (by decide +kernel)))
                    (union
                      (one (check r7800 875 118 118 944 511 438 (by decide +kernel)))
                      (one (check r7800 876 118 118 1180 983 4864 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r7800 878 118 118 1062 1337 657 (by decide +kernel)))
                    (union
                      (one (check r7800 880 121 121 847 1612 1361 (by decide +kernel)))
                      (one (check r9000 881 121 121 1089 2096 900 (by decide +kernel)))))
                  (union
                    (one (check r9000 882 129 129 1161 2490 1611 (by decide +kernel)))
                    (union
                      (one (check r9000 883 122 122 1098 2601 2211 (by decide +kernel)))
                      (one (check r9000 884 122 122 1098 2845 1919 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10200 887 145 145 2199 5138 863 (by decide +kernel)))
                    (union
                      (one (check r10400 888 132 132 1199 4142 330 (by decide +kernel)))
                      (one (check r10400 889 132 132 1199 4406 336 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10400 890 136 136 1239 4814 437 (by decide +kernel)))
                      (one (check r10400 891 141 141 1571 5558 664 (by decide +kernel))))
                    (union
                      (one (check r10600 892 139 139 1269 5478 515 (by decide +kernel)))
                      (one (check r10600 893 136 136 1239 5630 356 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r10800 894 137 136 1837 6500 514 (by decide +kernel)))
                    (union
                      (one (check r10800 895 135 134 1811 6674 390 (by decide +kernel)))
                      (one (check r10800 896 133 132 2849 7904 722 (by decide +kernel)))))
                  (union
                    (one (check r11000 897 133 132 4180 9499 732 (by decide +kernel)))
                    (union
                      (one (check r11000 898 135 134 4784 10451 986 (by decide +kernel)))
                      (one (check r11000 899 137 136 8281 14304 1552 (by decide +kernel))))))
                (union
                  (union
                    (one (check r9600 905 205 205 15252 8323 2616 (by decide +kernel)))
                    (union
                      (one (check r8800 906 148 148 6093 1398 1976 (by decide +kernel)))
                      (one (check r8800 907 123 123 4797 1148 446 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r8600 908 123 123 4551 1148 1724 (by decide +kernel)))
                      (one (check r8600 910 124 124 4092 1157 2617 (by decide +kernel))))
                    (union
                      (one (check r8800 911 123 123 3813 1148 703 (by decide +kernel)))
                      (one (check r8800 912 135 135 3927 1268 1486 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r8600 914 133 133 3857 1770 2887 (by decide +kernel)))
                    (union
                      (one (check r8600 915 123 123 2829 1148 596 (by decide +kernel)))
                      (one (check r7200 916 120 120 1920 521 502 (by decide +kernel)))))
                  (union
                    (one (check r7800 917 120 120 1680 521 1848 (by decide +kernel)))
                    (union
                      (one (check r7800 918 120 120 1440 521 2333 (by decide +kernel)))
                      (one (check r7800 919 120 120 1200 521 2224 (by decide +kernel))))))
                (union
                  (union
                    (one (check r7800 920 122 122 2562 2115 3970 (by decide +kernel)))
                    (union
                      (one (check r7800 921 123 123 1353 1148 916 (by decide +kernel)))
                      (one (check r7800 922 129 129 1167 1208 1942 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r9000 924 123 123 1107 1640 528 (by decide +kernel)))
                      (one (check r9000 925 123 123 1107 1886 529 (by decide +kernel))))
                    (union
                      (one (check r9000 926 133 133 1207 2312 1122 (by decide +kernel)))
                      (one (check r9000 927 124 124 1116 2397 2056 (by decide +kernel))))))))))
        (union
          (union
            (union
              (union
                (union
                  (union
                    (one (check r10000 928 161 160 9555 11516 1962 (by decide +kernel)))
                    (union
                      (one (check r10200 932 153 152 27137 30218 4930 (by decide +kernel)))
                      (one (check r10400 933 149 149 2559 5878 823 (by decide +kernel)))))
                  (union
                    (one (check r10400 934 136 136 1237 4542 388 (by decide +kernel)))
                    (union
                      (one (check r10400 935 147 146 2408 6245 1151 (by decide +kernel)))
                      (one (check r10600 936 145 144 2231 6304 666 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10600 937 138 138 1257 5438 358 (by decide +kernel)))
                    (union
                      (one (check r10600 938 136 136 1237 5630 305 (by decide +kernel)))
                      (one (check r10600 939 139 138 1585 6318 414 (by decide +kernel)))))
                  (union
                    (one (check r10800 940 137 136 2111 7048 568 (by decide +kernel)))
                    (union
                      (one (check r10800 941 135 134 2081 7214 448 (by decide +kernel)))
                      (one (check r11000 942 133 132 3115 8436 676 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r11000 943 133 132 4446 10031 796 (by decide +kernel)))
                    (union
                      (one (check r11000 944 135 134 5054 10991 1040 (by decide +kernel)))
                      (one (check r9600 949 211 210 20523 13006 3166 (by decide +kernel)))))
                  (union
                    (one (check r9600 950 209 208 51261 44232 6998 (by decide +kernel)))
                    (union
                      (one (check r8800 952 125 125 4875 1168 713 (by decide +kernel)))
                      (one ((
                      have g953_2 : Good 287 287 6562 b953_2 16211 21302 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g953_1 : Good 287 287 13282 b953_1 24753 16756 1 0 :=
                        link 1120 _ _ _ _ _ g953_2 (by decide +kernel)
                      have g953_0 : Good 287 287 22162 (duo 287 11804 3811 s8800.bits) (addr 287 11804 s8800.pos) (addr 287 3811 s8800.pos) s8800.dir s8800.dir :=
                        link 1480 _ _ _ _ _ g953_1 (by decide +kernel)
                      certify r8800 953 287 287 11804 3811 22162 (by decide +kernel) g953_0))))))
                (union
                  (union
                    (one (check r8800 954 201 200 25985 20828 4380 (by decide +kernel)))
                    (union
                      (one (check r9800 956 166 166 5851 2242 1432 (by decide +kernel)))
                      (one (check r9800 957 155 155 4525 1468 1164 (by decide +kernel)))))
                  (union
                    (union
                      (one ((
                      have g958_3 : Good 174 175 3355 b958_3 121169 8434 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g958_2 : Good 174 175 7435 b958_2 94377 14720 1 1 :=
                        link 680 _ _ _ _ _ g958_3 (by decide +kernel)
                      have g958_1 : Good 174 175 12955 b958_1 57491 8130 1 1 :=
                        link 920 _ _ _ _ _ g958_2 (by decide +kernel)
                      have g958_0 : Good 174 175 23515 (duo 175 6438 3331 s8800.bits) (addr 175 6438 s8800.pos) (addr 175 3331 s8800.pos) s8800.dir s8800.dir :=
                        link 1760 _ _ _ _ _ g958_1 (by decide +kernel)
                      certify r8800 958 174 175 6438 3331 23515 (by decide +kernel) g958_0)))
                      (one (check r8600 960 137 137 5480 3605 3672 (by decide +kernel))))
                    (union
                      (one (check r8600 961 126 126 2646 1177 1711 (by decide +kernel)))
                      (one (check r8800 962 185 184 30211 28414 4648 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r9800 963 134 134 2287 1258 606 (by decide +kernel)))
                    (union
                      (one (check r9800 965 150 150 1975 1418 7668 (by decide +kernel)))
                      (one (check r9000 968 125 125 1125 1418 530 (by decide +kernel)))))
                  (union
                    (one (check r9000 969 125 125 1125 1668 529 (by decide +kernel)))
                    (union
                      (one (check r9000 970 125 125 1125 1918 911 (by decide +kernel)))
                      (one (check r9000 971 126 126 1638 2689 3215 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10200 972 165 164 7151 8834 1436 (by decide +kernel)))
                    (union
                      (one (check r10200 973 163 162 14237 16224 2743 (by decide +kernel)))
                      (one (check r10200 975 159 158 44735 47306 7782 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10400 977 155 154 14781 17904 2698 (by decide +kernel)))
                      (one (check r10400 978 153 152 41519 44906 7269 (by decide +kernel))))
                    (union
                      (one (check r10400 979 146 146 2211 5758 613 (by decide +kernel)))
                      (one (check r10600 980 149 148 2738 6629 1103 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r10600 981 145 145 1760 5863 504 (by decide +kernel)))
                    (union
                      (one (check r10600 982 145 144 2521 6884 720 (by decide +kernel)))
                      (one (check r10600 983 143 142 2630 7217 8112 (by decide +kernel)))))
                  (union
                    (one (check r10800 984 140 140 1275 6078 256 (by decide +kernel)))
                    (union
                      (one (check r10800 985 139 138 1863 6874 366 (by decide +kernel)))
                      (one (check r11000 986 137 136 1837 7048 262 (by decide +kernel))))))
                (union
                  (union
                    (one (check r11000 987 135 134 3836 9239 1163 (by decide +kernel)))
                    (union
                      (one (check r11000 988 133 132 2849 8436 470 (by decide +kernel)))
                      (one (check r11000 989 133 132 4712 10563 838 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r9800 998 183 183 8657 3578 1903 (by decide +kernel)))
                      (one ((
                      have g999_3 : Good 435 434 3646 b999_3 22945 17772 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g999_2 : Good 435 434 7006 b999_2 29025 14296 1 1 :=
                        link 560 _ _ _ _ _ g999_3 (by decide +kernel)
                      have g999_1 : Good 435 434 10846 b999_1 9075 108212 1 0 :=
                        link 640 _ _ _ _ _ g999_2 (by decide +kernel)
                      have g999_0 : Good 435 434 18766 (duo 434 15513 4274 s9800.bits) (addr 434 15513 s9800.pos) (addr 434 4274 s9800.pos) s9800.dir s9800.dir :=
                        link 1320 _ _ _ _ _ g999_1 (by decide +kernel)
                      certify r9800 999 435 434 15513 4274 18766 (by decide +kernel) g999_0))))
                    (union
                      (one (check r10000 1001 199 198 33289 28978 6408 (by decide +kernel)))
                      (one ((
                      have g1002_3 : Good 197 196 3522 b1002_3 29205 111220 1 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g1002_2 : Good 197 196 7362 b1002_2 57971 111244 1 0 :=
                        link 640 _ _ _ _ _ g1002_3 (by decide +kernel)
                      have g1002_1 : Good 197 196 10962 b1002_1 85939 104952 0 0 :=
                        link 600 _ _ _ _ _ g1002_2 (by decide +kernel)
                      have g1002_0 : Good 197 196 14562 (duo 196 107027 103152 s10000.bits) (addr 196 107027 s10000.pos) (addr 196 103152 s10000.pos) s10000.dir s10000.dir :=
                        link 600 _ _ _ _ _ g1002_1 (by decide +kernel)
                      certify r10000 1002 197 196 107027 103152 14562 (by decide +kernel) g1002_0)))))))))
          (union
            (union
              (union
                (union
                  (union
                    (one ((
                      have g1004_1 : Good 165 166 6640 b1004_1 53573 43940 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g1004_0 : Good 165 166 13360 (duo 166 47025 44414 s8800.bits) (addr 166 47025 s8800.pos) (addr 166 44414 s8800.pos) s8800.dir s8800.dir :=
                        link 1120 _ _ _ _ _ g1004_1 (by decide +kernel)
                      certify r8800 1004 165 166 47025 44414 13360 (by decide +kernel) g1004_0)))
                    (union
                      (one ((
                      have g1005_1 : Good 196 195 5710 b1005_1 39551 43382 0 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g1005_0 : Good 196 195 11230 (duo 195 40824 38139 s8800.bits) (addr 195 40824 s8800.pos) (addr 195 38139 s8800.pos) s8800.dir s8800.dir :=
                        link 920 _ _ _ _ _ g1005_1 (by decide +kernel)
                      certify r8800 1005 196 195 40824 38139 11230 (by decide +kernel) g1005_0)))
                      (one (check r9800 1006 147 147 3107 1388 967 (by decide +kernel)))))
                  (union
                    (one (check r9800 1007 139 139 2653 1308 668 (by decide +kernel)))
                    (union
                      (one (check r9800 1008 140 140 2393 1318 705 (by decide +kernel)))
                      (one (check r9800 1009 140 140 2113 1318 705 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10000 1010 140 140 1833 1318 604 (by decide +kernel)))
                    (union
                      (one (check r10000 1011 140 140 1553 1318 610 (by decide +kernel)))
                      (one (check r10000 1012 140 140 1273 1318 610 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10000 1014 144 144 1313 1934 689 (by decide +kernel)))
                      (one (check r10200 1018 165 164 7481 9494 1514 (by decide +kernel))))
                    (union
                      (one (check r10200 1019 163 162 13911 16224 2533 (by decide +kernel)))
                      (one (check r10200 1020 161 160 10199 12804 1993 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r10400 1022 157 156 45743 48908 7804 (by decide +kernel)))
                    (union
                      (one (check r10400 1023 155 154 15091 18524 2750 (by decide +kernel)))
                      (one (check r10400 1024 153 152 18110 21803 3360 (by decide +kernel)))))
                  (union
                    (one (check r10600 1025 150 150 2573 6518 564 (by decide +kernel)))
                    (union
                      (one (check r10600 1026 149 148 2142 6331 556 (by decide +kernel)))
                      (one (check r10600 1027 144 144 1601 5966 404 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10800 1028 145 144 2231 6884 414 (by decide +kernel)))
                    (union
                      (one (check r10800 1029 143 142 1915 6788 364 (by decide +kernel)))
                      (one (check r10800 1030 141 140 1607 6692 314 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10800 1031 139 138 2141 7430 442 (by decide +kernel)))
                      (one (check r11000 1032 137 136 2659 8144 655 (by decide +kernel))))
                    (union
                      (one (check r11000 1033 135 134 3296 8969 616 (by decide +kernel)))
                      (one (check r11000 1034 133 132 3647 9500 1384 (by decide +kernel))))))))
            (union
              (union
                (union
                  (union
                    (one (check r9800 1043 159 159 5913 1508 1227 (by decide +kernel)))
                    (union
                      (one (check r10000 1048 176 176 6911 3790 1472 (by decide +kernel)))
                      (one (check r10000 1050 193 192 11829 9188 2014 (by decide +kernel)))))
                  (union
                    (one (check r10000 1052 144 144 2751 1358 652 (by decide +kernel)))
                    (union
                      (one (check r10000 1053 144 144 2463 1358 658 (by decide +kernel)))
                      (one (check r10000 1054 144 144 2175 1358 678 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10000 1055 144 144 1887 1358 656 (by decide +kernel)))
                    (union
                      (one (check r10000 1056 144 144 1599 1358 662 (by decide +kernel)))
                      (one (check r10000 1057 144 144 1311 1358 662 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r10000 1058 146 146 1331 1670 686 (by decide +kernel)))
                      (one (check r10200 1060 155 155 2661 3638 918 (by decide +kernel))))
                    (union
                      (one (check r10200 1062 169 168 35039 36766 5855 (by decide +kernel)))
                      (one (check r10400 1064 165 164 7811 10154 1450 (by decide +kernel)))))))
              (union
                (union
                  (union
                    (one (check r10400 1065 163 162 14237 16876 2484 (by decide +kernel)))
                    (union
                      (one (check r10400 1066 161 160 11487 14414 2222 (by decide +kernel)))
                      (one (check r10600 1069 155 154 15401 19144 2726 (by decide +kernel)))))
                  (union
                    (one (check r10600 1070 153 152 17957 21956 3160 (by decide +kernel)))
                    (union
                      (one (check r10600 1071 151 150 2925 7172 622 (by decide +kernel)))
                      (one (check r10800 1072 148 148 1943 6430 356 (by decide +kernel))))))
                (union
                  (union
                    (one (check r10800 1073 147 146 1967 6686 382 (by decide +kernel)))
                    (union
                      (one (check r10800 1074 145 144 3101 8044 1290 (by decide +kernel)))
                      (one (check r10800 1075 143 142 2201 7360 428 (by decide +kernel)))))
                  (union
                    (union
                      (one (check r11000 1076 141 140 1889 7256 266 (by decide +kernel)))
                      (one (check r11000 1077 139 138 2419 7986 400 (by decide +kernel))))
                    (union
                      (one (check r11000 1078 137 136 2385 8144 368 (by decide +kernel)))
                      (one (check r11000 1079 135 134 3161 9104 516 (by decide +kernel)))))))))))))

def excluded : ℕ := 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107

set_option maxHeartbeats 1000000 in
lemma lookup : ∀ i : Fin 1080, excluded.testBit i.val = false →
    i.val ≠ 24 → 2*(i.val/45)+45 ≤ 81+2*(i.val%45) →
    (0xffe757f50807ffdc5ff6c03ffebf2f7761fff1f7fdde0fff9f5fffb87ffdbb9ffba3afaf6fffdcdffdcf7d2fe8fffffffea187dfddff9a6f9f1ffffffff07feff5e7e7a1e6ffeffd2a07eefffffef01fffbfbbfb007dffffffca017fffffbfe017fffff7b781fffffffffc07eff6fdff803fffffffb907fffffffff01fdffffffe013e7efffef8 : ℕ).testBit i.val = true := by decide +kernel

end OMA.Exchange404618

open OMA.Exchange404618 in
theorem OMA.solution : OMA.R_mo_404618_R2_H1_R2.H1 := by
  intro x y hx hx' hy hy' _ hd ho he hn hm
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := he
  let i := 45 * (x.toNat / 2) + (y+44).toNat / 2
  have hi : i < 1080 := by unfold i; omega
  have hx0 : i/45 = x.toNat/2 := by unfold i; omega
  have hy0 : i%45 = (y+44).toNat/2 := by unfold i; omega
  have pos : offset i = (x,y) := by
    unfold offset
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have ne : i ≠ 24 := by
    intro e
    rw [e] at pos
    exact hn (pos.symm.trans (by decide))
  have bit := lookup ⟨i,hi⟩ hm ne (by dsimp; omega)
  have hit := complete i bit
  unfold Hit at hit
  rw [pos] at hit
  exact hit
