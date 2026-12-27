import OMAReductions.R_mo_404618_R3_H1_R1

-- Step mo-404618.R3.H1.R1.H2: hypothesis H2 of reduction mo-404618.R3.H1.R1
-- Credit: @mattdax

open OMA.S_mo_404618 Function

/- A complete blank exchange is a mirror: the normal and exchanged starts
   have the same center. Either starting order is therefore sufficient
   for exclusion. We select the less expensive orientation in each row.
   The mirror and head-on lemmas below are from @Cameron-Lyons, R3. -/
namespace AntBridge
-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.lean (via LTS Wiki)
private lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

open OMA.R_mo_404618_R3

def Good (x y : ℤ) : Prop :=
  ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

private theorem exclude (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs)
    (h : Good x y) (n : ℕ) (hn : 0 < n)
    (r : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y)) :
    step^[4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
  classical
  have e : ∃ t, 0 < t ∧ Returns 0 (x,y) t :=
    ⟨4*n+4*n, by omega, (returns_form 0 (x,y) _).mpr (.inl r)⟩
  have least : IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} (Nat.find e) :=
    ⟨Nat.find_spec e, fun _ hu => Nat.find_min' e hu⟩
  have ox : Odd (((0 : Cell).1 - (x,y).1).natAbs) := by simpa using ho
  have ey : Even (((0 : Cell).2 - (x,y).2).natAbs) := by simpa using he
  have d := least_divides ox ey least r
  have ret := (return_phase ox ey least.1.2).2
  obtain ⟨k,hk⟩ := h _ least
  have dv : Nat.find e ∣ 4*n := by
    obtain ⟨t,ht⟩ := d
    rw [hk] at ht ⊢
    rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
    · refine ⟨u,?_⟩
      rw [hu, Nat.mul_add] at ht
      omega
    · have eq : 4*(2*k+1)*t = 8*((2*k+1)*u+k)+4 := by rw [hu]; ring
      rw [eq] at ht
      omega
  obtain ⟨m,hm⟩ := dv
  rw [hm]
  exact periodic_extension ret m 0

theorem close (x y : ℤ) (ho : Odd x.natAbs) (hy : y < 0) (he : Even y.natAbs)
    (h : Good x y ∨ Good x (-y)) :
    ∀ n : ℕ, 0 < n → step^[4*n] (initial (0,0) (x,y)) ≠ initial (0,y) (x,0) := by
  intro n hn g
  have r : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
    apply (mirror_criterion x y ho _).mp
    rw [g]
    simp [initial]
  rcases h with a | a
  · have f := exclude x y ho he a n hn r
    rw [g] at f
    have ff := congrArg (fun s => s.first.position.2) f
    exact hy.ne ff
  · have f : step^[4*n] (initial (0,y) (x,0)) = initial (0,0) (x,y) := by
      rwa [iterate_add_apply, g] at r
    have p := translate_blank (0,y) g
    have q := translate_blank (0,y) f
    simp only [Prod.mk_sub_mk, sub_self, zero_sub, sub_zero] at p q
    change step^[4*n] (initial (0,0) (x,-y)) = initial (0,-y) (x,0) at q
    change step^[4*n] (initial (0,-y) (x,0)) = initial (0,0) (x,-y) at p
    have rr : step^[4*n+4*n] (initial (0,0) (x,-y)) = initial (0,0) (x,-y) := by
      rw [iterate_add_apply, q, p]
    have f' := exclude x (-y) ho (by simpa using he) a n hn rr
    rw [q] at f'
    have ff := congrArg (fun s => s.first.position.2) f'
    change -y = 0 at ff
    omega

end AntBridge


-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H1.lean (via LTS Wiki)
-- The sheared bit-tape checker and the selected head-on traces come from PR #376912.
-- This table includes only the chosen orientation for each required pair.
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
  simp only [AntBridge.toggle_mem, eq, hb r, flip, Nat.xor_eq, Nat.shiftLeft_eq', Nat.testBit_xor,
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
def b591_1 := unpack 450 0x30a33bf030cc9c25b09c7b73f094d0a65b6210cbd084bb64108cd0b57b1010c7708d508ebaf030a75090909e5b2410989085d08ffb0490903087509a3b19d087d08e908d1a00f12990cd5095108339e9f0b090ab508f7088708a99c8d0ac10de508c308dd084794010a5f084109390acd097d08af980b098f090308990811083508ff91010803089b0805088108b1093709d5967d0a650c470bc90bdd082d9001092708790a2508db0dd309339643090b08a108050949090b080b910d081b08bd08810859089d0815081f8e6108fb08ed0ac109c908370a3508d78a130bcf095d106d0bc1080d085189090a410b3b082309070a81088309338c47091508210b53085b09010a1b09e989130845087708e30827088d092909850879870b09d70b9b08990a8f0a770b77086d883b089b08890d650937082b09330ae1860908d3098f0a8f082108930a090d5184010c45092b0a3708e30c930a610ab38831086908e708590923088709eb08eb087d8979094908fb085b097b0ad1098d0a3f870909070827093d083d09df080b086b086384010a7f08dd08fb0865091f085b08fd0a038b2708350e7d08b108e508db08019001080508010829080b089f09630981984f086708470a1508c5088d08019201095f0ee708b70819097508cd98fd08bf0859093f08bb084108f3950108e908e5098508890bc5083b9cc508b509d10913088108999c09081708c70db5089f09b19d070bf7096909a7085908c7a06708d9099908cd092d08619b01087708870869090b08e108a999030b5f0d59095b096f08a19e910b73096d087308f708c19f3b09c50abf08fd088f084196030989082f088f088909c50a11950308730811099b08650ccd0861995908a5089b085d088b09b1087d9711082508c908e708af095309079501092b08b708d3092f0a49081796010a930847086b09210e7b9b050a990899098b0a0b0967a1590a8f095109ef0849a881089d088d0a910899a88f082b0ad908870881a0010a330875087508ed0801a52309130b59086b09a1a52309b90a3308d90979a1010cd90a0309850975a2010b41080b08850c45a823092b08510873085bab4309b10d07085fa9090c3f08110a71ae3508a7089709bbad0108d50b5f09a3af010e510893b8230abb088fb72b0b2b08f9b731087d08abb60108c30ca1ba0f08c908b1b903080908b1c103083f2300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00

/- Combine the singleton masks by a balanced tree of unions. Every leaf
   has its own kernel computation. In check, the arguments after the shared
   checkpoint are the index, width, pitch, two shifts and number of pairs
   of moves. The final move is horizontal. -/
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 50000 in
lemma complete : Covered 0xa28200a8a085114540104408002208aaa0510550014400028882202a0104540114500228a0208a000551040140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  (union
    (union
    (union
    (union
    (union
    (union
    (one (check r5200 366 96 96 3456 401 152 (by decide +kernel)))
    (one (check r5000 368 173 172 5765 966 4008 (by decide +kernel))))
    (union
    (one (check r800 378 89 89 801 106 72 (by decide +kernel)))
    (one (check r1000 384 89 89 89 462 525 (by decide +kernel)))))
    (union
    (union
    (one (check r1200 388 89 89 89 1174 307 (by decide +kernel)))
    (one (check r1400 390 89 89 89 1530 113 (by decide +kernel))))
    (union
    (one (check r3000 392 89 89 89 1886 64 (by decide +kernel)))
    (union
    (one (check r3800 394 91 91 91 2292 681 (by decide +kernel)))
    (one (check r7200 409 98 98 3920 411 1723 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r5200 411 100 100 3900 719 274 (by decide +kernel)))
    (one (check r4400 415 98 98 2744 411 978 (by decide +kernel))))
    (union
    (one (check r1800 421 91 91 1183 110 1212 (by decide +kernel)))
    (union
    (one (check r1200 429 91 91 91 474 176 (by decide +kernel)))
    (one (check r1200 431 91 91 91 838 533 (by decide +kernel))))))
    (union
    (union
    (one (check r1400 435 94 94 94 1617 1027 (by decide +kernel)))
    (one (check r2200 437 91 91 91 1930 312 (by decide +kernel))))
    (union
    (one (check r8200 441 106 106 956 3943 2910 (by decide +kernel)))
    (union
    (one (check r8800 452 110 110 5610 1231 10446 (by decide +kernel)))
    (one (check r7200 454 100 100 4000 421 648 (by decide +kernel))))))))
    (union
    (union
    (union
    (union
    (one (check r5000 458 100 100 4100 1321 1807 (by decide +kernel)))
    (one (check r4400 460 98 98 2450 119 230 (by decide +kernel))))
    (union
    (one (check r2000 464 93 93 1581 114 149 (by decide +kernel)))
    (union
    (one (check r1200 474 93 93 93 486 171 (by decide +kernel)))
    (one (check r1400 476 93 93 93 858 94 (by decide +kernel))))))
    (union
    (union
    (one (check r1400 478 93 93 93 1230 145 (by decide +kernel)))
    (one (check r3000 482 93 93 93 1974 147 (by decide +kernel))))
    (union
    (one (check r10600 488 126 126 2165 6218 570 (by decide +kernel)))
    (union
    (one (check r8800 497 105 105 5145 968 1361 (by decide +kernel)))
    (one (check r7200 499 102 102 4080 431 967 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r5200 501 102 102 3672 431 164 (by decide +kernel)))
    (one (check r2000 509 95 95 1615 118 360 (by decide +kernel))))
    (union
    (one (check r1800 513 95 95 855 118 664 (by decide +kernel)))
    (union
    (one (check r1400 519 95 95 95 498 111 (by decide +kernel)))
    (one (check r2200 523 95 95 95 1258 216 (by decide +kernel))))))
    (union
    (union
    (one (check r3000 527 95 95 95 2018 494 (by decide +kernel)))
    (one (check r3800 529 97 97 97 2448 1289 (by decide +kernel))))
    (union
    (one (check r5600 546 104 104 3744 441 1689 (by decide +kernel)))
    (union
    (one (check r4600 550 102 102 2550 127 281 (by decide +kernel)))
    (one (check r4600 552 104 104 2496 441 3079 (by decide +kernel)))))))))
    (union
    (union
    (union
    (union
    (union
    (one (check r2200 564 97 97 97 510 120 (by decide +kernel)))
    (one (check r2200 566 100 100 2600 3425 1128 (by decide +kernel))))
    (union
    (one (check r2800 568 104 104 107 1380 3162 (by decide +kernel)))
    (one (check r3000 570 97 97 97 1674 205 (by decide +kernel)))))
    (union
    (union
    (one (check r9400 576 108 108 972 4021 1436 (by decide +kernel)))
    (one (check r10800 580 136 136 3157 8078 626 (by decide +kernel))))
    (union
    (one (check r11000 582 142 142 3727 9432 1111 (by decide +kernel)))
    (union
    (one (check r7400 589 106 106 4240 451 956 (by decide +kernel)))
    (one ((
                      have g591_1 : Good 202 202 8397 b591_1 10166 8543 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g591_0 : Good 202 202 17277 (duo 202 9090 2653 s7200.bits) (addr 202 9090 s7200.pos) (addr 202 2653 s7200.pos) s7200.dir s7200.dir :=
                        link 1480 _ _ _ _ _ g591_1 (by decide +kernel)
                      certify r7200 591 202 202 9090 2653 17277 (by decide +kernel) g591_0)))))))
    (union
    (union
    (union
    (one (check r5200 593 106 106 3392 451 2678 (by decide +kernel)))
    (one (check r5000 595 105 105 2940 447 193 (by decide +kernel))))
    (union
    (one (check r4600 597 108 108 2592 459 2237 (by decide +kernel)))
    (union
    (one (check r4600 599 107 107 2033 348 366 (by decide +kernel)))
    (one (check r3600 603 108 108 1728 891 1776 (by decide +kernel))))))
    (union
    (union
    (one (check r2200 609 99 99 99 522 378 (by decide +kernel)))
    (one (check r3800 613 101 101 101 1340 261 (by decide +kernel))))
    (union
    (one (check r11000 627 128 128 1683 6830 266 (by decide +kernel)))
    (union
    (one (check r7600 634 108 108 4320 461 745 (by decide +kernel)))
    (one (check r5200 638 108 108 3456 461 1186 (by decide +kernel))))))))
    (union
    (union
    (union
    (union
    (one (check r4600 644 109 109 2071 356 366 (by decide +kernel)))
    (one (check r5400 654 108 108 432 893 332 (by decide +kernel))))
    (union
    (one (check r3800 656 103 103 103 956 1119 (by decide +kernel)))
    (union
    (one (check r5600 658 108 108 432 1757 274 (by decide +kernel)))
    (one (check r7800 662 108 108 972 3161 1443 (by decide +kernel))))))
    (union
    (union
    (one (check r9400 664 112 112 1008 3725 1931 (by decide +kernel)))
    (one (check r10600 668 135 134 2624 6941 612 (by decide +kernel))))
    (union
    (one (check r11000 672 143 142 3928 9637 654 (by decide +kernel)))
    (union
    (one (check r11000 674 138 138 2925 9026 464 (by decide +kernel)))
    (one (check r8600 679 113 113 5085 1048 1018 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r5600 685 110 110 3080 471 1097 (by decide +kernel)))
    (one (check r5200 687 110 110 2640 471 398 (by decide +kernel))))
    (union
    (one (check r5000 691 110 110 1760 471 399 (by decide +kernel)))
    (union
    (one (check r5200 693 110 110 1320 471 263 (by decide +kernel)))
    (one (check r5200 695 110 110 880 471 263 (by decide +kernel))))))
    (union
    (union
    (one (check r5800 705 143 142 3345 5648 3514 (by decide +kernel)))
    (one (check r10400 711 124 124 1127 4630 353 (by decide +kernel))))
    (union
    (one (check r10600 713 133 132 3648 7903 978 (by decide +kernel)))
    (union
    (one (check r11000 717 132 132 1471 6782 238 (by decide +kernel)))
    (one (check r11000 719 138 138 2371 8474 397 (by decide +kernel))))))))))

end OMA.Exchange404618

namespace AntBridge
open OMA.R_mo_404618_R3 OMA.Exchange404618

theorem meet (i : ℕ) (h : (0xa28200a8a085114540104408002208aaa0510550014400028882202a0104540114500228a0208a000551040140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℕ).testBit i = true) :
    AntBridge.Good (↑(2*(i/45)+1)) ((↑(2*(i%45)) : ℤ)-44) := by
  intro T least
  obtain ⟨m,_,hm⟩ := complete i h
  have ho : Odd (((0 : Cell).1 - (offset i).1).natAbs) := by
    refine ⟨i/45, ?_⟩
    dsimp [offset]
    omega
  have he : Even (((0 : Cell).2 - (offset i).2).natAbs) := by
    apply Nat.even_iff.mpr
    dsimp [offset]
    omega
  have e := (meet_mod ho he least (m := m) hm).1
  exact ⟨T/8, by omega⟩

end AntBridge


-- Selected travelling-quadrant certificates from the proof of mo-404618.R2.H1.R2.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H2.lean (via LTS Wiki)
-- Credit: @longvvy

open OMA.S_mo_404618 Function

namespace FiniteEscape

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
    rw [AntBridge.toggle_mem] at hz
    split at hz
    · subst z; exact hp
    · exact hb.1 z hz
  · intro z hz
    rw [AntBridge.toggle_mem, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = z
    · subst z; simp [hb.2 p (relax hp)]
    · have hn : g.idx p ≠ g.idx z := fun e => h (unique_idx (relax hp) hz e)
      simp [h, hn, hb.2 z hz]

end FiniteEscape

namespace FiniteEscape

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

end FiniteEscape

namespace FiniteEscape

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

end FiniteEscape

namespace FiniteEscape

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

end FiniteEscape

namespace FiniteEscape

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

end FiniteEscape

namespace FiniteEscape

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

end FiniteEscape

namespace FiniteEscape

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


lemma join {m n : ℕ} (hm : covers m) (hn : covers n) : covers (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

end FiniteEscape

namespace FiniteEscape

-- Most significant block first, 2048 bits apiece.
def pieces (xs : List ℕ) := xs.foldl (fun b i => Nat.lor (Nat.shiftLeft b 2048) i) 0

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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 600000000 in
lemma table : covers 0x200000000001000000000808000000000040000000000a00000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  -- (17,-44), N = 12121
  have c360 : covers (1 <<< 360) :=
    leaf s160_8960 ⟨360, ⟨160,160,108,66,80⟩, 7714, 691, 2400, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (0,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (17,-40), N = 10221
  have c362 : covers (1 <<< 362) :=
    leaf s160_7936 ⟨362, ⟨160,160,104,30,76⟩, 7038, 655, 2880, 2285,
      ⟨(-2,-2), (2,2), (-18,5), (30,-14)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (17,-36), N = 31957
  have c364 : covers (1 <<< 364) :=
    leaf s304_6656 ⟨364, ⟨304,305,398,73,357⟩, 99198, 88271, 7904, 25301,
      ⟨(-2,-2), (-2,-2), (-31,29), (-361,-345)⟩⟩ s304_6656_ok (by decide +kernel)

  -- (19,-44), N = 12121
  have c405 : covers (1 <<< 405) :=
    leaf s160_8960 ⟨405, ⟨160,160,108,66,80⟩, 7714, 693, 2400, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (2,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (19,-40), N = 13883
  have c407 : covers (1 <<< 407) :=
    leaf s160_7936 ⟨407, ⟨160,160,115,100,78⟩, 7428, 1047, 2560, 5947,
      ⟨(-2,-2), (-2,2), (-88,-65), (-5,25)⟩⟩ s160_7936_ok (by decide +kernel)

  -- (21,-44), N = 12093
  have c450 : covers (1 <<< 450) :=
    leaf s160_8960 ⟨450, ⟨160,160,108,66,80⟩, 7714, 695, 2400, 3133,
      ⟨(-2,-2), (-2,-2), (-54,-31), (4,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (23,-44), N = 36643
  have c495 : covers (1 <<< 495) :=
    leaf s304_8960 ⟨495, ⟨304,305,533,39,505⟩, 144304, 130951, 7904, 27683,
      ⟨(2,2), (-2,-2), (40,-52), (-519,-491)⟩⟩ s304_8960_ok (by decide +kernel)

  -- (23,-28), N = 16672
  have c503 : covers (1 <<< 503) :=
    leaf s160_4992 ⟨503, ⟨160,159,265,41,241⟩, 33208, 28751, 3360, 11680,
      ⟨(2,-2), (-2,-2), (231,-230), (-15,-10)⟩⟩ s160_4992_ok (by decide +kernel)

  -- (25,-44), N = 10181
  have c540 : covers (1 <<< 540) :=
    leaf s160_10176 ⟨540, ⟨160,160,108,28,80⟩, 7676, 661, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (8,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (27,-44), N = 12113
  have c585 : covers (1 <<< 585) :=
    leaf s160_9600 ⟨585, ⟨160,160,108,66,80⟩, 7714, 701, 2720, 2513,
      ⟨(-2,-2), (-2,-2), (-54,-31), (10,-37)⟩⟩ s160_9600_ok (by decide +kernel)

  exact (join (join (join c360 c362) (join c364 (join c405 c407))) (join (join c450 c495) (join c503 (join c540 c585))))

-- The translation proof from mo-404618.R2.H1.R2, applied to twice the period.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.H1.R2.lean#L1561-L1708 (via LTS Wiki)
-- Credit: @kumagi
lemma shifted_move (s t : Finset Cell) (u v : Ant) (d : Cell)
    (e : v = ⟨u.position + d, u.direction⟩)
    (h : u.position + d ∈ t ↔ u.position ∈ s) :
    moveAnt t v = ⟨(moveAnt s u).position + d, (moveAnt s u).direction⟩ := by
  subst v
  rcases u with ⟨p,⟨x,y⟩⟩
  change p + d ∈ t ↔ p ∈ s at h
  by_cases k : p ∈ s <;> simp [moveAnt, h, k, Prod.ext_iff] <;> constructor <;> ring

lemma shifted_toggles (s t : Finset Cell) (x y z a b : Cell)
    (h : z + a ∈ t ↔ z ∈ s)
    (hy : y + b = z + a ↔ y = z) :
    z + a ∈ toggle (toggle t (x+a)) (y+b) ↔ z ∈ toggle (toggle s x) y := by
  simp only [AntBridge.toggle_mem, hy, add_left_inj, h]

/-- Propagate the two local board comparisons simultaneously. Positions outside
the forward regions are unconstrained, including all debris behind the ants. -/
lemma repeat_block (s : Configuration) (L : ℕ) (a b : Cell) (U V : Cell → Prop)
    (ua : ∀ z, U z → U (z+a)) (vb : ∀ z, V z → V (z+b))
    (sep : a = b ∨ ∀ z, U z → V z → False)
    (path : ∀ i < L, U (step^[i] s).first.position ∧ V (step^[i] s).second.position)
    (fa : (step^[L] s).first = ⟨s.first.position + a, s.first.direction⟩)
    (fb : (step^[L] s).second = ⟨s.second.position + b, s.second.direction⟩)
    (ca : ∀ z, U z → (z+a ∈ (step^[L] s).black ↔ z ∈ s.black))
    (cb : ∀ z, V z → (z+b ∈ (step^[L] s).black ↔ z ∈ s.black)) (m : ℕ) :
    (step^[L*m] s).first.position = s.first.position + m • a := by
  let matchAt := fun (n : ℕ) (r t : Configuration) =>
    t.first = ⟨r.first.position + n • a, r.first.direction⟩ ∧
    t.second = ⟨r.second.position + n • b, r.second.direction⟩ ∧
    (∀ z, U z → (z+n • a ∈ t.black ↔ z ∈ r.black)) ∧
    (∀ z, V z → (z+n • b ∈ t.black ↔ z ∈ r.black))
  have advance (W : Cell → Prop) (d : Cell) (cl : ∀ z, W z → W (z+d))
      (z : Cell) (h : W z) (n : ℕ) : W (z+n • d) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact cl _ ih
  have pair (n : ℕ) (x y : Cell) (hx : U x) (hy : V y) :
      x+n • a = y+n • b ↔ x = y := by
    rcases sep with eq | disj
    · rw [eq, add_left_inj]
    constructor
    · intro e
      exact (disj _ (advance U a ua x hx n) (e.symm ▸ advance V b vb y hy n)).elim
    · rintro rfl
      exact (disj x hx hy).elim
  have sameStep (n : ℕ) (r t : Configuration) (h : matchAt n r t)
      (x : U r.first.position) (y : V r.second.position) :
      matchAt n (step r) (step t) := by
    obtain ⟨f,g,c,d⟩ := h
    refine ⟨shifted_move _ _ _ _ _ f (c _ x), shifted_move _ _ _ _ _ g (d _ y), ?_, ?_⟩
    · intro z hz
      simp only [step,f,g]
      apply shifted_toggles _ _ _ _ _ _ _ (c z hz)
      rw [eq_comm, pair _ _ _ hz y, eq_comm]
    · intro z hz
      simp only [step,f,g,AntBridge.toggle_mem, add_left_inj,
        pair n _ _ x hz, d z hz]
  have all (n : ℕ) : matchAt n s (step^[L*n] s) := by
    induction n with
    | zero => simp [matchAt]
    | succ n ih =>
      have block (i : ℕ) (hi : i ≤ L) :
          matchAt n (step^[i] s) (step^[i] (step^[L*n] s)) := by
        induction i with
        | zero => exact ih
        | succ i ih' =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step i]
          exact sameStep _ _ _ (ih' (by omega)) (path i hi).1 (path i hi).2
      obtain ⟨f,g,c,d⟩ := block L le_rfl
      rw [Nat.mul_succ, Nat.add_comm (L*n) L, Function.iterate_add_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [f,fa,succ_nsmul, add_comm (n • a), ← add_assoc]
      · rw [g,fb,succ_nsmul, add_comm (n • b), ← add_assoc]
      · intro z hz
        rw [succ_nsmul, add_comm (n • a), ← add_assoc, c _ (ua _ hz), ca _ hz]
      · intro z hz
        rw [succ_nsmul, add_comm (n • b), ← add_assoc, d _ (vb _ hz), cb _ hz]
  exact congrArg Ant.position (all m).1

lemma board_agrees (s t : Finset Cell) (d : Cell) (U : Cell → Prop)
    (hc : (∀ z ∈ s, U z → z+d ∈ t) ∧ (∀ z ∈ t, U (z-d) → z-d ∈ s)) :
    ∀ z, U z → (z+d ∈ t ↔ z ∈ s) := by
  intro z hz
  constructor
  · intro hit
    have back := hc.2 (z+d) hit
    rw [add_sub_cancel_right] at back
    exact back hz
  · exact fun h => hc.1 z h hz

lemma drift_ne (x a : Cell) (m : ℕ) (hm : 0 < m) (ha : a.1.natAbs = 2) :
    x ≠ x + m • a := by
  intro shift
  have dx := congrArg Prod.fst shift
  change x.1 = x.1 + m • a.1 at dx
  rw [nsmul_eq_mul] at dx
  have hn : (m : ℤ) * a.1 = 0 := by omega
  rcases mul_eq_zero.mp hn with e | e <;> omega

/-- After a return, the labelled positions repeat after at most twice as many steps.
A certified translation of a forward quadrant contradicts this periodicity. -/
lemma good_of_solved (x y : ℤ) (u : solved (x,y)) : AntBridge.Good x y := by
  intro T least
  obtain ⟨N,_,⟨a,b,p,q⟩,⟨_,_,_,_,⟨xa,_⟩,_,sep⟩,path,fa,fb,ca,cb⟩ := u
  dsimp only at xa sep
  let s := step^[N] (initial (0,0) (x,y))
  have cl (d c z : Cell) (hz : front d c z) : front d c (z+d) := by
    simp only [front, Prod.fst_add, Prod.snd_add] at *
    constructor
    · nlinarith [sq_nonneg d.1,hz.1]
    · nlinarith [sq_nonneg d.2,hz.2]
  have dis : a = b ∨ ∀ z, front a p z → front b q z → False := by
    rcases sep with eq | ⟨u,v⟩ | ⟨u,v⟩
    · exact Or.inl eq
    · right
      intro z hz hw
      rw [u] at v
      have h1 := hz.1
      rw [u] at h1
      linarith [hw.1]
    · right
      intro z hz hw
      rw [u] at v
      have h2 := hz.2
      rw [u] at h2
      linarith [hw.2]
  have shift := repeat_block s 104 a b (front a p) (front b q) (cl a p) (cl b q)
    dis path fa fb (board_agrees s.black (step^[104] s).black a (front a p) ca)
    (board_agrees s.black (step^[104] s).black b (front b q) cb) (T + T)
  have ret := OMA.R_mo_404618_R3.twice least.1.2
  have rep : step^[104*(T+T)] s = s := by
    unfold s
    rw [← Function.iterate_add_apply, Nat.mul_comm]
    exact OMA.R_mo_404618_R3.periodic_extension ret 104 N
  rw [rep] at shift
  exact (drift_ne _ a (T+T) (Nat.add_pos_left least.1.1 _) xa shift).elim

end FiniteEscape

theorem AntBridge.escape (i : ℕ) (h : (0x200000000001000000000808000000000040000000000a00000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ).testBit i = true) :
    AntBridge.Good (↑(2*(i/45)+1 : ℕ)) ((↑(2*(i%45) : ℕ) : ℤ)-44) :=
  FiniteEscape.good_of_solved _ _ (FiniteEscape.table i h)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/mo-404618.R2.lean#L20-L271 (via LTS Wiki)
-- Credit: @Aranduil. The diagonal-band approach is motivated by the desk work of
-- @Chihiro-g and @alinamuliak.
namespace AntBridge
namespace ReflectedEscape

open OMA.S_mo_404618 Function

lemma position_sum (p q : Cell) (t : ℕ) (h : Returns p q t) (u : ℕ) :
    let a := step^[u] (initial p q)
    let b := step^[u%t] (initial p q)
    a.first.position.1 + a.second.position.1 =
      b.first.position.1 + b.second.position.1 := by
  let swap := fun s : Configuration => (⟨s.black,s.second,s.first⟩ : Configuration)
  have hc : Function.Commute step swap := by
    intro s
    have hh : toggle (toggle s.black s.second.position) s.first.position =
        toggle (toggle s.black s.first.position) s.second.position := by
      ext z
      simp only [AntBridge.toggle_mem]
      split_ifs <;> simp
    simp [step,swap,hh]
  let s := initial p q
  have ext (x y : Configuration) (hb : x.black=y.black) (h₁ : x.first=y.first)
      (h₂ : x.second=y.second) : x=y := by cases x; cases y; simp_all only
  have he : step^[t] s = s ∨ step^[t] s = swap s := by
    change (step^[t] s).black = s.black ∧ _ at h
    obtain ⟨hb,hf⟩ := h
    change (step^[t] s).first=s.first ∧ (step^[t] s).second=s.second ∨
      (step^[t] s).first=s.second ∧ (step^[t] s).second=s.first at hf
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (ext _ _ hb h₁ h₂)
    · exact Or.inr (ext _ _ hb h₁ h₂)
  let f := fun a : Configuration => a.first.position.1 + a.second.position.1
  have one (n : ℕ) : f (step^[n+t] s) = f (step^[n] s) := by
    rw [iterate_add_apply]
    rcases he with e|e
    · rw [e]
    · rw [e,hc.iterate_left n s]; exact add_comm _ _
  have aux (n m : ℕ) : f (step^[n+t*m] s) = f (step^[n] s) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, one, ih]
  change f (step^[u] s) = f (step^[u%t] s)
  simpa only [Nat.mod_add_div] using aux (u%t) (u/t)

/- Separated ants are governed by a common bit tape. Its column i is
    29 minus the horizontal displacement. Its row j is 48 minus x-y.
    A cut w discards the first w columns, which are never read again. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem escape (p q : Cell) (N : ℕ)
    (sep : ∀ i j u v : ℕ,
      i ≤ 54 + 2*N → u ≤ 54 + 2*N →
      j < 83 → (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76) →
      v < 83 → (u ≤ 48 ∧ u ≤ v+3 ∧ v ≤ u+41 ∨ 49 ≤ u ∧ 66 ≤ v ∧ v ≤ 76) →
      q.1 - p.1 = (u:ℤ) - i → q.1 - p.1 - (q.2-p.2) ≠ (v:ℤ) - j)
    (T : ℕ) (ht : 0 < T) (hr : Returns p q T) (hu : T ≤ 10296 + 104*N) : False := by
  let good := fun (i j : ℕ) => j < 83 ∧ (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76)
  let turn := fun (B i j d : ℕ) =>
    (d + (if B.testBit (83*i+j) then 3 else 1)) % 4
  let nextI := fun (i e : ℕ) => if e=1 then i-1 else if e=3 then i+1 else i
  let nextJ := fun (j e : ℕ) => if e=1 ∨ e=2 then j-1 else j+1
  let safe := fun (i j e : ℕ) => (e≠1 ∨ 0 < i) ∧ ((e≠1 ∧ e≠2) ∨ 0 < j)
  let change := fun (B i j : ℕ) => B ^^^ (1 <<< (83*i+j))
  let cap := fun (w : ℕ) => if w=0 then 52 else 5
  let run := fun (w n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
      (fun _ g B i j d =>
        let e := turn B i j d
        decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j e) &&
          g (change B i j) (nextI i e) (nextJ j e) e) n
  let tape := 0x330000000000000000000728000000000000000000afc00000000000000000197c0000000000000000
  let ready := fun (cut B i j d : ℕ) =>
    decide (B >>> (83*cut) = tape) && decide (i = cut+2) && decide (j = 72) && decide (d = 0)

  let cell := fun (z : Cell) (i j : ℕ) =>
    ((z.1 + 29 - i, z.2 - 19 - i + j) : Cell)
  let face := fun (d : ℕ) => if d=0 then ((0,1) : Cell) else if d=1 then (1,0)
    else if d=2 then (0,-1) else (-1,0)
  let agree := fun (s : Configuration) (B w : ℕ) =>
    ∀ i j : ℕ, w+i ≤ 54+2*N → good (w+i) j →
      (cell p (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true) ∧
      (cell q (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
  let matchAt := fun (s : Configuration) (w B i j d : ℕ) =>
    agree s B w ∧ s.first = ⟨cell p (w+i) j, face d⟩ ∧
    s.second = ⟨cell q (w+i) j, face d⟩ ∧ d < 4
  have apart (i j u v : ℕ) (hli : i ≤ 54+2*N) (hlv : u ≤ 54+2*N) (hi : good i j) (hu : good u v) :
      cell p i j ≠ cell q u v := by
    intro h
    simp only [cell, Prod.mk.injEq] at h
    exact sep i j u v hli hlv hi.1 hi.2 hu.1 hu.2 (by omega) (by omega)
  have inj (z : Cell) (w i j u v : ℕ) (hi : good (w+i) j) (hu : good (w+u) v) :
      cell z (w+i) j = cell z (w+u) v ↔ 83*i+j = 83*u+v := by
    simp only [cell, Prod.mk.injEq]
    have := hi.1
    have := hu.1
    omega
  have changeBit (B i j u v : ℕ) :
      (change B i j).testBit (83*u+v) = true ↔
      if 83*i+j=83*u+v then ¬ B.testBit (83*u+v) = true else B.testBit (83*u+v) = true := by
    simp only [change, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split <;> rename_i hh <;> simp [hh]
  have update (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) :
      agree (step s) (change B i j) w := by
    intro u v hv hu
    have ha := apart _ _ _ _ hi hv hg hu
    have hb := (apart _ _ _ _ hv hi hu hg).symm
    obtain ⟨hp,hq⟩ := hs.1 u v hv hu
    simp only [step, hs.2.1, hs.2.2.1, AntBridge.toggle_mem, if_neg ha, if_neg hb,
      inj _ w i j u v hg hu, hp, hq, changeBit]
    exact ⟨trivial,trivial⟩

  have move (s : Configuration) (w B i j d : ℕ) (z : Cell)
      (hs : cell z (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
      (hd : d < 4) (he : safe i j (turn B i j d)) :
      moveAnt s.black ⟨cell z (w+i) j, face d⟩ =
        ⟨cell z (w+nextI i (turn B i j d)) (nextJ j (turn B i j d)), face (turn B i j d)⟩ := by
    have aux (e : ℕ) (h : e < 4) (he : safe i j e) :
        cell z (w+i) j + face e = cell z (w+nextI i e) (nextJ j e) := by
      interval_cases e <;> norm_num [cell, face, safe, nextI, nextJ] at he ⊢ <;>
        omega
    let e := turn B i j d
    have hdir : (if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)) = face e := by
      simp only [hs]
      unfold e turn
      interval_cases d <;> split <;> norm_num [face]
    have haux := aux e (Nat.mod_lt _ (by decide)) he
    let v := if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)
    change (⟨cell z (w+i) j + v, v⟩ : Ant) = _
    have hv : v = face e := hdir
    rw [hv,haux]
  have advance (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) (he : safe i j (turn B i j d)) :
      matchAt (step s) w (change B i j) (nextI i (turn B i j d))
        (nextJ j (turn B i j d)) (turn B i j d) := by
    obtain ⟨hp,hq⟩ := hs.1 i j hi hg
    refine ⟨update _ _ _ _ _ _ hs hi hg,?_,?_,Nat.mod_lt _ (by decide)⟩
    · change moveAnt s.black s.first = _
      rw [hs.2.1]
      exact move _ _ _ _ _ _ _ hp hs.2.2.2 he
    · change moveAnt s.black s.second = _
      rw [hs.2.2.1]
      exact move _ _ _ _ _ _ _ hq hs.2.2.2 he

  have cut (s : Configuration) (w B i j d m : ℕ) (hm : m ≤ i)
      (hs : matchAt s w B i j d) :
      matchAt s (w+m) (B >>> (83*m)) (i-m) j d := by
    refine ⟨?_,?_,?_,hs.2.2.2⟩
    · intro u v hv hu
      rw [add_assoc] at hu
      rw [Nat.testBit_shiftRight, add_assoc,
        show 83*m + (83*u+v) = 83*(m+u)+v by omega]
      exact hs.1 _ _ (by omega) hu
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.1
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.2.1
  let mass := fun s : Configuration => s.first.position.1+s.second.position.1
  have check (n w m B i j d : ℕ) (s : Configuration) (hs : matchAt s w B i j d)
      (hw : w + cap w ≤ 54+2*N) (h : run w n (ready m) B i j d = true) :
      matchAt (step^[n] s) (w+m) tape 2 72 0 ∧
        ∀ t < n, p.1+q.1+58-2*((w+cap w : ℕ) : ℤ) ≤ mass (step^[t] s) := by
    induction n generalizing s B i j d with
    | zero =>
      change ready m B i j d = true at h
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hB,hi⟩,hj⟩,hd⟩ := h
      have hh := cut s w B i j d m (by omega) hs
      rw [hB, show i-m=2 by omega, hj, hd] at hh
      exact ⟨hh,by simp⟩
    | succ n ih =>
      change (decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j (turn B i j d)) &&
        run w n (ready m) (change B i j) (nextI i (turn B i j d))
          (nextJ j (turn B i j d)) (turn B i j d)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      have hcap := h.1.1.1
      have hh := ih _ _ _ _ _ (advance _ _ _ _ _ _ hs (by omega) h.1.1.2 h.1.2) h.2
      refine ⟨hh.1, ?_⟩
      intro t ht
      cases t with
      | zero =>
        simp only [iterate_zero_apply, mass, hs.2.1, hs.2.2.1, cell]
        omega
      | succ t =>
        rw [iterate_succ_apply]
        exact hh.2 _ (by omega)
  have start : matchAt (initial p q) 0 0 29 48 0 := by
    refine ⟨?_,?_,?_,by decide⟩
    · intro i j _ _
      simp [initial]
    · change (⟨p,(0,1)⟩ : Ant) = ⟨cell p (0+29) 48, face 0⟩
      have hh : cell p (0+29) 48 = p := by ext <;> simp [cell]; omega
      rw [hh]; rfl
    · change (⟨q,(0,1)⟩ : Ant) = ⟨cell q (0+29) 48, face 0⟩
      have hh : cell q (0+29) 48 = q := by ext <;> simp [cell]; omega
      rw [hh]; rfl

  have initial_certificate : run 0 10296 (ready 49) 0 29 48 0 = true := by decide +kernel
  have block (w : ℕ) (hw : 49 ≤ w) :
      run w 104 (ready 2) tape 2 72 0 = true := by
    have hrun (n : ℕ) : run w n (ready 2) = run 49 n (ready 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext B i j d
        have hgood : good (w+i) j ↔ good (49+i) j := by simp only [good]; omega
        have hdec : decide (good (w+i) j) = decide (good (49+i) j) := by simp [hgood]
        have hcap : cap w = cap 49 := by simp [cap, show w ≠ 0 by omega]
        change (decide (i ≤ cap w) && decide (good (w+i) j) && _ && run w n (ready 2) _ _ _ _) =
          (decide (i ≤ cap 49) && decide (good (49+i) j) && _ && run 49 n (ready 2) _ _ _ _)
        rw [ih, hdec, hcap]
    rw [hrun]
    decide +kernel

  have travels (n : ℕ) (hn : n ≤ N+1) :
      matchAt (step^[10296+104*n] (initial p q)) (49+2*n) tape 2 72 0 ∧
      ∀ t < 10296+104*n, p.1+q.1+58-2*((52+2*n : ℕ) : ℤ) ≤
        mass (step^[t] (initial p q)) := by
    induction n with
    | zero =>
      simpa only [cap, if_true, zero_add, mul_zero, add_zero] using
        check 10296 0 49 0 29 48 0 _ start (by simp [cap]; omega) initial_certificate
    | succ n ih =>
      have hw : cap (49+2*n) = 5 := by simp [cap]
      have h := ih (by omega)
      have hh := check 104 (49+2*n) 2 _ _ _ _ _ h.1 (by omega) (block _ (by omega))
      constructor
      · rw [show 10296+104*(n+1)=104+(10296+104*n) by omega, iterate_add_apply,
          show 49+2*(n+1)=49+2*n+2 by omega]
        exact hh.1
      · intro t hlt
        by_cases he : t < 10296+104*n
        · have := h.2 t he
          omega
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
          rw [hr, add_comm (10296+104*n) r, iterate_add_apply]
          have := hh.2 r (by omega)
          omega
  let L := 10296+104*(N+1)
  have he : mass (step^[L] (initial p q)) = mass (step^[L%T] (initial p q)) :=
    position_sum _ _ _ hr L
  have hbound := (travels N (by omega)).2 (L%T) (lt_of_lt_of_le (Nat.mod_lt _ ht) hu)
  rw [← he] at hbound
  have last := (travels (N+1) (by omega)).1
  unfold L mass at hbound
  rw [last.2.1, last.2.2.1] at hbound
  simp only [cell] at hbound
  omega

end ReflectedEscape

/-- After reflection the transient zones miss one another. Through
column 48 their vertical difference is at most 44. Beyond that range
the diagonal difference is at least -16. -/
theorem far (x y : ℤ) (hx : 0 < x) (hxx : x ≤ 31) (_ho : Odd x.natAbs)
    (hy : y < -44) (h4 : y % 4 = 0) :
    Good x (-y) := by
  have hs : x + y ≤ -17 := by omega
  intro T least
  exfalso
  refine ReflectedEscape.escape 0 (x, -y) T ?_ T least.1.1 least.1.2 (by omega)
  intro i j u v _ _ hj hi hv hu h₀ h₃
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h₀ h₃
  omega

end AntBridge


namespace AntBridge

/- For x = 17 + 2i and y = -4(j+1), the two indices are
   45(8+i) + 20 - 2j and 45(8+i) + 24 + 2j. Every slot either has a
   head-on certificate in one orientation, or a direct escape certificate. -/
private lemma band :
    ∀ i : Fin 8, ∀ j : Fin 11,
      let v := 380 + 45 * i.val - 2 * j.val
      let w := 384 + 45 * i.val + 2 * j.val
      let meetings := (0xa28200a8a085114540104408002208aaa0510550014400028882202a0104540114500228a0208a000551040140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ)
      let escapes := (0x200000000001000000000808000000000040000000000a00000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ)
      meetings.testBit v = true ∨ meetings.testBit w = true ∨ escapes.testBit v = true := by
  decide +kernel

theorem range_two (x y : ℤ) (hx : 17 ≤ x) (hu : x ≤ 31) (ho : Odd x.natAbs)
    (hy : y < 0) (h4 : y % 4 = 0) : Good x y ∨ Good x (-y) := by
  by_cases h : y < -44
  · exact Or.inr (far x y (by omega) hu ho h h4)
  obtain ⟨k,hk⟩ := ho
  let i : Fin 8 := ⟨(x.toNat-17)/2, by omega⟩
  let j : Fin 11 := ⟨((-y).toNat-4)/4, by omega⟩
  have front : (↑(2*((380+45*i.val-2*j.val)/45)+1 : ℕ) : ℤ) = x ∧
      (↑(2*((380+45*i.val-2*j.val)%45) : ℕ) : ℤ) - 44 = y := by
    dsimp [i,j]
    constructor <;> omega
  rcases band i j with hit | hit | hit
  · left
    have u := meet _ hit
    rwa [front.1, front.2] at u
  · right
    have u := meet _ hit
    have back : (↑(2*((384+45*i.val+2*j.val)/45)+1 : ℕ) : ℤ) = x ∧
        (↑(2*((384+45*i.val+2*j.val)%45) : ℕ) : ℤ) - 44 = -y := by
      dsimp [i,j]
      constructor <;> omega
    rwa [back.1, back.2] at u
  · left
    have u := escape _ hit
    rwa [front.1, front.2] at u

end AntBridge

theorem OMA.solution : OMA.R_mo_404618_R3_H1_R1.H2 := by
  intro x y hx hu ho hy h4 _ _
  have he : Even y.natAbs := Nat.even_iff.mpr (by omega)
  exact AntBridge.close x y ho hy he (AntBridge.range_two x y hx hu ho hy h4)
